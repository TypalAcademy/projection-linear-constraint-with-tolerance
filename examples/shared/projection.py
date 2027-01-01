"""Euclidean projection onto C = {u : ||Au - b|| <= eps}, following Proposition 1.

The expensive work (an eigendecomposition AA^T = U diag(lam) U^T) is done once.
After that, each projection costs two matrix-vector products plus a few cheap
steps of Newton's method, so it is fast enough to call at every iteration of a solver.
"""

import numpy as np


class Projection:
    """P_C for fixed A, b and eps: build it once, then call it on any x."""

    def __init__(self, A, b, eps):
        lam, U = np.linalg.eigh(A @ A.T)
        # Eigenvalues that are zero up to roundoff are set to exactly zero.
        lam[lam <= lam.max() * max(A.shape) * np.finfo(float).eps] = 0.0
        self.lam = lam
        self.UtA = U.T @ A  # row i is (u^i)^T A
        self.Utb = U.T @ b
        self.eps = eps

        # eps_min = ||AA^+ b - b|| is the part of b that lies outside range(A).
        self.eps_min = np.linalg.norm(self.Utb[lam == 0])
        if eps < self.eps_min * (1 - 1e-10):
            raise ValueError("C is empty: eps is smaller than eps_min")

    def __call__(self, x):
        # c = U^T (Ax - b). Since U is orthogonal, ||c|| = ||Ax - b||.
        c = self.UtA @ x - self.Utb

        # Case 1: x already satisfies the constraint.
        if np.linalg.norm(c) <= self.eps:
            return x

        # Case 2: eps = eps_min, so the projection is x - A^+ (Ax - b).
        # We use A^+ = A^T (AA^T)^+, where (AA^T)^+ inverts the nonzero eigenvalues.
        if self.eps <= self.eps_min * (1 + 1e-10):
            y = np.divide(c, self.lam, out=np.zeros_like(c), where=self.lam > 0)
            return x - self.UtA.T @ y

        # Case 3: x - A^T (AA^T + eps tau I)^{-1} (Ax - b).
        tau = self._solve_tau(c)
        return x - self.UtA.T @ (c / (self.lam + self.eps * tau))

    def _solve_tau(self, c):
        """Find the tau > 0 with phi(tau) = 1 by safeguarded Newton's method.

        Here phi(tau) = (tau ||(AA^T + eps tau I)^{-1} (Ax - b)||)^2 is strictly
        increasing (Lemma 1), so the root stays bracketed by [low, high]. If a
        Newton step leaves the bracket, we bisect instead. Each step costs O(m).
        """
        low = 0.0
        high = self.lam.max() / (np.linalg.norm(c) - self.eps)  # bound from Lemma 1
        tau = 0.5 * high
        for _ in range(100):  # typically about 5 steps are needed
            den = self.lam + self.eps * tau
            y = c / den
            phi = tau**2 * np.sum(y**2)
            if abs(phi - 1) <= 1e-12:
                break
            if phi < 1:
                low = tau
            else:
                high = tau
            slope = 2 * tau * np.sum(self.lam * y**2 / den)  # phi'(tau)
            tau = tau - (phi - 1) / slope
            if not low < tau < high:
                tau = 0.5 * (low + high)
            if high - low <= 1e-14 * high:
                break
        return tau
