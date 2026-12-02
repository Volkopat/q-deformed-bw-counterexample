"""Numerical study of the q-deformed Boettcher-Wenzel ratio

    R(A, B; q) = ||A B - q B A||_F^2 / ((1 + q^2) ||A||_F^2 ||B||_F^2).

For fixed A the best B is the top right singular vector of the linear map B -> A B - q B A, so

    sup_B R = sigma_max(A (x) I - q I (x) A^T)^2 / ((1 + q^2) ||A||_F^2).

The script maximises this over A under three constraints: none, tr A = 0, and tr A = tr B = 0 (for the last one
the map is restricted to traceless B). Complex matrices, many random restarts, L-BFGS with a finite-difference
gradient. These are lower bounds on the true suprema (a local optimiser can only under-estimate a maximum).

Usage: python qbw_numeric.py <mode> [n ...]      mode = table | shape
"""
import sys
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(12345)


def unpack(x, n):
    return (x[: n * n] + 1j * x[n * n:]).reshape(n, n)


def lin_map(A, q):
    n = A.shape[0]
    I = np.eye(n)
    # row-major vec: vec(A B) = (A (x) I) vec(B), vec(B A) = (I (x) A^T) vec(B)
    return np.kron(A, I) - q * np.kron(I, A.T)


def traceless_basis(n):
    """Orthonormal basis (columns) of the traceless subspace of C^{n x n} in row-major vec coordinates."""
    v = np.eye(n).reshape(-1) / np.sqrt(n)
    P = np.eye(n * n) - np.outer(v, v)
    u, s, _ = np.linalg.svd(P)
    return u[:, : n * n - 1]


def value(x, n, q, a_traceless, b_traceless, basis):
    A = unpack(x, n)
    if a_traceless:
        A = A - np.trace(A) / n * np.eye(n)
    nrm = np.linalg.norm(A)
    if nrm < 1e-12:
        return 0.0
    L = lin_map(A / nrm, q)
    if b_traceless:
        L = L @ basis
    s = np.linalg.svd(L, compute_uv=False)[0]
    return s * s / (1 + q * q)


def best(n, q, a_traceless, b_traceless, restarts=40):
    basis = traceless_basis(n) if b_traceless else None
    top, arg = 0.0, None
    for _ in range(restarts):
        x0 = rng.normal(size=2 * n * n)
        res = minimize(lambda x: -value(x, n, q, a_traceless, b_traceless, basis), x0, method="L-BFGS-B",
                       options={"maxiter": 600, "ftol": 1e-15, "gtol": 1e-10})
        if -res.fun > top:
            top, arg = -res.fun, res.x
    return top, arg


def optimal_pair(x, n, q, a_traceless):
    A = unpack(x, n)
    if a_traceless:
        A = A - np.trace(A) / n * np.eye(n)
    A = A / np.linalg.norm(A)
    _, s, vh = np.linalg.svd(lin_map(A, q))
    B = vh[0].conj().reshape(n, n)
    return A, B


if __name__ == "__main__":
    mode = sys.argv[1]
    ns = [int(a) for a in sys.argv[2:]] or [2, 3, 4]
    if mode == "table":
        qs = [0.25, 0.5, 0.8, 1.0, 1.25, 2.0, 3.0, 4.0]
        print("largest value found of R = ||AB - qBA||^2 / ((1+q^2)||A||^2||B||^2); the conjecture says R <= 1")
        print("%-28s" % "q" + "".join("%9.3g" % q for q in qs))
        for n in ns:
            r = 40 if n <= 3 else (24 if n == 4 else 12)
            for label, at, bt in (("no trace condition", False, False), ("tr A = 0", True, False),
                                  ("tr A = tr B = 0", True, True)):
                row = [best(n, q, at, bt, restarts=r)[0] for q in qs]
                print("n=%d %-24s" % (n, label) + "".join("%9.5f" % v for v in row), flush=True)
    elif mode == "shape":
        np.set_printoptions(precision=4, suppress=True, linewidth=160)
        for q in (2.0, 0.5):
            top, x = best(3, q, True, False, restarts=80)
            A, B = optimal_pair(x, 3, q, True)
            print("\nq = %g, n = 3, tr A = 0: R = %.6f" % (q, top))
            print("singular values of A:", np.linalg.svd(A, compute_uv=False))
            print("eigenvalues of A   :", np.linalg.eigvals(A))
            print("singular values of B:", np.linalg.svd(B, compute_uv=False), "| tr B =", np.round(np.trace(B), 4))
            # Schur form of A, and B in the same basis
            from scipy.linalg import schur
            T, Z = schur(A, output="complex")
            print("Schur form of A (absolute values):\n", np.abs(T))
            print("B in that basis (absolute values):\n", np.abs(Z.conj().T @ B @ Z))
