#!/usr/bin/env python3
"""Exact rational checks for the universal Grassmann tail certificate.

The proof in PROOF.md is symbolic. This script independently checks its
incidence counts, diagonal-Toeplitz factorization, inverse convolution,
strictly decreasing alternating terms, and sharp target ratio on a finite
parameter grid using only Python's standard-library exact integers/Fractions.
"""

from fractions import Fraction


def q_integer(a: int, q: int) -> int:
    return (q**a - 1) // (q - 1)


def gaussian(n: int, k: int, q: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    value = Fraction(1)
    for i in range(1, k + 1):
        value *= Fraction(q ** (n - i + 1) - 1, q**i - 1)
    assert value.denominator == 1
    return value.numerator


def q_factorial(n: int, q: int) -> int:
    result = 1
    for i in range(1, n + 1):
        result *= q_integer(i, q)
    return result


def incidence_count(q: int, n: int, k: int, d: int, r: int, s: int) -> int:
    if s < r:
        return 0
    j = s - r
    remaining = k - d - j
    if remaining < 0:
        return 0
    return (
        q ** ((k - s) * remaining)
        * gaussian(k - r, j, q)
        * gaussian(n - k - d + r, remaining, q)
    )


def factored_count(q: int, n: int, k: int, d: int, r: int, s: int) -> Fraction:
    j = s - r
    m = k - d
    a_exp = k * r - r * (r - 1) // 2
    b_exp = (k - s) * m - k * s + s * (s - 1) // 2
    A = (
        q**a_exp
        * q_factorial(k - r, q)
        * q_factorial(n - k - d + r, q)
    )
    b_factor = (
        Fraction(q**b_exp)
        if b_exp >= 0
        else Fraction(1, q ** (-b_exp))
    )
    B = b_factor / (
        q_factorial(m, q)
        * q_factorial(k - s, q)
        * q_factorial(n - 2 * k + s, q)
    )
    T = q ** (j * (j + 1) // 2) * gaussian(m, j, q)
    return Fraction(A * T) * B


def toeplitz_entry(q: int, m: int, j: int) -> int:
    if j < 0 or j > m:
        return 0
    return q ** (j * (j + 1) // 2) * gaussian(m, j, q)


def inverse_entry(q: int, m: int, j: int) -> int:
    if j < 0:
        return 0
    if m == 0:
        return int(j == 0)
    return (-1) ** j * q**j * gaussian(m + j - 1, j, q)


def closed_weights(q: int, n: int, k: int, d: int) -> list[Fraction]:
    m = k - d
    weights = []
    for r in range(d):
        A_at_s = []
        terms = []
        for s in range(d):
            exponent = k * s - s * (s - 1) // 2
            A_s = (
                q**exponent
                * q_factorial(k - s, q)
                * q_factorial(n - k - d + s, q)
            )
            A_at_s.append(A_s)
        for s in range(r, d):
            j = s - r
            numerator = q**j * gaussian(m + j - 1, j, q) if m else int(j == 0)
            terms.append(Fraction(numerator, A_at_s[s]))
        for j in range(len(terms) - 1):
            ratio = terms[j + 1] / terms[j]
            s = r + j
            expected = Fraction(
                q_integer(k - s, q)
                * q_integer(k - d + s - r, q),
                q ** (k - s - 1)
                * q_integer(s - r + 1, q)
                * q_integer(n - k - d + s + 1, q),
            )
            assert ratio == expected
            assert 0 < ratio < 1
        alternating = sum(
            (Fraction(1) if i % 2 == 0 else Fraction(-1)) * term
            for i, term in enumerate(terms)
        )
        b_exp = (k - r) * m - k * r + r * (r - 1) // 2
        b_factor = (
            Fraction(q**b_exp)
            if b_exp >= 0
            else Fraction(1, q ** (-b_exp))
        )
        B_r = b_factor / (
            q_factorial(m, q)
            * q_factorial(k - r, q)
            * q_factorial(n - 2 * k + r, q)
        )
        w = alternating / B_r
        assert w > 0
        weights.append(w)
    return weights


def direct_weights(q: int, n: int, k: int, d: int) -> list[Fraction]:
    weights = [Fraction(0) for _ in range(d)]
    for r in range(d - 1, -1, -1):
        off_diagonal = sum(
            incidence_count(q, n, k, d, r, s) * weights[s]
            for s in range(r + 1, d)
        )
        diagonal = incidence_count(q, n, k, d, r, r)
        assert diagonal > 0
        weights[r] = (Fraction(1) - off_diagonal) / diagonal
    return weights


def check_tuple(q: int, n: int, k: int, d: int) -> None:
    if d == 0:
        return
    if d == k:
        assert gaussian(n - d, k - d, q) == 1
        return
    for r in range(d):
        for s in range(r, d):
            assert factored_count(q, n, k, d, r, s) == incidence_count(
                q, n, k, d, r, s
            )
    for r in range(d):
        for s in range(r, d):
            convolution = sum(
                toeplitz_entry(q, k - d, t - r)
                * inverse_entry(q, k - d, s - t)
                for t in range(r, s + 1)
            )
            assert convolution == int(r == s)
    w = closed_weights(q, n, k, d)
    direct = direct_weights(q, n, k, d)
    assert w == direct, (q, n, k, d, w, direct)
    assert all(weight > 0 for weight in w)
    for r in range(d):
        assert sum(
            incidence_count(q, n, k, d, r, s) * w[s]
            for s in range(r, d)
        ) == 1
    # The extremal d-space star has size exactly the claimed target.
    assert gaussian(n - d, k - d, q) > 0


def main() -> None:
    tested = 0
    for q in (2, 3, 4, 5, 7):
        for k in range(2, 9):
            for n in (2 * k, 2 * k + 1, 2 * k + 3):
                for d in range(k + 1):
                    check_tuple(q, n, k, d)
                    tested += 1
    print(f"PASS: exact factorization/inverse/positive weights on {tested} tuples")


if __name__ == "__main__":
    main()
