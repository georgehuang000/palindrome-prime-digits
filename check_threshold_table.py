"""Independently verify the twelve witness rows as printed in digit-thresholds.tex."""

import re
from math import isqrt
from pathlib import Path


def digits(n, base):
    result = []
    while n:
        n, digit = divmod(n, base)
        result.append(digit)
    return result[::-1]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_table():
    tex = Path(__file__).with_name("digit-thresholds.tex").read_text(encoding="utf-8")
    found = set()
    for line in tex.splitlines():
        if not re.fullmatch(r"\s*\d+(?:\s*&\s*\d+){5}\s*\\\\\s*", line):
            continue
        values = [int(number) for number in re.findall(r"\d+", line)]
        for b, p, q in (values[:3], values[3:]):
            a, c, product = digits(p, b), digits(q, b), digits(p * q, b)
            if (b in found or not prime(p) or not prime(q) or len(a) != len(c)
                    or min(a + c) < 6 or product != product[::-1]):
                raise ValueError(f"Incorrect or repeated row for base {b}")
            found.add(b)
    if found != set(range(38, 50)):
        raise ValueError(f"Unexpected set of bases: {sorted(found)}")
    print("Checked the twelve printed witnesses in bases 38 through 49.")


if __name__ == "__main__":
    check_table()
