"""Check the fixed counterexamples using integer arithmetic and trial division."""

from math import isqrt


DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"

# The factors in this table are written in decimal.
WITNESSES = {
    18: (144171977, 144270943),
    19: (29131, 29483),
    20: (33797, 36307),
    21: (1877, 2113),
    22: (2039, 2053),
    23: (101, 107),
    24: (5, 5),
    25: (107, 139),
}


def is_prime(value):
    if value < 2:
        return False
    return all(value % factor != 0 for factor in range(2, isqrt(value) + 1))


def digits(value, base):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result[::-1] or [0]


def notation(values):
    return "".join(DIGITS[digit] for digit in values)


def verify(base, p, q):
    a, b = digits(p, base), digits(q, base)
    product = digits(p * q, base)
    if not (is_prime(p) and is_prime(q)):
        raise ValueError(f"Composite factor in base {base}")
    if len(a) != len(b) or min(a + b) < 4:
        raise ValueError(f"Factors fail the length or digit condition in base {base}")
    if product != product[::-1]:
        raise ValueError(f"Product is not a palindrome in base {base}")
    return f"{notation(a)} * {notation(b)} = {notation(product)}"


if __name__ == "__main__":
    if set(WITNESSES) != set(range(18, 26)):
        raise ValueError("The table must cover every base from 18 to 25")
    for base, (p, q) in WITNESSES.items():
        print(f"Base {base}: {verify(base, p, q)}")
    print(f"Base 26: {verify(26, 5, 5)}")
