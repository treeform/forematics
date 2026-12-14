## Integer decoding shared by both digit ranges in a Metamath compressed proof.

proc appendProofDigit*(prefix, radix, digit: int): int {.inline.} =
  # Check both operations before performing either, also in unchecked builds.
  if prefix > (high(int) - digit) div radix:
    raise newException(ValueError, "Compressed proof index too large")
  result = prefix * radix + digit
