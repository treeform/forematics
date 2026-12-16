import ../src/proofdigits

proc checkDigit(radix, digit: int) =
  let
    lastPrefix = (high(int) - digit) div radix
    lastResult = high(int) - ((high(int) - digit) mod radix)
  doAssert appendProofDigit(lastPrefix, radix, digit) == lastResult
  try:
    discard appendProofDigit(lastPrefix + 1, radix, digit)
  except ValueError:
    return
  doAssert false, "First unrepresentable result must be rejected"

for digit in 1 .. 5:
  checkDigit(5, digit)
for digit in 0 .. 19:
  checkDigit(20, digit)
