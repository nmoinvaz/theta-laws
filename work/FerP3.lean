import ThetaLaws.Fermat183Def
namespace ThetaLaws.Fermat183
open ThetaLaws (ZW)
theorem models : ([(133, [7, 19], 56901, 121)] :
    List (Nat × List Nat × Nat × Nat)).all (fun (n, ps, b, W) =>
      b % 6 == 3 && (b * b + 3) % (4 * n * n) == 0 && (W * W + W + 1) % n == 0 &&
        ((b : Int) - 2 * W - 1) % n == 0 &&
        (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n ps b W (u + 1)) = true := by
  decide +kernel
end ThetaLaws.Fermat183
