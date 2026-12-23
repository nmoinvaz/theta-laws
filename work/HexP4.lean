import ThetaLaws.Hex182Def
namespace ThetaLaws.Hex182
theorem m : [(91, 10523, 74)].all (fun (n, b, w) =>
    (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n b w (u + 1)) = true := by decide +kernel
theorem m2 : [(7, 37, 4), (13, 45, 9), (19, 137, 11)].all (fun (n, b, w) =>
    (List.range n).all fun u => Nat.gcd (u + 1) n != 1 || lineOk n b w (u + 1)) = true := by decide +kernel
end ThetaLaws.Hex182
