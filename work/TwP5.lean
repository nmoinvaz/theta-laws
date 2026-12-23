import ThetaLaws.TwistDef
namespace ThetaLaws
theorem t1 : checkTw none 7 200 = true ∧ checkTw (some 2) 7 200 = true ∧ checkTw (some 5) 7 200 = true := by decide +kernel
end ThetaLaws
