module

public import Problem34.FiniteCertificate

@[expose] public section

namespace Problem34

set_option exponentiation.threshold 2500 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The kernel checks all candidate factor counts at gaps 211 through 275. -/
theorem finiteRowsCheck_211_275 : finiteRowsCheck 211 275 = true := by decide +kernel

end Problem34
