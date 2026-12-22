module

public import Problem34.FiniteCertificate

@[expose] public section

namespace Problem34

set_option exponentiation.threshold 2500 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The kernel checks all candidate factor counts at gaps 146 through 210. -/
theorem finiteRowsCheck_146_210 : finiteRowsCheck 146 210 = true := by decide +kernel

end Problem34
