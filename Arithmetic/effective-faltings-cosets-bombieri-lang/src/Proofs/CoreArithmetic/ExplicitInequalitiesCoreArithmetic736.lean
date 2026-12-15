module
public import Proofs.CoreArithmetic.ExplicitInequalitiesProdLePred26

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def coreArithmeticDef_736 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def coreArithmeticDef_2654 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  coreArithmeticDef_736 T k (Nat.factorial (k + 1)) j + 1

def coreArithmeticDef_2262 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def coreArithmeticDef_1742 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  coreArithmeticDef_2262 (coreArithmeticDef_2654 T) k j

def coreArithmeticDef_2276 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def coreArithmeticDef_1828 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := coreArithmeticDef_2276 (coreArithmeticDef_736 T) d H j

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
