import Proofs.Prime.CoprimeLogNnrealEq2
import Proofs.Metric.DistExpLog4
import Proofs.General.NnrealSumLe
import Proofs.ZMod.ZmodCoprimeNnreal2
import Proofs.Finset.NnrealFinsetCardLe12
import Proofs.Finset.FinsetListSum2

namespace aux_sym_4781.AuxStruct286

theorem zmod_eq_lem_7 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end aux_sym_4781.AuxStruct286
