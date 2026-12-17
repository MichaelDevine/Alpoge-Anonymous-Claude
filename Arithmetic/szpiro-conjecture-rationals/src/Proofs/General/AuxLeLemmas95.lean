import Proofs.Prime.PrimeMod11
import Proofs.MvPolynomial.MvpolyCardOption4
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq5

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.E.AuxNs306

theorem aux_le_lem_2219 {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : auxDef_827 S N ≤ auxDef_827 S' N' :=
  (Function.monotone_iterate_of_id_le aux_le_lem_2301 hS N).trans
    (Monotone.iterate (f := aux_sym_3303) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem aux_lem_3501 (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : AuxNs2322.mvpolyPrimeSumDef_6 S N (auxDef_827 S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_lem_32418 S N p ((aux_le_lem_2219 hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (aux_le_lem_2219 hS hN), d⟩

theorem aux_lem_3748 : AuxNs917 (auxDef_6524 auxDef_827) (auxDef_13984 auxDef_827) :=
  aux_lem_18836 AuxNs2322.aux_lem_5807 AuxNs2322.aux_lem_5324 AuxNs2322.aux_lem_9946 AuxNs2322.aux_lem_15923 AuxNs2322.aux_lem_12512
    AuxNs2143.aux_lem_114 aux_sym_6476 (AuxNs460.aux_lem_14980 aux_lem_21965) AuxNs2143.aux_lem_16787 AuxNs2143.aux_lem_3150
    AuxNs2143.aux_lem_29969 AuxNs2143.aux_sym_4085 aux_lem_3501

theorem aux_lem_19028 : auxDef_2156 auxDef_2424 :=
  aux_lem_30041 aux_sym_6476 AuxNs2143.aux_lem_30299 AuxNs2143.aux_lem_33052 AuxNs2143.aux_lem_1876 AuxNs2143.aux_lem_11103 AuxNs2143.aux_decl_453 AuxNs2143.aux_lem_17596
    AuxNs2143.aux_sym_4085

end aux_sym_5167.aux_sym_10678.AuxNs239
