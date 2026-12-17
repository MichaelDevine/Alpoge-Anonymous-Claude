import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4
import Proofs.Submodule.SubmoduleNnrealFinset7

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_7074 : auxDef_11298 := by
  intro AuxStruct114 K aux_sym_3555 cn aux_sym_10448 rr
  have cl := AuxStruct114.aux_sym_5632
  have aux_sym_6762 : AuxNs5246 := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.aux_sym_1281 L Ω F t ht X b S M hM.pre
    refine ⟨K.fld_2277 L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨aux_sym_10448 L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (aux_sym_3555 L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.fld_1753 _ _ _) (SubmoduleNnrealNs.fin cl S n _) fun q hq aux_sym_6589 => by
        simp only [← div_eq_mul_inv] at aux_sym_6589 ⊢
        exact aux_sym_10448 L Ω F t ht X b S M hM.pre n E hE q hq aux_sym_6589).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨aux_sym_6762, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.aux_eq_zero_lem_553
  have d0 : ∀ i, ((0 : ∀ i, AuxNs84 L (S.K i)) i).aux_sym_377 = 0 := fun i => by simp [AuxNs84.aux_sym_377]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).aux_sym_377 = n * (2 * aux_sym_2928 Ω F - 2) := by rw [add_zero, AuxNs84.aux_lem_9692, cl.fld_1093]
  have aux_sym_7858 := cl.fld_1690 Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (aux_lem_17857 hM aux_sym_6762 ht hg (by omega) hq 1).2 h1, h2⟩

end aux_sym_5167.AuxNs6291.AuxNs6143
