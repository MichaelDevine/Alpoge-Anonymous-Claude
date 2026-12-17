import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_13610 : auxDef_5040 := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have aux_sym_1508 : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.aux_sym_1508 v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have aux_sym_2287 : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (aux_sym_1508 _).trans ih
  refine ⟨fun s hs aux_sym_6589 => ?_, fun I _ q q' hq hq' aux_sym_6589 => aux_iff_lem_205.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ aux_sym_10018 Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      aux_mem_lem_128 (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [AuxStruct121.aux_sym_4658, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s aux_sym_6589).2]
    refine aux_lem_19310 (p := fun s => M.v v (aux_sym_7426 (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [eq_of_derivation_lem_311, map_mul]
      exact mul_le_one' hf ((aux_sym_2287 i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have h_step_37928 : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((aux_sym_2287 j f).trans hf), AuxStruct121.aux_sym_8801, e, zpow_one]
        rfl
    have h0 := aux_iff_lem_205.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ aux_sym_6589).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, eq_of_derivation_lem_311, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.toAuxStruct159.aux_eq_zero_lem_566, (hM.toAuxStruct159.sum_lem_128 _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [eq_of_derivation_lem_311, hM.aux_sym_6601 _ _ _ (hq l) ((aux_sym_2287 j _).trans (hq' l)), h_step_37928 j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((aux_sym_2287 j _).trans (hq' l))

end aux_sym_5167.AuxNs6291.AuxNs417
