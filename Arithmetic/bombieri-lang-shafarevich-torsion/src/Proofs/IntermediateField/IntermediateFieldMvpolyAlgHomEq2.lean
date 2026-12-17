import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq5
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq2
import Proofs.Galois.GaloisIntermediateFieldValuationEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section
variable {S : aux_sym_10109 aux_sym_7787} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω]
namespace AuxNs3324
variable (T : AuxNs3324 S Ω) {u n m : ℕ}
theorem eq_of_alg_hom_lem_127 {K L : Type} [Field K] [Field L] [Algebra aux_sym_7787 K] [Algebra aux_sym_7787 L] (φ : K →ₐ[aux_sym_7787] L) (J : ℕ)
    (y : S.ι → K) : S.aux_sym_387^[J] (φ ∘ y) = φ ∘ S.aux_sym_387^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem aux_eq_lem_1095 (u J : ℕ) : S.aux_sym_387^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem eq_of_alg_hom_lem_137 {M L : Type} [Field M] [Field L] [Algebra aux_sym_7787 M] [Algebra aux_sym_7787 L] (v : M →ₐ[aux_sym_7787] Ω) (φ : M →ₐ[aux_sym_7787] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.aux_sym_7508 (φ ∘ y) ∧ S.aux_sym_387^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [eq_of_alg_hom_lem_127]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← eq_of_alg_hom_lem_127, h1, h0, T.aux_eq_lem_1095]
theorem aux_le_lem_1356 (u J : ℕ) : (T.aux_sym_3475 u).relfinrank (T.aux_sym_3475 (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.aux_sym_3475 u).relfinrank (T.aux_sym_3475 (u + J)) ∧ (T.aux_sym_3475 u).relfinrank (T.aux_sym_3475 (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.aux_le_lem_5401 (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.aux_lem_23771 (u := u) (g := T.s u 0) (e := 1) (by simp [auxDef_11955, h0]) J
      rw [auxDef_11955, mul_one] at this
      exact_mod_cast this
    have := aux_sym_10583.J.eq_of_intermediate_field_lem_18 (T.aux_le_lem_3277 (Nat.le_add_right u J)) (T.aux_eq_lem_5868 u) (T.aux_eq_lem_5868 _) _ (T.aux_eq_lem_14313 (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.aux_eq_lem_14313 u).2, (T.aux_eq_lem_14313 _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 Ω).injective
    have e : extendScalars hle = adjoin (T.aux_sym_3475 u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.aux_sym_3475 (u + J) ≤ (adjoin (T.aux_sym_3475 u) (Set.range (T.w (u + J)))).restrictScalars aux_sym_7787 from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin aux_sym_7787 _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.aux_sym_3475 u) _ hx
      · exact (adjoin (T.aux_sym_3475 u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin aux_sym_7787 _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (aux_sym_10583.J.aux_sym_2988 (T.w (u + J)) (fun i => ?_) _ (S.aux_lem_16053 J z) fun φ => ?_).imp_right
      (·.trans (S.aux_le_lem_10039 J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.aux_sym_3475 u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.aux_sym_3099 u a))
        (IsIntegral.isAlgebraic ((T.aux_sym_10118 _ u _).1 (T.aux_sym_3560 (u + J) i)))).isIntegral (K := T.aux_sym_3475 u)
    · exact (T.eq_of_alg_hom_lem_137 ((adjoin (T.aux_sym_3475 u) (Set.range (T.w (u + J)))).val.restrictScalars aux_sym_7787) (φ.restrictScalars aux_sym_7787)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.aux_sym_3475 u) _ ⟨T.w u i, subset_adjoin aux_sym_7787 _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end AuxNs3324
end
end aux_sym_10583
