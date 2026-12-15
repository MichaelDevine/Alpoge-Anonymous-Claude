import Proofs.SchemesCurves.ArtinGaloisNs3042PolyCoeffEq
import Proofs.ArtinGalois.JFinrankEq42
import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section
variable {S : WittSubspaceNs1120 ArtinGaloisStruct462} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
namespace ArtinGaloisNs1476
variable (T : ArtinGaloisNs1476 S Ω) {u n m : ℕ}
theorem artin_galois_eq_lem_4238 {K L : Type} [Field K] [Field L] [Algebra ArtinGaloisStruct462 K] [Algebra ArtinGaloisStruct462 L] (φ : K →ₐ[ArtinGaloisStruct462] L) (J : ℕ)
    (y : S.ι → K) : S.matrix_linear_exists_lem_20^[J] (φ ∘ y) = φ ∘ S.matrix_linear_exists_lem_20^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem abs_eq_lem_112 (u J : ℕ) : S.matrix_linear_exists_lem_20^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem artin_galois_eq_lem_4432 {M L : Type} [Field M] [Field L] [Algebra ArtinGaloisStruct462 M] [Algebra ArtinGaloisStruct462 L] (v : M →ₐ[ArtinGaloisStruct462] Ω) (φ : M →ₐ[ArtinGaloisStruct462] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.ArtinGaloisNs2186 (φ ∘ y) ∧ S.matrix_linear_exists_lem_20^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [artin_galois_eq_lem_4238]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← artin_galois_eq_lem_4238, h1, h0, T.abs_eq_lem_112]
theorem finrank_le_lem_54 (u J : ℕ) : (T.ConvexMeasureNs736 u).relfinrank (T.ConvexMeasureNs736 (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.ConvexMeasureNs736 u).relfinrank (T.ConvexMeasureNs736 (u + J)) ∧ (T.ConvexMeasureNs736 u).relfinrank (T.ConvexMeasureNs736 (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.artin_galois_le_lem_1866 (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.schemes_curves_ne_zero_lem_140 (u := u) (g := T.s u 0) (e := 1) (by simp [IsArtinGaloisMemPred58, h0]) J
      rw [IsArtinGaloisMemPred58, mul_one] at this
      exact_mod_cast this
    have := ArtinGaloisNs3042.J.finrank_eq_lem_178 (T.artin_galois_le_lem_1126 (Nat.le_add_right u J)) (T.schemes_curves_eq_lem_1450 u) (T.schemes_curves_eq_lem_1450 _) _ (T.schemes_curves_eq_lem_3488 (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.schemes_curves_eq_lem_3488 u).2, (T.schemes_curves_eq_lem_3488 _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
    have e : extendScalars hle = adjoin (T.ConvexMeasureNs736 u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.ConvexMeasureNs736 (u + J) ≤ (adjoin (T.ConvexMeasureNs736 u) (Set.range (T.w (u + J)))).restrictScalars ArtinGaloisStruct462 from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin ArtinGaloisStruct462 _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.ConvexMeasureNs736 u) _ hx
      · exact (adjoin (T.ConvexMeasureNs736 u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin ArtinGaloisStruct462 _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (ArtinGaloisNs3042.J.convex_measure_le_lem_1108 (T.w (u + J)) (fun i => ?_) _ (S.abs_eq_lem_744 J z) fun φ => ?_).imp_right
      (·.trans (S.ncard_abs_le_lem_64 J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.ConvexMeasureNs736 u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.submodule_le_lem_68 u a))
        (IsIntegral.isAlgebraic ((T.artin_galois_iff_lem_806 _ u _).1 (T.abs_exists_lem_172 (u + J) i)))).isIntegral (K := T.ConvexMeasureNs736 u)
    · exact (T.artin_galois_eq_lem_4432 ((adjoin (T.ConvexMeasureNs736 u) (Set.range (T.w (u + J)))).val.restrictScalars ArtinGaloisStruct462) (φ.restrictScalars ArtinGaloisStruct462)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.ConvexMeasureNs736 u) _ ⟨T.w u i, subset_adjoin ArtinGaloisStruct462 _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end ArtinGaloisNs1476
end
end ArtinGaloisNs3042
