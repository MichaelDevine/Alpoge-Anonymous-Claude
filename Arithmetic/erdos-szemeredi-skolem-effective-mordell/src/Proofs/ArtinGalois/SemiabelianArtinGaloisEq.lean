import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

theorem artin_galois_eq_lem_270 {k R S T : Type} [CommRing k] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] (a : S →ₐ[k] T) (b : R →ₐ[k] S) :
    specMap a ≫ specMap b = specMap (a.comp b) := by
  ext1
  simp [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem artin_galois_eq_lem_5450 {k Ω T : Type} [Field k] [Field Ω] [Algebra k Ω] [Ring T]
    [Algebra k T] {S : Set Ω} (a b : IntermediateField.adjoin k S →ₐ[k] T)
    (h : ∀ x (hx : x ∈ S), a ⟨x, IntermediateField.subset_adjoin k S hx⟩ =
      b ⟨x, IntermediateField.subset_adjoin k S hx⟩) : a = b := by
  ext ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e : (⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩ :
        IntermediateField.adjoin k S) = algebraMap k _ c := rfl
    rw [e, a.commutes, b.commutes]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ihx =>
    have e : (⟨x⁻¹, inv_mem hx⟩ : IntermediateField.adjoin k S) = (⟨x, hx⟩)⁻¹ := rfl
    rw [e]
    set z : IntermediateField.adjoin k S := ⟨x, hx⟩
    by_cases hz : z = 0
    · simp [hz]
    · have h1 : a z⁻¹ * a z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
      have h2 : a z * b z⁻¹ = 1 := by rw [ihx, ← map_mul, mul_inv_cancel₀ hz, map_one]
      exact left_inv_eq_right_inv h1 h2

theorem abs_eq_lem_1310 : IsSchemesCurvesEqPred278 := by
  intro hU hT hC k _ G _ n hG hn
  classical
  rcases hC k G n hG with h | ⟨R, _, _, j, f, hj, hjn, hf, h_step_hyp_20834, -⟩
  · exact h
  exfalso
  set K := IntermediateField.adjoin k (Set.range f) with hK
  let f' : R →ₐ[k] K :=
    f.codRestrict K.toSubalgebra (fun r => IntermediateField.subset_adjoin k _ ⟨r, rfl⟩)
  have hfin : Algebra.EssFiniteType k K := by
    obtain ⟨s, hs⟩ := hf.out
    refine IntermediateField.essFiniteType_iff.mpr ⟨s.image f, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff, Finset.coe_image]
      rintro _ ⟨r, -, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      have hr : r ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
      have h1 : f r ∈ (Algebra.adjoin k (s : Set R)).map f := ⟨r, hr, rfl⟩
      rw [AlgHom.map_adjoin, ← Finset.coe_image] at h1
      exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  have h_not_hyp_96 : ¬ Algebra.IsAlgebraic k K := by
    intro halg
    obtain ⟨r, hr⟩ := h_step_hyp_20834
    have h1 := (halg.isAlgebraic (f' r)).algHom K.val
    have h2 : K.val (f' r) = algebraMap (RatFunc k) (ArtinGaloisNs8 k) RatFunc.X := hr
    rw [h2, isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) (ArtinGaloisNs8 k)).injective] at h1
    exact RatFunc.transcendental_X h1
  have diff_deriv_eq_lem_12 := mt (hU k K hfin) h_not_hyp_96
  simp only [not_forall] at diff_deriv_eq_lem_12
  obtain ⟨s, hs1, x, hx⟩ := diff_deriv_eq_lem_12
  set inc : K →ₐ[k] DualNumber K := TrivSqZeroExt.inlAlgHom k K K
  set Q := specMap (s.comp f') ≫ j
  set P := specMap (inc.comp f') ≫ j
  have matrix_eq_lem_1888 : (TrivSqZeroExt.fstHom k K K).comp s = AlgHom.id k K := by
    exact AlgHom.ext fun y => hs1 y
  have h_eq_hyp_2152 : (TrivSqZeroExt.fstHom k K K).comp inc = AlgHom.id k K := by
    exact AlgHom.ext fun y => rfl
  have h_step_hyp_9322 : specMap (TrivSqZeroExt.fstHom k K K) ≫ Q = specMap f' ≫ j := by
    rw [← Category.assoc, artin_galois_eq_lem_270, ← AlgHom.comp_assoc, matrix_eq_lem_1888,
      AlgHom.id_comp]
  have hP1 : specMap (TrivSqZeroExt.fstHom k K K) ≫ P = specMap f' ≫ j := by
    rw [← Category.assoc, artin_galois_eq_lem_270, ← AlgHom.comp_assoc, h_eq_hyp_2152,
      AlgHom.id_comp]
  have h_ne_zero_hyp_1976 : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hn
  have hv1 : specMap (TrivSqZeroExt.fstHom k K K) ≫ (Q / P) = 1 := by
    rw [GrpObj.comp_div, h_step_hyp_9322, hP1, div_self']
  have h_eq_hyp_8526 : (Q / P) ^ n = 1 := by
    rw [div_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hjn, MonObj.comp_one,
      MonObj.comp_one, div_self']
  have core_arithmetic_eq_lem_15176 := hT k K G n (Q / P) h_ne_zero_hyp_1976 hv1 h_eq_hyp_8526
  rw [div_eq_one] at core_arithmetic_eq_lem_15176
  have : IsImmersion j.left := hj
  have hleft := congrArg (fun g => g.left) core_arithmetic_eq_lem_15176
  simp only [Q, P, Over.comp_left, specMap, Over.homMk_left] at hleft
  have h_eq_hyp_6194 := congrArg CommRingCat.Hom.hom (Spec.map_injective (cancel_mono j.left |>.mp hleft))
  have hcomp : s.comp f' = inc.comp f' := AlgHom.coe_ringHom_injective h_eq_hyp_6194
  have h_step_hyp_45282 : s = inc := by
    apply artin_galois_eq_lem_5450
    rintro _ ⟨r, rfl⟩
    exact congrArg (fun g => g r) hcomp
  apply hx
  rw [h_step_hyp_45282]
  rfl

end Arithmetic2.AbelianHeights.Semiabelian
