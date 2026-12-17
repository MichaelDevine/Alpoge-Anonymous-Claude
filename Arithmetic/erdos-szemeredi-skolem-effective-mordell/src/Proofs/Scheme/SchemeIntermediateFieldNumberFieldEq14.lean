import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

theorem eq_of_alg_hom_lem_7 {k R S T : Type} [CommRing k] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] (a : S →ₐ[k] T) (b : R →ₐ[k] S) :
    schemeRingHomDef_27 a ≫ schemeRingHomDef_27 b = schemeRingHomDef_27 (a.comp b) := by
  ext1
  simp [schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem eq_of_intermediate_field_alg_hom_lem_15 {k Ω T : Type} [Field k] [Field Ω] [Algebra k Ω] [Ring T]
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

theorem aux_lem_28077 : auxDef_9203 := by
  intro hU hT hC k _ G _ n hG hn
  classical
  rcases hC k G n hG with h | ⟨R, _, _, j, f, hj, hjn, hf, h_step_18435, -⟩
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
  have h_step_21743 : ¬ Algebra.IsAlgebraic k K := by
    intro halg
    obtain ⟨r, hr⟩ := h_step_18435
    have h1 := (halg.isAlgebraic (f' r)).algHom K.val
    have h2 : K.val (f' r) = algebraMap (RatFunc k) (AuxNs101 k) RatFunc.X := hr
    rw [h2, isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) (AuxNs101 k)).injective] at h1
    exact RatFunc.transcendental_X h1
  have aux_sym_2511 := mt (hU k K hfin) h_step_21743
  simp only [not_forall] at aux_sym_2511
  obtain ⟨s, hs1, x, hx⟩ := aux_sym_2511
  set inc : K →ₐ[k] DualNumber K := TrivSqZeroExt.inlAlgHom k K K
  set Q := schemeRingHomDef_27 (s.comp f') ≫ j
  set P := schemeRingHomDef_27 (inc.comp f') ≫ j
  have aux_sym_6822 : (TrivSqZeroExt.fstHom k K K).comp s = AlgHom.id k K := by
    exact AlgHom.ext fun y => hs1 y
  have h_step_12276 : (TrivSqZeroExt.fstHom k K K).comp inc = AlgHom.id k K := by
    exact AlgHom.ext fun y => rfl
  have h_step_8187 : schemeRingHomDef_27 (TrivSqZeroExt.fstHom k K K) ≫ Q = schemeRingHomDef_27 f' ≫ j := by
    rw [← Category.assoc, eq_of_alg_hom_lem_7, ← AlgHom.comp_assoc, aux_sym_6822,
      AlgHom.id_comp]
  have hP1 : schemeRingHomDef_27 (TrivSqZeroExt.fstHom k K K) ≫ P = schemeRingHomDef_27 f' ≫ j := by
    rw [← Category.assoc, eq_of_alg_hom_lem_7, ← AlgHom.comp_assoc, h_step_12276,
      AlgHom.id_comp]
  have h_step_53006 : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hn
  have hv1 : schemeRingHomDef_27 (TrivSqZeroExt.fstHom k K K) ≫ (Q / P) = 1 := by
    rw [GrpObj.comp_div, h_step_8187, hP1, div_self']
  have h_step_48820 : (Q / P) ^ n = 1 := by
    rw [div_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hjn, MonObj.comp_one,
      MonObj.comp_one, div_self']
  have aux_sym_6589 := hT k K G n (Q / P) h_step_53006 hv1 h_step_48820
  rw [div_eq_one] at aux_sym_6589
  have : IsImmersion j.left := hj
  have hleft := congrArg (fun g => g.left) aux_sym_6589
  simp only [Q, P, Over.comp_left, schemeRingHomDef_27, Over.homMk_left] at hleft
  have h_step_35653 := congrArg CommRingCat.Hom.hom (Spec.map_injective (cancel_mono j.left |>.mp hleft))
  have hcomp : s.comp f' = inc.comp f' := AlgHom.coe_ringHom_injective h_step_35653
  have h_step_39979 : s = inc := by
    apply eq_of_intermediate_field_alg_hom_lem_15
    rintro _ ⟨r, rfl⟩
    exact congrArg (fun g => g r) hcomp
  apply hx
  rw [h_step_39979]
  rfl

end aux_sym_5167.aux_sym_6953.aux_sym_8254
