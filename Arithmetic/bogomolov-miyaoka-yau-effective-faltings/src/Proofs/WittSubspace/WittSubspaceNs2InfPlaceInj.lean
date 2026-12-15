import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace WittSubspaceNs886

variable {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462]

theorem inf_place_inj_eq_lem (T : Ext E) : Function.Injective T.inf := by
  intro v w h
  apply InfinitePlace.ext
  intro a
  rw [← T.inf_eq v a, ← T.inf_eq w a, h]

theorem inj_eq_lem_468 (T : Ext E) : Function.Injective T.fin := by
  intro v w h
  apply Subtype.ext
  apply AbsoluteValue.ext
  intro a
  have h1 := T.mvpoly_poly_exists_lem_152 v a
  have h2 := T.mvpoly_poly_exists_lem_152 w a
  rw [h] at h1
  exact h1.symm.trans h2

theorem witt_subspace_ne_of_inf_place_fin_place_lem (T : Ext E) (v : InfinitePlace E) (w : FinitePlace E) : T.inf v ≠ T.fin w := by
  intro h
  have h1 := T.inf_eq v ((2 : ℕ) : E)
  have h2 := T.mvpoly_poly_exists_lem_152 w ((2 : ℕ) : E)
  rw [h, h2, InfinitePlace.map_natCast] at h1
  have hna : IsNonarchimedean (fun x : E => w x) := fun a b => FinitePlace.add_le w a b
  have h3 : w ((2 : ℕ) : E) ≤ 1 :=
    hna.apply_natCast_le_one (n := 2) (by simp) (map_one w)
  rw [h1] at h3
  norm_num at h3

theorem tower : IsScalarTower ℚ E ArtinGaloisStruct462 :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem witt_subspace_eq_lem_1524 : Algebra.IsAlgebraic E ArtinGaloisStruct462 := by
  have := tower (E := E)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) E

end WittSubspaceNs886

open WittSubspaceNs886 in
theorem WittSubspaceNs886 : IsWittSubspaceEqPred1080 := by
  intro E _ _ _
  have := tower (E := E)
  have := witt_subspace_eq_lem_1524 (E := E)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T φ ψ
    refine ⟨fun u => if h : ∃ v, T.inf v = u then φ h.choose
      else if h' : ∃ v, T.fin v = u then ψ h'.choose else 0, ?_, ?_⟩
    · intro v
      have h : ∃ w, T.inf w = T.inf v := ⟨v, rfl⟩
      simp only [dif_pos h]
      rw [inf_place_inj_eq_lem T h.choose_spec]
    · intro v
      have hn : ¬ ∃ w, T.inf w = T.fin v := fun ⟨w, hw⟩ => witt_subspace_ne_of_inf_place_fin_place_lem T w v hw
      have h : ∃ w, T.fin w = T.fin v := ⟨v, rfl⟩
      simp only [dif_neg hn, dif_pos h]
      rw [inj_eq_lem_468 T h.choose_spec]
  · intro Z
    have : IsAlgClosure E ArtinGaloisStruct462 := ⟨inferInstance, inferInstance⟩
    let L := IntermediateField.adjoin E (Z : Set ArtinGaloisStruct462)
    have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
    have : NumberField L := NumberField.of_module_finite E L
    refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      exact ⟨algebraMap E L c, (IsScalarTower.algebraMap_apply E L ArtinGaloisStruct462 c).symm⟩
    · intro a ha
      exact ⟨⟨a, IntermediateField.subset_adjoin E _ ha⟩, rfl⟩
  · intro a ha
    have : IsAlgClosure E ArtinGaloisStruct462 := ⟨inferInstance, inferInstance⟩
    have hfix := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E ArtinGaloisStruct462)
    rw [IntermediateField.fixingSubgroup_bot] at hfix
    have hmem : a ∈ IntermediateField.fixedField (⊤ : Subgroup (ArtinGaloisStruct462 ≃ₐ[E] ArtinGaloisStruct462)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => ha γ
    rw [hfix, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  · unfold IsSumLtPred
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero E
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  · intro n hn
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpos : ∀ v : FinitePlace E, 0 < v n := fun v => FinitePlace.pos_iff.mpr hn'
    have matrix_eq_lem_1888 := FinitePlace.hasFiniteMulSupport hn'
    constructor
    · apply Set.Finite.subset matrix_eq_lem_1888
      intro v core_arithmetic_eq_lem_15176
      simp only [Function.mem_support, Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
      intro h1
      apply core_arithmetic_eq_lem_15176
      rw [h1, Real.log_one]
    · rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hn']
      have hnorm : Algebra.norm ℚ (n : E) = (n : ℚ) ^ finrank ℚ E := by
        rw [show (n : E) = algebraMap ℚ E n by simp, Algebra.norm_algebraMap]
      rw [hnorm]
      push_cast
      rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

end Arithmetic2.Parshin.WittSubspaceNs2
