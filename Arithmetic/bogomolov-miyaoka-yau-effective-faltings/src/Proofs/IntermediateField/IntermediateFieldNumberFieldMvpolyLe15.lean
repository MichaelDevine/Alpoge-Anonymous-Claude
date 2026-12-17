module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.NumberField.NumberFieldDerivationMvpoly46
public import Proofs.MvPolynomial.MvpolyFinsetCardLe8
public import Proofs.MvPolynomial.MvpolyFinsetCardNeZero
public import Proofs.NumberField.NumberFieldMvpolyPolyEq22
public import Proofs.General.AuxLemmas951
public import Proofs.MvPolynomial.MvpolyMatrixDetEq36
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq16
public import Proofs.NumberField.NumberFieldMvpolyPolyEq19
public import Proofs.Polynomial.PolyAlgHomAevalEq
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq
public import Proofs.Matrix.MatrixDetSubmoduleNeZero10
public import Proofs.General.AuxLeLemmas72
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe18
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42
import Proofs.Norm.NormMod3
public import Proofs.NumberField.NumberFieldValuationMvpolyIff
public import Proofs.NumberField.NumberFieldDerivationMvpoly39
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly67
public import Proofs.NumberField.NumberFieldMvpolyLe4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation37

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs4389

section Helpers

private theorem aux_le_lem_2899 (w : ℕ → ℕ) (j m : ℕ) : m ≤ (aux_sym_7037.auxDef_10971 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem aux_lem_10466 : AuxNs3294.auxDef_3312 := by
  classical
  intro G G' aux_sym_5952 h_step_4500 h_step_52749 h_step_34781 g k _ _ θ r h_step_17734 _ ρ hhom ω aux_sym_2720 hω hD F _ _ _ z h_step_54577 hint hns
  have h_step_3241 := hD.aux_sym_4606
  have h_step_48755 : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G := aux_sym_5952.1
  have hL : aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 G := h_step_4500 G fun _ => le_rfl
  have h_step_51424 := hL.norm
  have h_step_30606 := hL.aux_lem_316
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_le_lem_384 F]
  obtain ⟨o, h_step_6787, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have h_step_1544 : z' o = 1 := by simp [hz', hc, ho]
  have h_step_46627 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.aux_sym_2182 z = ω.aux_sym_2182 z' := (ω.eq_of_number_field_lem_22 z hc0).symm
  have h_step_33317 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.aeval_eq_of_mvpoly_lem_2 c z
    rw [h_step_54577 i, mul_zero] at h
    rw [← h]
    congr 1
  have h_step_48661 : ¬ ω.AuxNs5216 fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.aux_iff_lem_1359 _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, h_step_17902, hB₀, h_step_40854, h_step_34908, hP⟩ := mvpoly_poly_ne_zero_of_number_field_lem h_step_3241 F z' o h_step_1544
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have h_step_41771 : none ∉ T₀ := by simp [hT₀]
  have h_step_17513 : some o ∉ T₀ := by simp [hT₀]
  have h_step_26135 : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, aux_sym_6104, hj, h_step_7336, hxs, hbs, h_step_38953, hex⟩ :=
    aux_sym_7037.mvpoly_finset_le_lem_3 h_step_17902 (fun i _ => hB₀ i) (aux_sym_7037.auxDef_5892 G)
  set m := (aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[j] (aux_sym_7037.auxDef_14122 g)
  have h_step_47391 : r + 1 ≤ g := h_step_3241.aux_le_lem_9187
  have aux_sym_7610 : aux_sym_7037.auxDef_14122 g ≤ m := aux_le_lem_2899 _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold aux_sym_7037.auxDef_14122; nlinarith) aux_sym_7610
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := aux_le_lem_4656 aux_sym_5952 g (finrank ℚ F) j (by omega)
  have h_step_50408 : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (h_step_7336 h)
  have h_step_13406 : ¬ aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G (aux_sym_7037.aux_sym_3567 G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold aux_sym_7037.auxDef_5892; omega))
  have h_step_3240 :
      ¬ aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G (max (aux_sym_7037.auxDef_9762 m) (G (aux_sym_7037.auxDef_9762 m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold aux_sym_7037.auxDef_5892; omega))
  rw [h_step_46627, hbc]
  have h_step_1230 : 0 ≤ (G' g : ℝ) * ω.aux_sym_2182 z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.le_of_number_field_lem_72 z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := aux_sym_7037.finrank_card_le_of_number_field_lem h_step_30606 hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have aux_sym_1276 : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        aux_sym_5167.V.aux_sym_7037.auxDef_4561 G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G' g (finrank ℚ F) : ℝ) := by exact_mod_cast aux_sym_1276
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left h_step_1230
  obtain ⟨w, hw0, h_step_41654, hw⟩ := aux_lem_17129 T aux_sym_6104 x hxs
  have h_step_9057 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := alg_hom_eq_of_poly_aeval_lem_3 (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (h_step_50408 none h_step_41771)
      rw [h_step_38953 none h_step_41771, h_step_34908, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (h_step_50408 _ h_step_17513)
    rw [h_step_38953 _ h_step_17513, h_step_40854, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, h_step_17308, hind⟩ := localization_alg_hom_eq_zero_of_mvpoly_lem T aux_sym_6104 x w hw0 h_step_41654 hw
  have h_step_15602 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [h_step_9057]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_9762 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh aux_sym_8036
    refine aux_sym_7037.aeval_ne_zero_of_mvpoly_finset_lem h_step_51424 h_step_30606 h_step_52749 hxs
      (fun i hi => (hbs i hi).mono (aux_sym_7037.aux_sym_901 m)) (hcard.trans (aux_sym_7037.aux_sym_901 m)) _
      hspec ?_ ?_ h_step_3240 h hh ?_
    · convert h_step_17308 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert aux_sym_8036 <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [h_step_15602]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, h_step_3807, h_step_36913, h_step_3931⟩ :=
    mvpoly_localization_eq_of_intermediate_field_lem (k := k) T aux_sym_6104 x hxs w hw0 h_step_41654 hw some o hwo hgen
  have h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_step_47419⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [aeval_eq_of_mvpoly_alg_hom_lem_7 θ q x rfl, h_step_47419]
      exact h_step_33317 i
    have h_step_30850 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra aux_sym_8036
      exact hnew q (hq.mono (hgm.trans (aux_sym_7037.aux_sym_901 m))) aux_sym_8036 hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (aux_sym_9076 θ q) := by
          rw [comp_aeval_apply, h_step_47419]
          exact congrArg (fun y => aeval y (ρ i)) (funext h_step_36913)
      _ = 0 := by
          refine (aeval_eq_of_mvpoly_alg_hom_lem_7 θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h_step_15602).symm.trans ?_
          convert h_step_30850 <;> exact Subsingleton.elim _ _
  have aux_sym_5944 : ω.auxDef_5983 Z.o Z.ξ := ⟨by rw [h_step_3807]; exact h_step_6787, Z.one, h_step_3592⟩
  have h_step_26873 := ω.submodule_eq_lem_7 aux_sym_2720 Z aux_sym_5944
  obtain ⟨I₀, hI₀⟩ := aux_ne_zero_lem_465 _ h_step_26873
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I / Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω.aux_sym_4606 a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := AuxNs3294.finrank_log_le_of_intermediate_field_lem_6 h_step_48755 hL h_step_34781 ω hD z' o h_step_1544 h_step_6787 T aux_sym_6104 x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_step_41654 hw h_step_9057 Z e ν
      h_step_3807 h_step_36913 h_step_3931 h_step_3592 I₀ hI₀ hnew halg h_step_13406
    have h_step_44231 : (auxDef_4840 G m : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_1501 aux_sym_5952 g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right h_step_44231 (ω.le_of_number_field_lem_72 z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (AuxNs3590.alg_hom_of_intermediate_field_number_field_lem aux_lem_8043 ω hω h_step_3241 z' o h_step_1544 h_step_6787 T aux_sym_6104 x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_step_41654 hw h_step_9057
      Z e ν h_step_3807 h_step_36913 h_step_3931 h_step_3592 I₀ hI₀ hnew halg) h_step_48661

end AuxNs3019.AuxNs3294
