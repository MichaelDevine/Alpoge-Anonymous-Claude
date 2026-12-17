module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Polynomial.PolyMatrixDetLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249
namespace MatrixEnnrealNs

theorem ennreal_le_of_matrix_lem {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.AuxNs94 X) (hY : T.AuxNs94 Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ ≤ Y ⊔ T.aux_sym_9569 q X) :
    ENNReal.ofReal (q * (T.aux_sym_332 X - T.aux_sym_332 Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [AuxStruct318.eq_of_matrix_lem_687 T.toAuxStruct318 t hYX]
  refine le_trans ?_ (AuxStruct318.aux_le_lem_9646 T.toAuxStruct318 X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.aux_sym_332 X) ≤ T.rel X (Y ⊔ T.aux_sym_9569 q X) + ENNReal.ofReal (q * T.aux_sym_332 Y) := by
    rw [← AuxNs4651.ennreal_eq_lem_11 hX hYX hq, ← T.toAuxStruct318.fld_2898 Y (T.aux_sym_9569 q (T.o.pow ι)), hY.2.2 q hq, hY.aux_eq_lem_9031 hq]
  have hrk : 0 ≤ q * T.aux_sym_332 Y := mul_nonneg hq (by unfold aux_sym_223.aux_sym_332; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem ennreal_nnreal_le_of_matrix_lem {A : aux_sym_279} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (aux_sym_10652 : S ≤ S') (h_step_5657 : aux_sym_279.aux_sym_4418 ev S = aux_sym_279.aux_sym_4418 ev S')
    (aux_sym_5181 : aux_sym_279.aux_decl_255 ev S' = aux_sym_279.aux_sym_4418 (l - u • l') K) (hl : aux_sym_279.aux_sym_4418 l K ≤ S) (hl' : aux_sym_279.aux_sym_4418 l' K ≤ S') :
    A.matrixEnnrealNnrealDef_2 ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S' - aux_sym_3844.aux_sym_6360 S) ≤ A.matrixEnnrealNnrealDef_2 ℓ ev S := by
  have hX := A.fld_288 ℓ S'
  have hY := A.fld_288 ℓ S
  have hK0 := (A.fld_288 ℓ K).1
  have hYX : A.aux_sym_2528 ℓ S ≤ A.aux_sym_2528 ℓ S' := (A.aux_sym_2528 ℓ).monotone aux_sym_10652
  have h_step_2843 : A.aux_sym_2528 ℓ S' ⊓ AuxStruct26.Sub.aux_sym_254 ev ⊥ = (A.aux_sym_2528 ℓ K).map (l - u • l') := by
    rw [← aux_sym_279.of_matrix_lem_71, aux_sym_5181, aux_sym_279.eq_of_matrix_lem_125 ℓ hs]
  have h1 : (A.aux_sym_2528 ℓ K).map l ≤ A.aux_sym_2528 ℓ S := (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone hl)
  have h2 : (A.aux_sym_2528 ℓ K).map l' ≤ A.aux_sym_2528 ℓ S' := (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone hl')
  have aux_sym_2752 : (A.aux_sym_2528 ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_fld_28 _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have aux_sym_1515 : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.aux_sym_2528 ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ u) (A.aux_sym_2528 ℓ S') := by
    have aux_sym_4595 : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [aux_sym_4595, ← AuxStruct26.Sub.aux_eq_lem_195, A.aux_sym_3447 ℓ _ aux_sym_2752 _ hu0, aux_sym_1515]
    exact (aux_sym_223.aux_sym_4375 _ aux_sym_2752 hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.aux_sym_2528 ℓ S' ⊓ AuxStruct26.Sub.aux_sym_254 ev ⊥ ≤ A.aux_sym_2528 ℓ S ⊔ (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ u) (A.aux_sym_2528 ℓ S') := by
    rw [h_step_2843, hsplit]
    exact (AuxNs4651.le_of_matrix_lem _ _ _).trans (sup_le_sup h1 h2')
  have h_step_7688 := ennreal_le_of_matrix_lem hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at h_step_7688
  have hB : (A.aux_sym_2528 ℓ S').map ev ≤ A.aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ ev)) := by
    have := A.aux_sym_6195 ℓ ev S'
    have e : S.map (aux_sym_9362 ℚ ev) = S'.map (aux_sym_9362 ℚ ev) := h_step_5657
    rw [e]; exact this
  have hm : (A.aux_sym_2528 ℓ S).map ev ≤ (A.aux_sym_2528 ℓ S').map ev := AuxStruct26.Sub.aux_lem_91 ev hYX
  unfold aux_sym_279.matrixEnnrealNnrealDef_2
  have hS : S'.map (aux_sym_9362 ℚ ev) = S.map (aux_sym_9362 ℚ ev) := h_step_5657.symm
  rw [hS]
  have hch := AuxStruct318.aux_eq_lem_15241 (A.pl ℓ).T.toAuxStruct318 (hm.trans hB) ((A.aux_sym_2528 ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (aux_sym_3844.aux_sym_6360 S' - aux_sym_3844.aux_sym_6360 S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S' - aux_sym_3844.aux_sym_6360 S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right h_step_7688 _

end MatrixEnnrealNs
end aux_sym_9833.Field
