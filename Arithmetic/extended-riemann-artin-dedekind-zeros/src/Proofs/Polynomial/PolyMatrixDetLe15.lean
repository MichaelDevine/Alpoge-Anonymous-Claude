module
public import Proofs.Polynomial.PolyFinsetCard16
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.General.EnnrealEq2
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_10033

theorem ennreal_le_of_matrix_lem_3 {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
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

theorem eq_of_matrix_det_lem_97 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    auxDef_4167 p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • auxDef_4167 (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • auxDef_4167 (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [auxDef_4167, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem ennreal_le_of_multiset_lem {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.aux_sym_10349 (aux_sym_154 p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (aux_sym_3844.aux_sym_6360 (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) -
        aux_sym_3844.aux_sym_6360 (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))).map (aux_sym_8762 p (d + 1)))
        ((A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))).map (aux_sym_8762 p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have h_step_18213 : E.toAuxStruct29.aux_sym_10349 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_154] at h ⊢
      linear_combination -h
  have hBc : (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)).aux_sym_254 (auxDef_4167 (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d :=
    eq_of_card_multiset_lem E.toAuxStruct29 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) h_step_18213 hcard
  have aux_sym_5181 : aux_sym_279.aux_decl_255 (aux_sym_8762 p (d + 1)) (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) =
      aux_sym_279.aux_sym_4418 (auxDef_4167 p.2 (-p.1) d) (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d) := by
    simp only [aux_sym_279.aux_decl_255, aux_sym_279.aux_sym_4418]
    rw [AuxNs4796.aux_eq_lem_2212, aux_eq_lem_10214 hoff.1 d, AuxNs4796.aux_eq_lem_938, Int.cast_neg, ← hBc,
      AuxStruct26.Sub.aux_eq_lem_36, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := AuxNs4796.matrix_eq_lem_64 hp.symm.neg_right d
  have h_step_2843 : A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_8762 p (d + 1)) ⊥ =
      (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).map (auxDef_4167 p.2 (-p.1) d) := by
    rw [← aux_sym_279.of_matrix_lem_71, aux_sym_5181, aux_sym_279.eq_of_matrix_lem_125 ℓ hs]
  have h_step_52007 : auxDef_4167 p.2 (-p.1) d = (p.2 * E.aux_sym_9587 v 1 1 + p.1 * E.aux_sym_9587 v 1 0) • auxDef_4167 (E.aux_sym_9587 v 0 0) (E.aux_sym_9587 v 0 1) d +
      (-E.u v p) • auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d := eq_of_matrix_det_lem_97 (E.one v) p d
  have h_step_44554 := (A.fld_288 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).1
  have hX := A.fld_288 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.fld_288 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))
  have h1 : (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).map (auxDef_4167 (E.aux_sym_9587 v 0 0) (E.aux_sym_9587 v 0 1) d) ≤
      A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)) := by
    refine (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone ?_)
    have aux_sym_6981 : ((E.aux_sym_9587 v 0 0 : ℤ) : ℚ) = E.toAuxStruct29.g v 0 0 := by rw [E.cast v]; rfl
    have h_step_39727 : ((E.aux_sym_9587 v 0 1 : ℤ) : ℚ) = E.toAuxStruct29.g v 0 1 := by rw [E.cast v]; rfl
    rw [AuxNs4796.aux_eq_lem_938, eq_of_multiset_lem_12 E.toAuxStruct29 (d + 1) v m d, aux_sym_6981, h_step_39727]
    exact AuxStruct26.Sub.le_of_matrix_lem_3 _ _
  have h2 : (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).map (auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d) ≤
      A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone ?_)
    rw [AuxNs4796.aux_eq_lem_938]
    exact le_of_card_multiset_lem_5 E.toAuxStruct29 hcard _ _
  have aux_sym_2752 : (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).map (auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.matrix_fld_28 _ _ h_step_44554.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (AuxNs4796.aux_ne_zero_lem_900 E hoff v)
  have aux_sym_1515 : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d) ≤
      (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ (E.u v p)) (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) := by
    have aux_sym_4595 : (-E.u v p) • auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * auxDef_4167 (E.aux_sym_9587 v 1 0) (E.aux_sym_9587 v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [aux_sym_4595, ← AuxStruct26.Sub.aux_eq_lem_195, A.aux_sym_3447 ℓ _ aux_sym_2752 _ hu0, aux_sym_1515]
    exact (aux_sym_223.aux_sym_4375 _ aux_sym_2752 hX.1.1).2 h2
  have hK : A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_8762 p (d + 1)) ⊥ ≤
      A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ (E.u v p)) (A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [h_step_2843, h_step_52007]
    exact (AuxNs4651.le_of_matrix_lem _ _ _).trans (sup_le_sup ((AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans h1) h2')
  have h_step_7688 := ennreal_le_of_matrix_lem_3 hX.1 hY.1
    ((A.aux_sym_2528 ℓ).monotone (le_of_card_multiset_lem_4 E.toAuxStruct29 (by omega) v)) (aux_sym_8762 p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at h_step_7688

end aux_sym_9833
