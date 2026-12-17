module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Finset.EnnrealFinsetMultisetLe

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4286

open aux_sym_4249 aux_sym_4249.aux_sym_10033

theorem of_matrix_lem_44 {A : aux_sym_279} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (h_step_4428 : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ Z).map t) ((A.aux_sym_2528 ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ Z).map t) ((A.aux_sym_2528 ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ Y).map t) ((A.aux_sym_2528 ℓ X).map t) := by
  have hb01 := (A.aux_sym_2528 ℓ).monotone h_step_4428
  have h_step_19912 := (A.aux_sym_2528 ℓ).monotone hXY
  have hsplit := AuxStruct318.aux_eq_lem_15241 (A.pl ℓ).T.toAuxStruct318
    (AuxStruct26.Sub.aux_lem_91 t (h_step_19912.trans hb01)) ((A.aux_sym_2528 ℓ Y).map t)
  rw [sup_eq_left.2 (AuxStruct26.Sub.aux_lem_91 _ hb01), sup_eq_right.2 (AuxStruct26.Sub.aux_lem_91 _ h_step_19912),
    inf_eq_right.2 (AuxStruct26.Sub.aux_lem_91 _ hb01), inf_eq_left.2 (AuxStruct26.Sub.aux_lem_91 _ h_step_19912)] at hsplit
  exact hsplit

theorem ennreal_multiset_le_lem {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.aux_sym_10349 (aux_sym_154 p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1) ≤
        aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (aux_sym_8762 p (d + 1)))
          ((A.aux_sym_2528 ℓ (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))).map (aux_sym_8762 p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have aux_sym_3145 : aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      aux_sym_9833.le_of_card_multiset_lem_4 E.toAuxStruct29 (by omega) v
    refine ⟨hle.trans aux_sym_3145, ?_⟩
    have aux_sym_5024 := aux_sym_9833.ennreal_le_of_multiset_lem E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [of_matrix_lem_44 ℓ (aux_sym_8762 p (d + 1)) hle aux_sym_3145]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add aux_sym_5024 hrel)

end aux_sym_10207.aux_sym_4778.AuxNs4286
