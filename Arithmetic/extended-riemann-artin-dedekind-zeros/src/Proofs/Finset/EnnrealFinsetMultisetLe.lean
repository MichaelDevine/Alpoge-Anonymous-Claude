module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixFilter4
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Polynomial.PolyMatrixDetLe15

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_10033

theorem ennreal_sum_le_lem_2 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.aux_sym_10349 (aux_sym_154 p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.aux_sym_5734) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = aux_sym_3844.aux_sym_6360 (E.aux_sym_10797 e e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_8762 p e) (E.aux_decl_973 e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = aux_sym_3844.aux_sym_6360 (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (d + 1)) ∧
      E.aux_decl_973 (d + 1) ≤ cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))).map (aux_sym_8762 p (d + 1)))
          ((A.aux_sym_2528 ℓ (E.aux_decl_973 (d + 1))).map (aux_sym_8762 p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [aux_eq_lem_14909]
      · rw [aux_eq_lem_14909]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have aux_sym_3145 : cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1) ≤ cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1) :=
        le_of_card_multiset_lem_4 E.toAuxStruct29 (by omega) v
      have hlg := aux_sym_3844.aux_le_lem_1915 aux_sym_3145
      set Δ : ℝ := aux_sym_3844.aux_sym_6360 (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) -
        aux_sym_3844.aux_sym_6360 (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)) with hΔ
      have h_step_36501 : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans aux_sym_3145, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have aux_sym_5024 := ennreal_le_of_multiset_lem E hp hoff ℓ d v m
        have hb01 := ((A.aux_sym_2528 ℓ).monotone aux_sym_3145)
        have h_step_19912 := ((A.aux_sym_2528 ℓ).monotone hle)
        have hsplit := AuxStruct318.aux_eq_lem_15241 (A.pl ℓ).T.toAuxStruct318
          (AuxStruct26.Sub.aux_lem_91 (aux_sym_8762 p (d + 1)) (h_step_19912.trans hb01))
          ((A.aux_sym_2528 ℓ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))).map (aux_sym_8762 p (d + 1)))
        rw [sup_eq_left.2 (AuxStruct26.Sub.aux_lem_91 _ hb01), sup_eq_right.2 (AuxStruct26.Sub.aux_lem_91 _ h_step_19912),
          inf_eq_right.2 (AuxStruct26.Sub.aux_lem_91 _ hb01), inf_eq_left.2 (AuxStruct26.Sub.aux_lem_91 _ h_step_19912)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add aux_sym_5024 (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (finsetMultisetDef E.toAuxStruct29)
  rw [aux_eq_lem_2396 E.toAuxStruct29 (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold aux_sym_279.matrixEnnrealNnrealDef_2
  apply AuxStruct318.aux_le_lem_5168 (A.pl ℓ).T.toAuxStruct318
  calc (A.aux_sym_2528 ℓ (E.aux_sym_10797 (d + 1) (d + 1))).map (aux_sym_8762 p (d + 1))
      ≤ A.aux_sym_2528 ℓ ((E.aux_sym_10797 (d + 1) (d + 1)).map (aux_sym_9362 ℚ (aux_sym_8762 p (d + 1)))) := A.aux_sym_6195 ℓ _ _
    _ = A.aux_sym_2528 ℓ ((E.aux_decl_973 (d + 1)).map (aux_sym_9362 ℚ (aux_sym_8762 p (d + 1)))) := by
      rw [AuxNs4796.aux_eq_lem_2212, ← E.aux_eq_lem_8791 (d + 1) hoff.1, E.aux_eq_lem_3714 (d + 1) hoff]

end aux_sym_9833
