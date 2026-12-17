import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs6873

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aeval_eq_of_mvpoly_lem_33 {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (hb : x b ≠ 0)
    (G : MvPolynomial (Fin (M + 1)) L) {n : ℕ} (hG : G.IsHomogeneous n) :
    aeval x G / x b ^ n = aeval (fun i => x i / x b) G := by
  rw [div_eq_iff (pow_ne_zero _ hb), aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hG.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hb)]

theorem aux_sym_8037 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {σ : Type}
    (y : σ → K) (hy : ∀ i, y i ∈ O) (G : MvPolynomial σ L) : aeval y G ∈ O := by
  refine MvPolynomial.induction_on (motive := fun G => aeval y G ∈ O) G (fun a => ?_)
    (fun P Q hP hQ => ?_) (fun P i hP => ?_)
  · simpa using hL a
  · simpa using add_mem hP hQ
  · simpa using mul_mem hP (hy i)

theorem le_of_alg_hom_lem_2 {X : aux_sym_5167.V.aux_sym_956.AuxNs400 L K} (Δ : AuxNs4000 X)
    (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {j : Fin Δ.count} {z : K}
    (h : Δ.aux_decl_540 O j z) :
    O.valuation z ≤ 1 := by
  obtain ⟨b, l, hb, aux_sym_6589, -⟩ := h
  rw [aux_sym_6589, aeval_eq_of_mvpoly_lem_33 X.x b (X.x_ne b) _ (Δ.homogeneous j l)]
  exact (O.valuation_le_one_iff _).2 (aux_sym_8037 O hL _ hb _)

end AuxNs6873

theorem AuxNs6873 : algHomDef_260 := by
  intro L K _ _ _ p m O η
  refine ⟨fun ⟨t, c, z, hc, hz, hη⟩ => ?_, fun X Δ hL ⟨t, c, z, aux_sym_5829, aux_sym_9320, hc, hη⟩ => ?_⟩
  · refine ⟨t, fun a => c a * ∏ e, ∏ i, z a e i, z, fun a => mul_mem (hc a)
      (prod_mem fun e _ => prod_mem fun i _ => hz a e i), hη.trans (Finset.sum_congr rfl
        fun a _ => ?_)⟩
    by_cases h : ∏ e, ∏ i, z a e i = 0
    · obtain ⟨e, -, he⟩ := Finset.prod_eq_zero_iff.1 h
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 he
      have hw : V.aux_sym_956.wedgeD_2 L p (z a e) = 0 :=
        AlternatingMap.map_coord_zero _ i (by simp [hi])
      have ht : (PiTensorProduct.tprod K fun e => V.aux_sym_956.wedgeD_2 L p (z a e) :
          V.aux_sym_956.PluriFormInternal L K p m) = 0 :=
        MultilinearMap.map_coord_zero _ e hw
      rw [ht, smul_zero, smul_zero]
    · rw [mul_div_cancel_right₀ _ h]
  · refine ⟨t, c, z, fun a => ?_, hη⟩
    have h1 : ∏ e, ∏ i, O.valuation (z a e i) ^ (aux_sym_5829 a e i).elim 0 Δ.weight ≤ 1 := by
      refine Finset.prod_le_one fun e _ => Finset.prod_le_one fun i _ => ?_
      have hl := aux_sym_9320 a e i
      cases hlo : aux_sym_5829 a e i with
      | none => simp
      | some j =>
        rw [hlo] at hl
        rcases hl with hq | ⟨hw, -⟩
        · exact pow_le_one'
            (_root_.aux_sym_5167.AuxNs4944.AuxNs6873.le_of_alg_hom_lem_2 Δ O hL hq) _
        · simp [hw]
    have h2 := (hc a).trans h1
    refine (O.valuation_le_one_iff _).1 ?_
    by_contra hn
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hn) Δ.aux_sym_1705.ne'))

end aux_sym_5167.AuxNs4944
