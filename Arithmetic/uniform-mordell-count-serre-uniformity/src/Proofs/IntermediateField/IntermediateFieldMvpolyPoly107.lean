module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field MvPolynomial

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, AuxNs3435.aux_sym_6714 h hb, he⟩

private theorem aeval_eval_eq_of_mvpoly_lem_17 {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem eval_prod_eq_of_poly_lem_5 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem aux_lem_10342 : auxDef_5708 := by
  intro G G' hL hS hR E _ g γ _ c f hc hf aux_sym_706 aux_sym_6822
  classical
  have hG := hL.1
  obtain ⟨h_step_32240, h_step_50180, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, h_step_3820, hAB⟩ := hQ E g (Option γ) c f hc aux_sym_6822 hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, aux_sym_9536 (G g) E.y ((c ∘ some) l) := fun l => aux_sym_10705 (hG.aux_sym_117 g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, aux_sym_388 (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        aux_sym_9536 (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, aux_sym_9536 (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := AuxNs3435.of_mvpoly_option_lem_19 hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have aux_sym_5060 : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [aux_sym_5060, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, aux_sym_9536 (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (h_step_50180 E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using AuxNs3435.mvpoly_lem_66 (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have aux_sym_398 : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [aux_sym_5060, aeval_eval_eq_of_mvpoly_lem_17]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← aux_sym_398, h, Polynomial.eval_zero])
    have aux_sym_8921 : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), aux_sym_398, hp0, aux_sym_8921, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have aux_sym_5102 := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.aux_sym_117 g).le.trans (hG.aux_sym_117 _).le)) hp0
        (aux_sym_8921.trans (hG.aux_sym_117 _).le) hsize aux_sym_5102
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have h_step_19507 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero h_step_3820 aux_sym_706
  obtain ⟨aux_sym_2443, aux_sym_6737, h_step_48587, dA, aux_sym_966, h_step_50433, aux_sym_4330⟩ := key A hA h_step_19507
  obtain ⟨pB, aux_sym_3563, aux_sym_3649, h_step_10505, h_step_35810, h_step_48553, aux_sym_8628⟩ := key B hB h_step_3820
  set x := c none
  set R := aux_sym_2443.roots.toFinset ∪ pB.roots.toFinset
  have aux_sym_8036 : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have aux_sym_5102 := (Polynomial.mem_roots h_step_48587).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, aux_sym_6737] at aux_sym_5102
      exact h_step_19507 aux_sym_5102
    · have aux_sym_5102 := (Polynomial.mem_roots aux_sym_3649).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, aux_sym_3563] at aux_sym_5102
      exact h_step_3820 aux_sym_5102
  have h_step_40890 : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨aux_sym_2443.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (aux_sym_2443.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq h_step_3820 (by rw [mul_comm]; exact hAB)
    rw [hf', ← aux_sym_6737, ← aux_sym_3563, eval_prod_eq_of_poly_lem_5 aux_sym_2443 x R Finset.subset_union_left,
      eval_prod_eq_of_poly_lem_5 pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv aux_sym_2443.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (aux_sym_8036 b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ aux_sym_2443.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard aux_sym_2443 dA) (hcard pB h_step_10505)
      _ ≤ G' g := hL.le (hG.aux_sym_266 (i := 1) le_rfl le_rfl) (by norm_num)
  · have aux_sym_2965 : aux_sym_9536 (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (aux_sym_4330 b (Multiset.mem_toFinset.1 hb)).1
      · exact (aux_sym_8628 b (Multiset.mem_toFinset.1 hb)).1
    exact aux_sym_10705 (hL.le (i := 3) le_rfl (by norm_num)) aux_sym_2965
  · have hinv := (h_step_32240 E _ _ _ h_step_35810 h_step_35810).2.2.2.1
    have hlead := aux_sym_10705 (hG.aux_sym_117 _).le aux_sym_966
    exact aux_sym_10705 (hL.le (i := 4) le_rfl (by norm_num)) (h_step_32240 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem h_step_50433 (inv_mem h_step_48553)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (aux_sym_4330 b (Multiset.mem_toFinset.1 hb)).2
    · exact (aux_sym_8628 b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := h_step_40890 aux_sym_2443 dA b
    have h2 := h_step_40890 pB h_step_10505 b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end aux_sym_5167.V.AuxNs1934.AuxNs228
