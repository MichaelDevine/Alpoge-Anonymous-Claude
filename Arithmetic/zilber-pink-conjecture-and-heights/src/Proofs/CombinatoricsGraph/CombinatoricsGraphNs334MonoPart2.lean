import Proofs.ComplexAnalytic.CombinatoricsGraphNs334ComplexAnalyticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334Mono

namespace CombinatoricsGraphNs334

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem CombinatoricsGraphNs868.mono (h : CombinatoricsGraphNs868 H A F) (hAB : A ≤ B) : CombinatoricsGraphNs868 H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem CombinatoricsGraphNs868.congr (h : CombinatoricsGraphNs868 H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : CombinatoricsGraphNs868 H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem CombinatoricsGraphNs868.const (h : IsOfFinOrder z) : CombinatoricsGraphNs868 H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, PolynomialRingsNs2194.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 h
  · exact CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20

theorem CombinatoricsGraphNs868.combinatorics_graph_eq_lem_8 (hz : IsOfFinOrder z) (h : CombinatoricsGraphNs868 H A F) : CombinatoricsGraphNs868 H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (PolynomialRingsNs2194.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 hz).mul (hc d)

theorem CombinatoricsGraphNs868.mvpoly_poly_eq_lem_14 (h : CombinatoricsGraphNs868 H A F) : CombinatoricsGraphNs868 H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.combinatorics_graph_eq_lem_8 hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem CombinatoricsGraphNs868.mul (hF : CombinatoricsGraphNs868 H A F) (hG : CombinatoricsGraphNs868 H B G) :
    CombinatoricsGraphNs868 H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, card_coeff_deg_prop_lem_2 hca hcb⟩

private theorem card_coeff_deg_exists_lem {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, CombinatoricsGraphNs868 H A (F i)) :
    ∃ a, PolynomialRingsNs2194 H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, CombinatoricsGraphNs712 (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using PolynomialRingsNs2194.const (H := H) 0, fun d => ?_⟩
    simpa using CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, CombinatoricsGraphNs868 H A (F i)) :
    CombinatoricsGraphNs868 H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := card_coeff_deg_exists_lem h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, CombinatoricsGraphNs868 H A (F i)) :
    CombinatoricsGraphNs868 H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CombinatoricsGraphNs868.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem CombinatoricsGraphNs868.pow (h : CombinatoricsGraphNs868 H A F) (k : ℕ) :
    CombinatoricsGraphNs868 H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem CombinatoricsGraphNs868.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, CombinatoricsGraphNs868 H A fun ξ => F ξ i j) :
    CombinatoricsGraphNs868 H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have h_abs_hyp_36 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      CombinatoricsGraphNs868 H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.mvpoly_poly_eq_lem_14.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 h_abs_hyp_36
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end CombinatoricsGraphNs334
