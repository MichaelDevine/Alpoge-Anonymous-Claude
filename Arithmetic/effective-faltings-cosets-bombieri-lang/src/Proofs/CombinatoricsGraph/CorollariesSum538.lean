module
public import Proofs.CoreArithmetic.CorollariesMono26
public import Proofs.CombinatoricsGraph.CorollariesMono22
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart3
public import Proofs.LinearRecurrence.CorollariesCoeffNatDeg

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def sumDef_538 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (monoDef_26 c * ∑ k ∈ Finset.range (monoDef_26 c), monoDef_22 k (g k)) ^ monoDef_26 c +
    monoDef_26 c + ∑ k ∈ Finset.range (monoDef_26 c), monoDef_22 k (g k)

def IsCombinatoricsGraphLePred2 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := sumDef_538 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma combinatorics_graph_le_lem_1592 (c : ℕ) : 1 ≤ monoDef_26 c := by
  unfold monoDef_26
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem combinatorics_graph_le_lem_1148 {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    sumDef_538 c g ≤ sumDef_538 c' g' := by
  unfold sumDef_538
  have hL : monoDef_26 c ≤ monoDef_26 c' := mono_eq_lem_78 hc
  have val_fld_5668 : 1 ≤ monoDef_26 c := combinatorics_graph_le_lem_1592 c
  have hS : ∑ k ∈ Finset.range (monoDef_26 c), monoDef_22 k (g k) ≤
      ∑ k ∈ Finset.range (monoDef_26 c'), monoDef_22 k (g' k) :=
    (Finset.sum_le_sum fun k _ => mono_eq_lem_12 k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := monoDef_26 c
  set L' := monoDef_26 c'
  set S := ∑ k ∈ Finset.range L, monoDef_22 k (g k)
  set S' := ∑ k ∈ Finset.range L', monoDef_22 k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma sum_mem_lem_1504 (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_eq_lem_828 {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => sumDef_538 (c x) (g x) := by
  have matrix_linear_le_lem_250 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have deriv_coeff_nat_deg_le_lem_6 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => monoDef_26 (c x) := core_arithmetic_lt_lem_762.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + monoDef_22 p.1 (g x p.1) :=
    matrix_linear_le_lem_250.comp (Computable.snd.comp Computable.snd)
      (combinatorics_graph_ne_zero_lem_398.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (monoDef_26 (c x)), monoDef_22 k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [sum_mem_lem_1504]
  unfold sumDef_538
  exact matrix_linear_le_lem_250.comp (matrix_linear_le_lem_250.comp (deriv_coeff_nat_deg_le_lem_6.comp (hmul.comp hL hS) hL) hL) hS

private lemma card_prod_le_lem_14 (n d k : ℕ) : prodDef_106 n d k ≤ (k * max n d) ^ k := by
  unfold prodDef_106
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma combinatorics_graph_le_lem_1430 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ prodDef_106 n d k := by
  have hpos : 0 < prodDef_106 n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ prodDef_106 n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem combinatorics_graph_le_lem_1514 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) {n d k y l : ℕ}
    (h : IsCoprimeLePred12 n d k y l) (artin_galois_exists_lem_838 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ IsCombinatoricsGraphLePred2 K ∧ d ≤ IsCombinatoricsGraphLePred2 K ∧ k ≤ IsCombinatoricsGraphLePred2 K ∧ y ≤ IsCombinatoricsGraphLePred2 K ∧
      l ≤ IsCombinatoricsGraphLePred2 K := by
  have hk : k < monoDef_26 (K 30 (600 ^ 30) 1) := core_arithmetic_lt_lem_470 hK h
  obtain ⟨hnB, h_step_hyp_38314⟩ := combinatorics_graph_le_lem_1140 hK h artin_galois_exists_lem_838
  unfold IsCombinatoricsGraphLePred2 sumDef_538
  set k₀ := monoDef_26 (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, monoDef_22 j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : monoDef_22 k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => monoDef_22 j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_step_hyp_38314.trans hBD
  obtain ⟨core_arithmetic_le_lem_1142, core_arithmetic_exists_lem_828, -, hl, hy⟩ := h
  have h_ne_zero_hyp_608 : l ≠ 0 := by omega
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by rcases artin_galois_exists_lem_838 with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc prodDef_106 n d k ≤ (k * max n d) ^ k := card_prod_le_lem_14 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_ne_zero_hyp_630 : 2 ≤ y ^ l := hy ▸ combinatorics_graph_le_lem_1430 core_arithmetic_le_lem_1142 core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_1694
  have h_step_hyp_55360 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_ne_zero_hyp_608] at h_ne_zero_hyp_630
    · exact h
  have h_step_hyp_50516 : y ≤ X := (Nat.le_self_pow h_ne_zero_hyp_608 y).trans hP
  have h_diff_on_diff_hyp_36 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_step_hyp_55360 l).trans hP)
  omega

theorem abs_le_lem_1628 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsCoprimeLePred12 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (IsCombinatoricsGraphLePred2 K)).prod ((Set.finite_Iic (IsCombinatoricsGraphLePred2 K)).prod
    ((Set.finite_Iic (IsCombinatoricsGraphLePred2 K)).prod ((Set.finite_Iic (IsCombinatoricsGraphLePred2 K)).prod
      (Set.finite_Iic (IsCombinatoricsGraphLePred2 K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, artin_galois_exists_lem_838⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := combinatorics_graph_le_lem_1514 hK h artin_galois_exists_lem_838
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem computable_eq_lem_924 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => IsCombinatoricsGraphLePred2 (K x) := by
  have deriv_coeff_nat_deg_le_lem_6 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (deriv_coeff_nat_deg_le_lem_6.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact computable_eq_lem_828 hc hg

theorem abs_le_lem_622 (hF : IsCoprimeSeparableNatDegExistsPred8) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsCoprimeLePred12 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (linear_recurrence_prop_lem_18 hF).elim fun _ hK =>
    abs_le_lem_1628 hK

end Corollaries
