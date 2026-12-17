module
public import Proofs.Polynomial.PolyComputable3
public import Proofs.Polynomial.PolyComputableFinset
public import Proofs.Finset.FinsetCardSumEq15
public import Proofs.NumberField.NumberFieldPolyCoeffLe2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

def finsetSumDef_125 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (auxDef_13639 c * ∑ k ∈ Finset.range (auxDef_13639 c), auxDef_12240 k (g k)) ^ auxDef_13639 c +
    auxDef_13639 c + ∑ k ∈ Finset.range (auxDef_13639 c), auxDef_12240 k (g k)

def auxDef_729 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := finsetSumDef_125 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma aux_le_lem_5426 (c : ℕ) : 1 ≤ auxDef_13639 c := by
  unfold auxDef_13639
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem aux_le_lem_4028 {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    finsetSumDef_125 c g ≤ finsetSumDef_125 c' g' := by
  unfold finsetSumDef_125
  have hL : auxDef_13639 c ≤ auxDef_13639 c' := aux_mono_lem_105 hc
  have aux_sym_9303 : 1 ≤ auxDef_13639 c := aux_le_lem_5426 c
  have hS : ∑ k ∈ Finset.range (auxDef_13639 c), auxDef_12240 k (g k) ≤
      ∑ k ∈ Finset.range (auxDef_13639 c'), auxDef_12240 k (g' k) :=
    (Finset.sum_le_sum fun k _ => aux_mono_lem_16 k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := auxDef_13639 c
  set L' := auxDef_13639 c'
  set S := ∑ k ∈ Finset.range L, auxDef_12240 k (g k)
  set S' := ∑ k ∈ Finset.range L', auxDef_12240 k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma finset_sum_lem_6 (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_lem_534 {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => finsetSumDef_125 (c x) (g x) := by
  have aux_sym_1264 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have aux_sym_5406 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => auxDef_13639 (c x) := computable_lem_756.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + auxDef_12240 p.1 (g x p.1) :=
    aux_sym_1264.comp (Computable.snd.comp Computable.snd)
      (computable_lem_654.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (auxDef_13639 (c x)), auxDef_12240 k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [finset_sum_lem_6]
  unfold finsetSumDef_125
  exact aux_sym_1264.comp (aux_sym_1264.comp (aux_sym_5406.comp (hmul.comp hL hS) hL) hL) hS

private lemma aux_le_lem_4579 (n d k : ℕ) : finsetProdDef_22 n d k ≤ (k * max n d) ^ k := by
  unfold finsetProdDef_22
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma aux_le_lem_4944 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ finsetProdDef_22 n d k := by
  have hpos : 0 < finsetProdDef_22 n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ finsetProdDef_22 n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem aux_le_lem_5196 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) {n d k y l : ℕ}
    (h : coprimeDef_18 n d k y l) (aux_sym_8910 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ auxDef_729 K ∧ d ≤ auxDef_729 K ∧ k ≤ auxDef_729 K ∧ y ≤ auxDef_729 K ∧
      l ≤ auxDef_729 K := by
  have hk : k < auxDef_13639 (K 30 (600 ^ 30) 1) := aux_lt_lem_713 hK h
  obtain ⟨hnB, h_step_33835⟩ := aux_le_lem_4000 hK h aux_sym_8910
  unfold auxDef_729 finsetSumDef_125
  set k₀ := auxDef_13639 (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, auxDef_12240 j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : auxDef_12240 k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => auxDef_12240 j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := h_step_33835.trans hBD
  obtain ⟨aux_sym_1930, aux_sym_6653, -, hl, hy⟩ := h
  have h_step_17229 : l ≠ 0 := by omega
  have aux_sym_969 : 2 ≤ k := by rcases aux_sym_8910 with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc finsetProdDef_22 n d k ≤ (k * max n d) ^ k := aux_le_lem_4579 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have h_step_18055 : 2 ≤ y ^ l := hy ▸ aux_le_lem_4944 aux_sym_1930 aux_sym_6653 aux_sym_969
  have h_step_49017 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_step_17229] at h_step_18055
    · exact h
  have h_step_44705 : y ≤ X := (Nat.le_self_pow h_step_17229 y).trans hP
  have h_step_43164 : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_step_49017 l).trans hP)
  omega

theorem aux_le_lem_7234 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | coprimeDef_18 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (auxDef_729 K)).prod ((Set.finite_Iic (auxDef_729 K)).prod
    ((Set.finite_Iic (auxDef_729 K)).prod ((Set.finite_Iic (auxDef_729 K)).prod
      (Set.finite_Iic (auxDef_729 K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, aux_sym_8910⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := aux_le_lem_5196 hK h aux_sym_8910
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem computable_lem_591 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => auxDef_729 (K x) := by
  have aux_sym_5406 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (aux_sym_5406.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact computable_lem_534 hc hg

theorem aux_le_lem_2821 (hF : polyDef_176) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | coprimeDef_18 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (aux_exists_lem_54 hF).elim fun _ hK =>
    aux_le_lem_7234 hK

end AuxNs3019
