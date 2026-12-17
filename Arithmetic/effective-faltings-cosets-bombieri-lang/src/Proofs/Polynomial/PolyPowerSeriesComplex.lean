module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
namespace AuxNs218

open Finset

variable {ι : Type*} [DecidableEq ι]

def finsetSumProdDef_7 (x : ι → ℝ) (S : Finset ι) (N : ℕ) : ℝ :=
  ∑ i ∈ S, x i ^ N / ∏ j ∈ S.erase i, (x i - x j)

theorem eq_of_finset_lem_43 (x : ι → ℝ) (S : Finset ι) (hx : Set.InjOn x S) {a : ι} (ha : a ∈ S) (N : ℕ) :
    finsetSumProdDef_7 x S (N + 1) = x a * finsetSumProdDef_7 x S N + finsetSumProdDef_7 x (S.erase a) N := by
  have key : ∀ i ∈ S.erase a, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) =
      x i ^ N / ∏ j ∈ (S.erase a).erase i, (x i - x j) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have haS : a ∈ S.erase i := Finset.mem_erase.2 ⟨hia.symm, ha⟩
    have aux_sym_8036 : x i - x a ≠ 0 := sub_ne_zero.2 fun h => hia (hx hiS ha h)
    rw [← Finset.mul_prod_erase (S.erase i) (fun j => x i - x j) haS, Finset.erase_right_comm,
      mul_div_mul_left _ _ aux_sym_8036]
  have h1 : finsetSumProdDef_7 x S (N + 1) - x a * finsetSumProdDef_7 x S N =
      ∑ i ∈ S, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) := by
    unfold finsetSumProdDef_7
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Finset.add_sum_erase S _ ha, sub_self, zero_mul, zero_div, zero_add,
    Finset.sum_congr rfl key] at h1
  unfold finsetSumProdDef_7 at h1 ⊢
  linarith

theorem finset_card_eq_zero_lem_3 (x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k + 1 → Set.InjOn x S →
    (∀ N < k, finsetSumProdDef_7 x S N = 0) ∧ finsetSumProdDef_7 x S k = 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    refine ⟨fun N hN => absurd hN (Nat.not_lt_zero N), ?_⟩
    simp [finsetSumProdDef_7]
  | succ k ih =>
    intro S hS hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    have hca : (S.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    have hcb : (S.erase b).card = k + 1 := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨ha0, aux_sym_4153⟩ := ih (S.erase a) hca (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    obtain ⟨aux_sym_989, hb1⟩ := ih (S.erase b) hcb (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    have aux_sym_8036 : x a - x b ≠ 0 := sub_ne_zero.2 fun h => hab (hx ha hb h)
    have low : ∀ N < k + 1, finsetSumProdDef_7 x S N = 0 := by
      intro N hN
      have e1 := eq_of_finset_lem_43 x S hx ha N
      have e2 := eq_of_finset_lem_43 x S hx hb N
      have h_step_44515 : finsetSumProdDef_7 x (S.erase a) N = finsetSumProdDef_7 x (S.erase b) N := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | h
        · rw [ha0 N h, aux_sym_989 N h]
        · rw [h, aux_sym_4153, hb1]
      have : (x a - x b) * finsetSumProdDef_7 x S N = 0 := by rw [sub_mul]; linarith
      exact (mul_eq_zero.1 this).resolve_left aux_sym_8036
    refine ⟨low, ?_⟩
    rw [eq_of_finset_lem_43 x S hx ha k, low k (Nat.lt_succ_self k), aux_sym_4153, mul_zero, zero_add]

theorem finset_card_le_lem_84 (x : ι → ℝ) {a b : ℝ} (ha : 0 < a) : ∀ (k d : ℕ) (S : Finset ι),
    S.card = k + 1 →
    Set.InjOn x S → (∀ i ∈ S, a ≤ x i ∧ x i ≤ b) →
      a ^ d ≤ finsetSumProdDef_7 x S (k + d) ∧ finsetSumProdDef_7 x S (k + d) ≤ ((k : ℝ) + 1) ^ d * b ^ d := by
  intro k
  induction k with
  | zero =>
    intro d S hS _ hab
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    have hi := hab i (Finset.mem_singleton_self i)
    simp only [finsetSumProdDef_7, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, div_one,
        zero_add,
      Nat.cast_zero, one_pow, one_mul]
    exact ⟨pow_le_pow_left₀ ha.le hi.1 d, pow_le_pow_left₀ (ha.le.trans hi.1) hi.2 d⟩
  | succ k ih =>
    intro d
    induction d with
    | zero =>
      intro S hS hx _
      simp [(finset_card_eq_zero_lem_3 x (k + 1) S hS hx).2]
    | succ d h_step_5647 =>
      intro S hS hx hab
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hci : (S.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi]; omega
      have e1 := eq_of_finset_lem_43 x S hx hi (k + 1 + d)
      rw [show k + 1 + (d + 1) = k + 1 + d + 1 by omega, e1]
      obtain ⟨l1, u1⟩ := h_step_5647 S hS hx hab
      obtain ⟨aux_sym_1247, aux_sym_8753⟩ := ih (d + 1) (S.erase i) hci
        (hx.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
        (fun j hj => hab j (Finset.mem_of_mem_erase hj))
      rw [show k + (d + 1) = k + 1 + d by omega] at aux_sym_1247 aux_sym_8753
      have hxi := hab i hi
      have hb : 0 ≤ b := ha.le.trans (hxi.1.trans hxi.2)
      have aux_sym_5150 : 0 ≤ a ^ d := pow_nonneg ha.le d
      have aux_sym_7917 : 0 ≤ b ^ d := pow_nonneg hb d
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 ≤ finsetSumProdDef_7 x S (k + 1 + d) := aux_sym_5150.trans l1
      constructor
      · have : a * a ^ d ≤ x i * finsetSumProdDef_7 x S (k + 1 + d) :=
          mul_le_mul hxi.1 l1 aux_sym_5150 (ha.le.trans hxi.1)
        have : 0 ≤ a * a ^ d := mul_nonneg ha.le aux_sym_5150
        have : 0 ≤ a ^ (d + 1) := pow_nonneg ha.le _
        rw [pow_succ']
        nlinarith
      · have h3 : x i * finsetSumProdDef_7 x S (k + 1 + d) ≤ b * (((k + 1 : ℕ) : ℝ) + 1) ^ d * b ^ d := by
          rw [mul_assoc]; exact mul_le_mul hxi.2 u1 hpos hb
        have h4 : ((k : ℝ) + 1) ^ (d + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
              (by linarith)
        push_cast at h3 ⊢
        have h5 : ((k : ℝ) + 1) ^ (d + 1) * b ^ (d + 1) ≤ ((k : ℝ) + 1) *
            ((k : ℝ) + 2) ^ d * b ^ (d + 1) :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hb _)
        have aux_sym_10106 : ((k : ℝ) + 1 + 1) ^ (d + 1) * b ^ (d + 1) =
            b * ((k : ℝ) + 1 + 1) ^ d * b ^ d + ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d * b ^
                (d + 1) := by
          ring
        rw [aux_sym_10106]
        linarith

def aux_sym_118 (l : ℕ) : ℝ := 1 / (l : ℝ)

theorem aux_injective_lem_112 : Function.Injective aux_sym_118 := by
  intro l l' h
  simpa [aux_sym_118] using h

theorem le_of_finset_lem_27 {n W l l' : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hl : l ∈ Finset.Icc n (n + W))
    (hl' : l' ∈ Finset.Icc n (n + W)) (aux_sym_8036 : l ≠ l') :
    1 / (4 * (n : ℝ) ^ 2) ≤ |aux_sym_118 l - aux_sym_118 l'| := by
  rw [Finset.mem_Icc] at hl hl'
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h_step_51346 : (0 : ℝ) < l' := by exact_mod_cast (show 0 < l' by omega)
  have h1 : aux_sym_118 l - aux_sym_118 l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    unfold aux_sym_118; field_simp
  have h2 : (1 : ℝ) ≤ |(l' : ℝ) - l| := by
    have h := Int.one_le_abs (sub_ne_zero.2 (show (l' : ℤ) ≠ l by exact_mod_cast Ne.symm aux_sym_8036))
    exact_mod_cast h
  have h3 : (l : ℝ) * l' ≤ 4 * (n : ℝ) ^ 2 := by
    have a1 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    have a2 : (l' : ℝ) ≤ 2 * n := by exact_mod_cast (show l' ≤ 2 * n by omega)
    nlinarith
  rw [h1, abs_div, abs_of_pos (mul_pos h_step_17229 h_step_51346)]
  exact div_le_div₀ (abs_nonneg _) h2 (mul_pos h_step_17229 h_step_51346) h3

theorem aux_lem_17448 {T : Finset ℕ} {e D l : ℕ} (hT : T.card = e + 2) (h0 : ∀ l ∈ T, l ≠ 0) (hl : l ∈ T)
    (hD : 0 < D) (m : ℝ) :
    m / (D * (l : ℝ) ^ e) / ∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') =
      (∏ l' ∈ T, (l' : ℝ)) / D * (m / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)) := by
  have h_step_17229 : (l : ℝ) ≠ 0 := by exact_mod_cast h0 l hl
  have h_step_12338 : ∀ l' ∈ T.erase l, aux_sym_118 l - aux_sym_118 l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    intro l' hl'
    have : (l' : ℝ) ≠ 0 := by exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
    unfold aux_sym_118; field_simp
  have hP : ∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') =
      (∏ l' ∈ T.erase l, ((l' : ℝ) - l)) / ((l : ℝ) ^ (e + 1) * ∏ l' ∈ T.erase l, (l' : ℝ)) := by
    rw [Finset.prod_congr rfl h_step_12338, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const,
      Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega]
  have hπ : ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hQ : ∏ l' ∈ T.erase l, (l' : ℝ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hP, ← Finset.mul_prod_erase T (fun l' => (l' : ℝ)) hl]
  field_simp
  ring

theorem sum_prod_le_of_finset_lem_8 {T : Finset ℕ} {n W e : ℕ} (hT : T.card = e + 2) (h_step_33947 : T ⊆ Finset.Icc n
    (n + W))
    (m : ℕ → ℤ) (hs : ∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0) :
    1 ≤ |∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)| * ((W : ℝ) + 1) ^ ((e + 1) *
        (e + 2)) := by
  set q : ℕ → ℝ := fun l => ∏ l' ∈ T.erase l, ((l' : ℝ) - l) with hq
  have aux_sym_2439 : ∀ l ∈ T, q l ≠ 0 := by
    intro l _
    rw [hq, Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hint : (∑ l ∈ T, (m l : ℝ) / q l) * ∏ l ∈ T, q l =
      ((∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'') : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_prod_erase T q hl]
    field_simp [aux_sym_2439 l hl]
    rfl
  have aux_sym_3898 : ∀ l ∈ T, ∀ l' ∈ T, |(l' : ℝ) - l| ≤ (W : ℝ) + 1 := by
    intro l hl l' hl'
    have a := Finset.mem_Icc.1 (h_step_33947 hl)
    have b := Finset.mem_Icc.1 (h_step_33947 hl')
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast a.1
    have a2 : (l : ℝ) ≤ n + W := by exact_mod_cast a.2
    have aux_sym_8407 : (n : ℝ) ≤ l' := by exact_mod_cast b.1
    have aux_sym_6691 : (l' : ℝ) ≤ n + W := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith
  have aux_sym_8200 : |∏ l ∈ T, q l| ≤ ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ T, |q l| ≤ ∏ _l ∈ T, ((W : ℝ) + 1) ^ (e + 1) := by
          refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
          rw [hq, Finset.abs_prod]
          calc ∏ l' ∈ T.erase l, |(l' : ℝ) - l| ≤ ∏ _l' ∈ T.erase l, ((W : ℝ) + 1) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                  fun l' hl' => aux_sym_3898 l hl l' (Finset.mem_of_mem_erase hl')
            _ = ((W : ℝ) + 1) ^ (e + 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hl, hT,
                    show e + 2 - 1 = e + 1 by omega]
      _ = ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by rw [Finset.prod_const, hT, ← pow_mul]
  have h_step_1915 : ∏ l ∈ T, q l ≠ 0 := Finset.prod_ne_zero_iff.2 aux_sym_2439
  set z : ℤ := ∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'')
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hint
    exact mul_ne_zero hs h_step_1915 hint
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← hint, abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left aux_sym_8200 (abs_nonneg _))

theorem aux_le_lem_4353 {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_step_33947 : T ⊆ Finset.Icc n (n + W)) (f : ℕ → ℂ) {E : ℝ} (hf : ∀ l ∈ T, ‖f l‖ ≤ E) :
    ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') : ℝ) : ℂ)‖ ≤
      ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ l ∈ T, ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ ≤ |∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l')| := by
    intro l hl
    have h : ∏ _l' ∈ T.erase l, (1 / (4 * (n : ℝ) ^ 2)) ≤ ∏ l' ∈ T.erase l, |aux_sym_118 l - aux_sym_118 l'| :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l' hl' =>
        le_of_finset_lem_27 hn hW (h_step_33947 hl) (h_step_33947 (Finset.mem_of_mem_erase hl'))
            (Finset.ne_of_mem_erase hl').symm
    rwa [Finset.prod_const, Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega,
        one_div,
      inv_pow, ← Finset.abs_prod] at h
  have hpos : 0 < ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ := by positivity
  calc ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') : ℝ) : ℂ)‖
      ≤ ∑ l ∈ T, ‖f l / ((∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ T, E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← div_inv_eq_mul]
      exact div_le_div₀ ((norm_nonneg _).trans (hf l hl)) (hf l hl) hpos (hP l hl)
    _ = ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      rw [Finset.sum_const, hT, nsmul_eq_mul]
      push_cast
      ring

theorem aux_lem_9633 (η : PowerSeries ℂ) {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    ∑ l ∈ T, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) /
        ((∏ l' ∈ T.erase l, (aux_sym_118 l - aux_sym_118 l') : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (finsetSumProdDef_7 aux_sym_118 T j : ℂ) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have aux_sym_398 : ∀ z : ℂ, (PowerSeries.trunc (M + 1) η).eval z =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j η * z ^ j := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt η M)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [PowerSeries.coeff_trunc, Finset.mem_range.1 hj]
  simp only [aux_sym_398, finsetSumProdDef_7, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [aux_sym_118]
  push_cast
  ring

theorem le_of_finset_card_lem_6 {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_step_33947 : T ⊆ Finset.Icc n (n + W)) (j : ℕ) :
    |finsetSumProdDef_7 aux_sym_118 T j| ≤ ((e : ℝ) + 2) ^ j * (1 / (n : ℝ)) ^ (j - (e + 1)) ∧
      (e + 1 ≤ j → (1 / (2 * (n : ℝ))) ^ (j - (e + 1)) ≤ finsetSumProdDef_7 aux_sym_118 T j) := by
  have hinj : Set.InjOn aux_sym_118 T := aux_injective_lem_112.injOn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) < n := by linarith
  have hab : ∀ l ∈ T, 1 / (2 * (n : ℝ)) ≤ aux_sym_118 l ∧ aux_sym_118 l ≤ 1 / n := by
    intro l hl
    have h := Finset.mem_Icc.1 (h_step_33947 hl)
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast h.1
    have a2 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    unfold aux_sym_118
    exact ⟨one_div_le_one_div_of_le (by linarith) a2, one_div_le_one_div_of_le aux_sym_1930 a1⟩
  rcases lt_or_ge j (e + 1) with hj | hj
  · rw [(finset_card_eq_zero_lem_3 aux_sym_118 (e + 1) T (by omega) hinj).1 j hj, abs_zero]
    exact ⟨by positivity, fun h => absurd h (not_le.2 hj)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨lo, up⟩ := finset_card_le_lem_84 aux_sym_118 (a := 1 / (2 * (n : ℝ))) (b := 1 / n) (by positivity)
        (e + 1) d T
      (by omega) hinj hab
    rw [show e + 1 + d - (e + 1) = d by omega]
    have h0 : 0 ≤ finsetSumProdDef_7 aux_sym_118 T (e + 1 + d) := (pow_nonneg (by positivity) d).trans lo
    refine ⟨?_, fun _ => lo⟩
    rw [abs_of_nonneg h0]
    refine up.trans ?_
    have h2 : (((e + 1 : ℕ) : ℝ) + 1) ^ d ≤ ((e : ℝ) + 2) ^ (e + 1 + d) := by
      push_cast
      rw [show (e : ℝ) + 1 + 1 = e + 2 by ring]
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) (by omega)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end AuxNs218

open AuxNs218 in
theorem aux_sym_6851 : AuxNs218 := by
  classical
  intro η e D W hD hj
  obtain ⟨h_step_23820, hc0⟩ := Nat.find_spec hj
  set aux_sym_3336 := Nat.find hj with hj0
  refine ⟨e + aux_sym_3336 + 2, fun M hM B => ?_⟩
  set d0 := aux_sym_3336 - (e + 1) with aux_sym_6653
  set aux_sym_4629 := ‖PowerSeries.coeff aux_sym_3336 η‖ with hcj
  have h_step_55993 : 0 < aux_sym_4629 := norm_pos_iff.2 hc0
  set C1 : ℝ := ∑ j ∈ Finset.range M, ‖PowerSeries.coeff j η‖ * ((e : ℝ) + 2) ^ j with aux_sym_9197
  set aux_sym_6164 : ℝ := ((e : ℝ) + 2) * |B| * 4 ^ (e + 1) with aux_sym_2909
  have h_step_18134 : 0 ≤ C1 := Finset.sum_nonneg fun j _ => by positivity
  have h_step_907 : 0 ≤ aux_sym_6164 := by positivity
  set K := (e + 1) * (e + 2) with hK
  obtain ⟨N, hN⟩ := exists_nat_gt ((C1 + aux_sym_6164) * 2 ^ d0 / aux_sym_4629 + (C1 + aux_sym_6164) * D * ((W : ℝ) + 1) ^ K)
  refine ⟨max N (max W 1), fun n hn T h_step_33947 hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have h_step_48380 : W ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  by_contra hcard
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (show e + 2 ≤ T.card by omega)
  have h_step_12641 : S ⊆ Finset.Icc n (n + W) := hST.trans h_step_33947
  have hS0 : ∀ l ∈ S, l ≠ 0 := fun l hl => by have := (Finset.mem_Icc.1 (h_step_12641 hl)).1; omega
  choose! m hm using hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have aux_sym_1930 : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / (n : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one aux_sym_1930]; exact hnR
  have h_step_51652 : u * n = 1 := by rw [hu]; field_simp
  set P : ℕ → ℝ := fun l => ∏ l' ∈ S.erase l, (aux_sym_118 l - aux_sym_118 l') with hP
  set aux_sym_6662 : ℝ := ∑ l ∈ S, (m l : ℝ) / (D * (l : ℝ) ^ e) / P l with h_step_3064
  set aux_sym_3815 : ℂ := ∑ l ∈ S, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) / (P l : ℂ) with h_step_42762
  set err : ℕ → ℂ := fun l =>
    (m l : ℂ) / (D * (l : ℂ) ^ e) - (PowerSeries.trunc M η).eval (1 / (l : ℂ)) with h_step_1806
  set h_step_52887 : ℂ := ∑ l ∈ S, err l / (P l : ℂ) with hDE
  set S0 : ℝ := ∑ l ∈ S, (m l : ℝ) / ∏ l' ∈ S.erase l, ((l' : ℝ) - l) with h_step_12135
  have hsplit : (aux_sym_6662 : ℂ) = aux_sym_3815 + h_step_52887 := by
    rw [h_step_3064, h_step_42762, hDE, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_div]
    simp only [h_step_1806]
    ring
  have h_step_33739 : aux_sym_6662 = (∏ l ∈ S, (l : ℝ)) / D * S0 := by
    rw [h_step_3064, h_step_12135, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => aux_lem_17448 hS hS0 hl hD (m l)
  have h_step_36394 : ‖h_step_52887‖ ≤ aux_sym_6164 * u ^ (d0 + 1) := by
    have hE : ∀ l ∈ S, ‖err l‖ ≤ |B| * u ^ M := by
      intro l hl
      have h1 := hm l (hST hl)
      have aux_sym_2961 : (n : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 (h_step_12641 hl)).1
      have h2 : (1 / (l : ℝ)) ^ M ≤ u ^ M :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le aux_sym_1930 aux_sym_2961) M
      calc ‖err l‖ ≤ B * (1 / (l : ℝ)) ^ M := h1
        _ ≤ |B| * (1 / (l : ℝ)) ^ M := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
        _ ≤ |B| * u ^ M := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    have h3 := aux_le_lem_4353 hn1 h_step_48380 hS h_step_12641 err hE
    have h4 : u ^ M * (n : ℝ) ^ (2 * (e + 1)) ≤ u ^ (d0 + 1) := by
      obtain ⟨R, hR⟩ : ∃ R, M = R + 2 * (e + 1) := ⟨M - 2 * (e + 1), by omega⟩
      rw [hR, pow_add, mul_assoc, ← mul_pow, h_step_51652, one_pow, mul_one]
      exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    calc ‖h_step_52887‖ ≤ ((e : ℝ) + 2) * (|B| * u ^ M) * (4 * (n : ℝ) ^ 2) ^ (e + 1) := h3
      _ = aux_sym_6164 * (u ^ M * (n : ℝ) ^ (2 * (e + 1))) := by rw [aux_sym_2909]; ring
      _ ≤ aux_sym_6164 * u ^ (d0 + 1) := mul_le_mul_of_nonneg_left h4 h_step_907
  have aux_sym_8159 : aux_sym_3815 = ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (finsetSumProdDef_7 aux_sym_118 S j : ℂ) :=
    aux_lem_9633 η (by omega) S
  have h_step_53194 : ‖aux_sym_3815‖ ≤ C1 := by
    rw [aux_sym_8159, aux_sym_9197]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (le_of_finset_card_lem_6 hn1 h_step_48380 hS h_step_12641 j).1.trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0.le hu1)
  have h_step_20897 : aux_sym_4629 * (u ^ d0 * (1 / 2) ^ d0) - C1 * u ^ (d0 + 1) ≤ ‖aux_sym_3815‖ := by
    have h_step_26949 : aux_sym_3336 ∈ Finset.range M := Finset.mem_range.2 (by omega)
    rw [aux_sym_8159, ← Finset.add_sum_erase _ _ h_step_26949]
    set a : ℂ := PowerSeries.coeff aux_sym_3336 η * (finsetSumProdDef_7 aux_sym_118 S aux_sym_3336 : ℂ) with h_step_6211
    set b : ℂ := ∑ j ∈ (Finset.range M).erase aux_sym_3336, PowerSeries.coeff j η *
        (finsetSumProdDef_7 aux_sym_118 S j : ℂ) with h_step_42297
    have ha : aux_sym_4629 * (u ^ d0 * (1 / 2) ^ d0) ≤ ‖a‖ := by
      have h := (le_of_finset_card_lem_6 hn1 h_step_48380 hS h_step_12641 aux_sym_3336).2 (by omega)
      have hpos : 0 ≤ finsetSumProdDef_7 aux_sym_118 S aux_sym_3336 := (pow_nonneg (by positivity) _).trans h
      rw [h_step_6211, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (norm_nonneg _)
      rw [hu, aux_sym_6653]
      ring
    have hb : ‖b‖ ≤ C1 * u ^ (d0 + 1) := by
      rw [h_step_42297]
      refine (norm_sum_le _ _).trans ?_
      rw [aux_sym_9197, Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hjm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hjm) with hlt | hgt
      · rcases lt_or_ge j (e + 1) with h_step_48618 | h_step_48618
        · rw [(finset_card_eq_zero_lem_3 aux_sym_118 (e + 1) S (by omega) aux_injective_lem_112.injOn).1 j h_step_48618, abs_zero,
            mul_zero]
          positivity
        · have hc : PowerSeries.coeff j η = 0 := by
            have aux_sym_2099 := Nat.find_min hj hlt
            by_contra aux_sym_8036
            exact aux_sym_2099 ⟨by omega, aux_sym_8036⟩
          rw [hc, norm_zero, zero_mul]
          positivity
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (le_of_finset_card_lem_6 hn1 h_step_48380 hS h_step_12641 j).1.trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))
        exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    have hab := norm_add_le (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at hab
    linarith
  have h_step_42370 : (C1 + aux_sym_6164) * 2 ^ d0 / aux_sym_4629 + (C1 + aux_sym_6164) * D * ((W : ℝ) + 1) ^ K < n :=
    hN.trans_le (by exact_mod_cast hnN)
  have hX1 : 0 ≤ (C1 + aux_sym_6164) * 2 ^ d0 / aux_sym_4629 := by positivity
  have hX2 : 0 ≤ (C1 + aux_sym_6164) * D * ((W : ℝ) + 1) ^ K := by positivity
  by_cases hz : S0 = 0
  · have h_step_42808 : aux_sym_6662 = 0 := by rw [h_step_33739, hz, mul_zero]
    rw [h_step_42808, Complex.ofReal_zero] at hsplit
    have heq : ‖aux_sym_3815‖ = ‖h_step_52887‖ := by rw [eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
    have key : aux_sym_4629 * (u ^ d0 *    (1 / 2) ^ d0) ≤ (C1 + aux_sym_6164) * (u ^ d0 * u) := by
      have h := h_step_20897.trans (heq.le.trans h_step_36394)
      rw [pow_succ] at h
      linarith
    have hw : 0 < u ^ d0 := pow_pos   hu0 _
    have aux_sym_5555 : aux_sym_4629 * (1 / 2) ^ d0 ≤ (C1 + aux_sym_6164) * u := by
      have h : u ^ d0 * (aux_sym_4629 *    (1 / 2) ^ d0) ≤ u ^ d0 * ((C1 + aux_sym_6164) * u) := by linarith
      exact le_of_mul_le_mul_left     h hw
    have aux_sym_3657 : aux_sym_4629 * (1 / 2) ^ d0 * n ≤ C1 + aux_sym_6164 := by
      have h := mul_le_mul_of_nonneg_right aux_sym_5555 aux_sym_1930.le
      rw [mul_assoc (C1 + aux_sym_6164),   h_step_51652, mul_one] at h
      exact h
    have aux_sym_9236 : aux_sym_4629 * n ≤ (C1 + aux_sym_6164) * 2 ^ d0 := by
      have h := mul_le_mul_of_nonneg_right aux_sym_3657 (by positivity : (0 : ℝ) ≤ 2 ^ d0)
      have h2 : ((1 : ℝ) / 2)         ^ d0 * 2 ^ d0 = 1 := by rw [← mul_pow]; norm_num
      calc aux_sym_4629 * n = aux_sym_4629 * ((1 / 2) ^ d0 * 2 ^ d0) * n := by rw [h2, mul_one]
        _ = aux_sym_4629 * (1 / 2) ^ d0    * n * 2 ^ d0 := by ring
        _ ≤ _ := h
    have aux_sym_4183 : (n : ℝ) ≤ (C1 +    aux_sym_6164) * 2 ^ d0 / aux_sym_4629 := by
      rw [le_div_iff₀ h_step_55993]
      linarith
    linarith
  · have h1 := sum_prod_le_of_finset_lem_8 hS h_step_12641 m hz
    have hL : (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) := by
      have h : ∏ _l ∈ S, (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => aux_sym_1930.le) fun l hl => by exact_mod_cast (Finset.mem_Icc.1
            (h_step_12641 hl)).1
      rw [Finset.prod_const, hS] at h
      exact (le_self_pow₀ hnR (by omega)).trans h
    have h_step_12940 : |aux_sym_6662| ≤ C1 + aux_sym_6164 := by
      have h : ‖(aux_sym_6662 : ℂ)‖ ≤ ‖aux_sym_3815‖ + ‖h_step_52887‖ := by rw [hsplit]; exact norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1 : u ^ (d0 + 1) ≤ 1) h_step_907
      linarith
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (n : ℝ) * |S0| ≤ D * |aux_sym_6662| := by
      have h_step_14704 : (0 : ℝ) < ∏ l ∈ S, (l : ℝ) := aux_sym_1930.trans_le hL
      have h : (D : ℝ) * ((∏ l ∈ S, (l : ℝ)) / D * |S0|) = (∏ l ∈ S, (l : ℝ)) * |S0| := by
        field_simp
      rw [h_step_33739, abs_mul, abs_div, abs_of_pos h_step_14704, abs_of_pos hD0, h]
      exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    have h3 : (n : ℝ) ≤ (C1 + aux_sym_6164) * D * ((W : ℝ) + 1) ^ K := by
      have h_step_49586 : 0 ≤ ((W : ℝ) + 1) ^ K := by positivity
      calc (n : ℝ) ≤ n * (|S0| * ((W : ℝ) + 1) ^ K) := le_mul_of_one_le_right aux_sym_1930.le h1
        _ = n * |S0| * ((W : ℝ) + 1) ^ K := by ring
        _ ≤ D * |aux_sym_6662| * ((W : ℝ) + 1) ^ K := mul_le_mul_of_nonneg_right h2 h_step_49586
        _ ≤ D * (C1 + aux_sym_6164) * ((W : ℝ) + 1) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_12940 hD0.le) h_step_49586
        _ = (C1 + aux_sym_6164) * D * ((W : ℝ) + 1) ^ K := by ring
    linarith

end aux_sym_5167.AuxNs288.AuxNs2543
