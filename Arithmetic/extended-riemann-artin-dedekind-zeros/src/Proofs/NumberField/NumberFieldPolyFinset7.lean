module
public import Proofs.Measure.MeasureGaloisNumberField141

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace aux_sym_10207.AuxNs214.aux_sym_7961.NumberFieldPolyNs10

variable {L : Type} [Field L] [NumberField L]

def aux_decl_381 (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem aux_le_lem_5620 (x : 𝓞 L) : 0 ≤ aux_decl_381 x := NumberField.house_nonneg _

theorem aux_eq_zero_lem_1396 : aux_decl_381 (0 : 𝓞 L) = 0 := by
  simp [aux_decl_381, NumberField.house]

theorem aux_eq_lem_13874 : aux_decl_381 (1 : 𝓞 L) = 1 := by
  simpa [aux_decl_381] using NumberField.house_pow (0 : L) 0

theorem aux_lem_21163 (x y : 𝓞 L) : aux_decl_381 (x * y) ≤ aux_decl_381 x * aux_decl_381 y := by
  simpa [aux_decl_381] using NumberField.house_mul_le (x : L) (y : L)

theorem aux_le_lem_6366 (x y : 𝓞 L) : aux_decl_381 (x + y) ≤ aux_decl_381 x + aux_decl_381 y := by
  simpa [aux_decl_381] using NumberField.house_add_le (x : L) (y : L)

theorem aux_eq_lem_5465 (x : 𝓞 L) : aux_decl_381 (-x) = aux_decl_381 x := by
  simp [aux_decl_381, NumberField.house]

def aux_decl_33 (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def AuxNs1362 (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * aux_decl_33 P k D m ∧ ∑ m ∈ range (D + 1), aux_decl_381 (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem AuxNs1362.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : AuxNs1362 P k D B G) (hB : B ≤ B') : AuxNs1362 P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem aux_lem_13488 : AuxNs1362 P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [aux_eq_zero_lem_1396]⟩

theorem AuxNs1362.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : AuxNs1362 P k D B₁ G₁) (h₂ : AuxNs1362 P k D B₂ G₂) :
    AuxNs1362 P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), aux_decl_381 (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (aux_decl_381 (q₁ m) + aux_decl_381 (q₂ m)) :=
          sum_le_sum fun m _ => aux_le_lem_6366 _ _
      _ = ∑ m ∈ range (D + 1), aux_decl_381 (q₁ m) + ∑ m ∈ range (D + 1), aux_decl_381 (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem AuxNs1362.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : AuxNs1362 P k D B G) :
    AuxNs1362 P k D (aux_decl_381 c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), aux_decl_381 (c * q m) ≤ ∑ m ∈ range (D + 1), aux_decl_381 c * aux_decl_381 (q m) :=
          sum_le_sum fun m _ => aux_lem_21163 _ _
      _ = aux_decl_381 c * ∑ m ∈ range (D + 1), aux_decl_381 (q m) := (mul_sum _ _ _).symm
      _ ≤ aux_decl_381 c * B := mul_le_mul_of_nonneg_left b (aux_le_lem_5620 c)

theorem aux_lem_738 {m : ℕ} (hm : m ≤ D) : AuxNs1362 P k D 1 (aux_decl_33 P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [aux_eq_lem_13874]
    · intro m' _ hm'
      simp [hm', aux_eq_zero_lem_1396]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem AuxNs1362.aux_sym_39 {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, AuxNs1362 P k D (B i) (G i)) : AuxNs1362 P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (aux_lem_13488 : AuxNs1362 P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem aux_lt_lem_506 {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem sum_mem_lem_7 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    AuxNs1362 P k (D + 1) (aux_decl_381 π₀ * aux_decl_381 a + aux_decl_381 b * (aux_decl_381 π₀ + 1 + ∑ l ∈ range k, aux_decl_381 (lam l)))
      (C π₀ * aux_decl_33 P k D m * (C a * X + C b)) := by
  have e1 : aux_decl_33 P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [aux_decl_33, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * aux_decl_33 P k D m * (C a * X + C b) =
      C (π₀ * a) * aux_decl_33 P k (D + 1) (m + 1) + C b * (C π₀ * aux_decl_33 P k D m) := by
    rw [e1]
    simp only [aux_decl_33, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : AuxNs1362 P k (D + 1) (aux_decl_381 (π₀ * a) * 1) (C (π₀ * a) * aux_decl_33 P k (D + 1) (m + 1)) :=
    (aux_lem_738 (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, aux_decl_381 (lam l) := sum_nonneg fun l _ => aux_le_lem_5620 (lam l)
  have aux_sym_4369 : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * aux_decl_33 P k D m) = C (b * π₀) * aux_decl_33 P k (D + 1) m := by
      simp only [aux_decl_33, aux_sym_4369, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((aux_lem_738 (by omega)).smul (b * π₀))).mono ?_
    have := aux_lem_21163 π₀ a
    have := aux_lem_21163 b π₀
    have := aux_le_lem_5620 b
    have := aux_le_lem_5620 π₀
    nlinarith
  · obtain ⟨aux_sym_10764, aux_sym_8976⟩ := aux_lt_lem_506 (by omega) hj
    have aux_sym_1561 : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at aux_sym_10764
      exact absurd aux_sym_10764.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * aux_decl_33 P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [aux_decl_33, show D + 1 - (m + 1 + l) = D - m - l by omega, aux_sym_8976 l hl', C_neg]
      ring
    have aux_sym_7858 : C π₀ * aux_decl_33 P k D m =
        aux_decl_33 P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * aux_decl_33 P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [aux_decl_33, aux_sym_4369, aux_sym_10764]
      rw [hπ]
      ring
    rw [aux_sym_7858]
    have h2 : AuxNs1362 P k (D + 1) (1 + ∑ l ∈ range k, aux_decl_381 (-lam l) * 1)
        (aux_decl_33 P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * aux_decl_33 P k (D + 1) (m + 1 + l)) :=
      (aux_lem_738 (by omega)).add (AuxNs1362.aux_sym_39 _ fun l hl =>
        (aux_lem_738 (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, aux_eq_lem_5465]
    have := aux_lem_21163 π₀ a
    have := aux_le_lem_5620 b
    have := aux_le_lem_5620 π₀
    nlinarith

theorem AuxNs1362.aux_sym_302 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : AuxNs1362 P k D B G) (a b : 𝓞 L)
    (hK : aux_decl_381 π₀ * aux_decl_381 a + aux_decl_381 b * (aux_decl_381 π₀ + 1 + ∑ l ∈ range k, aux_decl_381 (lam l)) ≤ K) :
    AuxNs1362 P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (aux_le_lem_5620 _) (aux_le_lem_5620 _))
    (mul_nonneg (aux_le_lem_5620 _) (add_nonneg (add_nonneg (aux_le_lem_5620 _) zero_le_one)
      (sum_nonneg fun l _ => aux_le_lem_5620 (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * aux_decl_33 P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (AuxNs1362.aux_sym_39 _ fun m hm =>
    ((sum_mem_lem_7 hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def aux_sym_96 (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  AuxNs1362 P k D B (C π₀ ^ D * F)

theorem aux_lem_21447 (π₀ : 𝓞 L) : aux_sym_96 P k 0 π₀ 1 1 := by
  have := aux_lem_738 (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [aux_sym_96, aux_decl_33] using this

theorem aux_sym_96.aux_lem_7846 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : aux_sym_96 P k D π₀ B F) (a b : 𝓞 L)
    (hK : aux_decl_381 π₀ * aux_decl_381 a + aux_decl_381 b * (aux_decl_381 π₀ + 1 + ∑ l ∈ range k, aux_decl_381 (lam l)) ≤ K) :
    aux_sym_96 P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := AuxNs1362.aux_sym_302 hk hP h a b hK
  unfold aux_sym_96
  convert this using 1
  rw [pow_succ]
  ring

theorem aux_sym_96.aux_lem_23060 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : aux_sym_96 P k D π₀ B F) (a b : 𝓞 L)
    (hK : aux_decl_381 π₀ * aux_decl_381 a + aux_decl_381 b * (aux_decl_381 π₀ + 1 + ∑ l ∈ range k, aux_decl_381 (lam l)) ≤ K) (n : ℕ) :
    aux_sym_96 P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.aux_lem_7846 hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem aux_sym_96.aux_lem_22677 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, aux_decl_381 π₀ * aux_decl_381 (a i) + aux_decl_381 (b i) * (aux_decl_381 π₀ + 1 + ∑ l ∈ range k, aux_decl_381 (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : aux_sym_96 P k D π₀ B F) :
    aux_sym_96 P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).aux_lem_23060 hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have aux_sym_7858 : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, aux_sym_7858]
    exact h'

theorem card_coeff_le_of_finset_lem_4 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, aux_decl_381 (a i) ≤ H) (hb : ∀ i ∈ s, aux_decl_381 (b i) ≤ H) (l : ℕ) :
    aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [aux_eq_lem_13874]
    · simp [coeff_one, aux_eq_zero_lem_1396]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : aux_decl_381 ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, aux_eq_zero_lem_1396]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have aux_sym_6589 := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at aux_sym_6589 ⊢
    calc aux_decl_381 (a i * u + b i * v) ≤ aux_decl_381 (a i * u) + aux_decl_381 (b i * v) := aux_le_lem_6366 _ _
      _ ≤ aux_decl_381 (a i) * aux_decl_381 u + aux_decl_381 (b i) * aux_decl_381 v := add_le_add (aux_lem_21163 _ _) (aux_lem_21163 _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (aux_le_lem_5620 _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) aux_sym_6589 (aux_le_lem_5620 _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem poly_card_le_of_finset_lem_4 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem coeff_sum_eq_of_poly_lem_23 {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def auxDef_1461 (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem aux_lem_13978 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, aux_decl_381 (a i) ≤ H) (hb : ∀ i ∈ s, aux_decl_381 (b i) ≤ H) {a' b' : 𝓞 L} (ha' : aux_decl_381 a' ≤ H)
    (hb' : aux_decl_381 b' ≤ H) :
    aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * aux_decl_381 a' + aux_decl_381 b' *
             (aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      auxDef_1461 H s.card := by
  have hc := card_coeff_le_of_finset_lem_4 s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, aux_decl_381 ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (aux_le_lem_5620 _) zero_le_one) (sum_nonneg fun l _ => aux_le_lem_5620 _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (aux_le_lem_5620 _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = auxDef_1461 H s.card := by unfold auxDef_1461; ring

end aux_sym_10207.AuxNs214.aux_sym_7961.NumberFieldPolyNs10
