module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.CombinatoricsGraphNs1056

variable {L : Type} [Field L] [NumberField L]

def mvpoly_poly_lin_indep_le_lem (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem log_height_le_lem_84 (x : 𝓞 L) : 0 ≤ mvpoly_poly_lin_indep_le_lem x := NumberField.house_nonneg _

theorem combinatorics_graph_eq_zero_lem_400 : mvpoly_poly_lin_indep_le_lem (0 : 𝓞 L) = 0 := by
  simp [mvpoly_poly_lin_indep_le_lem, NumberField.house]

theorem combinatorics_graph_le_lem_2586 : mvpoly_poly_lin_indep_le_lem (1 : 𝓞 L) = 1 := by
  simpa [mvpoly_poly_lin_indep_le_lem] using NumberField.house_pow (0 : L) 0

theorem has_sum_eq_lem_32 (x y : 𝓞 L) : mvpoly_poly_lin_indep_le_lem (x * y) ≤ mvpoly_poly_lin_indep_le_lem x * mvpoly_poly_lin_indep_le_lem y := by
  simpa [mvpoly_poly_lin_indep_le_lem] using NumberField.house_mul_le (x : L) (y : L)

theorem combinatorics_graph_le_lem_1886 (x y : 𝓞 L) : mvpoly_poly_lin_indep_le_lem (x + y) ≤ mvpoly_poly_lin_indep_le_lem x + mvpoly_poly_lin_indep_le_lem y := by
  simpa [mvpoly_poly_lin_indep_le_lem] using NumberField.house_add_le (x : L) (y : L)

theorem combinatorics_graph_eq_lem_1992 (x : 𝓞 L) : mvpoly_poly_lin_indep_le_lem (-x) = mvpoly_poly_lin_indep_le_lem x := by
  simp [mvpoly_poly_lin_indep_le_lem, NumberField.house]

def matrix_linear_eq_of_mvpoly_poly_lem (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def ArtinGaloisNs544 (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * matrix_linear_eq_of_mvpoly_poly_lem P k D m ∧ ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem ArtinGaloisNs544.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : ArtinGaloisNs544 P k D B G) (hB : B ≤ B') : ArtinGaloisNs544 P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem witt_sum_mem_lem : ArtinGaloisNs544 P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [combinatorics_graph_eq_zero_lem_400]⟩

theorem ArtinGaloisNs544.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : ArtinGaloisNs544 P k D B₁ G₁) (h₂ : ArtinGaloisNs544 P k D B₂ G₂) :
    ArtinGaloisNs544 P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (mvpoly_poly_lin_indep_le_lem (q₁ m) + mvpoly_poly_lin_indep_le_lem (q₂ m)) :=
          sum_le_sum fun m _ => combinatorics_graph_le_lem_1886 _ _
      _ = ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (q₁ m) + ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem ArtinGaloisNs544.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : ArtinGaloisNs544 P k D B G) :
    ArtinGaloisNs544 P k D (mvpoly_poly_lin_indep_le_lem c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (c * q m) ≤ ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem c * mvpoly_poly_lin_indep_le_lem (q m) :=
          sum_le_sum fun m _ => has_sum_eq_lem_32 _ _
      _ = mvpoly_poly_lin_indep_le_lem c * ∑ m ∈ range (D + 1), mvpoly_poly_lin_indep_le_lem (q m) := (mul_sum _ _ _).symm
      _ ≤ mvpoly_poly_lin_indep_le_lem c * B := mul_le_mul_of_nonneg_left b (log_height_le_lem_84 c)

theorem combinatorics_graph_eq_lem_74 {m : ℕ} (hm : m ≤ D) : ArtinGaloisNs544 P k D 1 (matrix_linear_eq_of_mvpoly_poly_lem P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [combinatorics_graph_le_lem_2586]
    · intro m' _ hm'
      simp [hm', combinatorics_graph_eq_zero_lem_400]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem ArtinGaloisNs544.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, ArtinGaloisNs544 P k D (B i) (G i)) : ArtinGaloisNs544 P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (witt_sum_mem_lem : ArtinGaloisNs544 P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem combinatorics_graph_lt_lem_294 {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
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

theorem sum_mem_lem_326 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    ArtinGaloisNs544 P k (D + 1) (mvpoly_poly_lin_indep_le_lem π₀ * mvpoly_poly_lin_indep_le_lem a + mvpoly_poly_lin_indep_le_lem b * (mvpoly_poly_lin_indep_le_lem π₀ + 1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l)))
      (C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m * (C a * X + C b)) := by
  have e1 : matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [matrix_linear_eq_of_mvpoly_poly_lem, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m * (C a * X + C b) =
      C (π₀ * a) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1) + C b * (C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m) := by
    rw [e1]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : ArtinGaloisNs544 P k (D + 1) (mvpoly_poly_lin_indep_le_lem (π₀ * a) * 1) (C (π₀ * a) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1)) :=
    (combinatorics_graph_eq_lem_74 (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l) := sum_nonneg fun l _ => log_height_le_lem_84 (lam l)
  have measurableDef_2 : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m) = C (b * π₀) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) m := by
      simp only [matrix_linear_eq_of_mvpoly_poly_lem, measurableDef_2, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((combinatorics_graph_eq_lem_74 (by omega)).smul (b * π₀))).mono ?_
    have := has_sum_eq_lem_32 π₀ a
    have := has_sum_eq_lem_32 b π₀
    have := log_height_le_lem_84 b
    have := log_height_le_lem_84 π₀
    nlinarith
  · obtain ⟨mvpoly_poly_ideal_exists_lem_42, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := combinatorics_graph_lt_lem_294 (by omega) hj
    have IsSumExistsPred28 : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at mvpoly_poly_ideal_exists_lem_42
      exact absurd mvpoly_poly_ideal_exists_lem_42.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [matrix_linear_eq_of_mvpoly_poly_lem, show D + 1 - (m + 1 + l) = D - m - l by omega, polynomial_rings_le_of_mvpoly_poly_lem_152 l hl', C_neg]
      ring
    have matrix_linear_eq_lem_9940 : C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m =
        matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [matrix_linear_eq_of_mvpoly_poly_lem, measurableDef_2, mvpoly_poly_ideal_exists_lem_42]
      rw [hπ]
      ring
    rw [matrix_linear_eq_lem_9940]
    have h2 : ArtinGaloisNs544 P k (D + 1) (1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (-lam l) * 1)
        (matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * matrix_linear_eq_of_mvpoly_poly_lem P k (D + 1) (m + 1 + l)) :=
      (combinatorics_graph_eq_lem_74 (by omega)).add (ArtinGaloisNs544.core_arithmetic_prop_lem_8 _ fun l hl =>
        (combinatorics_graph_eq_lem_74 (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, combinatorics_graph_eq_lem_1992]
    have := has_sum_eq_lem_32 π₀ a
    have := log_height_le_lem_84 b
    have := log_height_le_lem_84 π₀
    nlinarith

theorem ArtinGaloisNs544.matrix_linear_eq_lem_192 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : ArtinGaloisNs544 P k D B G) (a b : 𝓞 L)
    (hK : mvpoly_poly_lin_indep_le_lem π₀ * mvpoly_poly_lin_indep_le_lem a + mvpoly_poly_lin_indep_le_lem b * (mvpoly_poly_lin_indep_le_lem π₀ + 1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l)) ≤ K) :
    ArtinGaloisNs544 P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (log_height_le_lem_84 _) (log_height_le_lem_84 _))
    (mul_nonneg (log_height_le_lem_84 _) (add_nonneg (add_nonneg (log_height_le_lem_84 _) zero_le_one)
      (sum_nonneg fun l _ => log_height_le_lem_84 (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * matrix_linear_eq_of_mvpoly_poly_lem P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (ArtinGaloisNs544.core_arithmetic_prop_lem_8 _ fun m hm =>
    ((sum_mem_lem_326 hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def CoreArithmeticNs42 (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ArtinGaloisNs544 P k D B (C π₀ ^ D * F)

theorem artin_galois_eventually_lem_120 (π₀ : 𝓞 L) : CoreArithmeticNs42 P k 0 π₀ 1 1 := by
  have := combinatorics_graph_eq_lem_74 (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [CoreArithmeticNs42, matrix_linear_eq_of_mvpoly_poly_lem] using this

theorem CoreArithmeticNs42.sum_eq_zero_lem_56 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : CoreArithmeticNs42 P k D π₀ B F) (a b : 𝓞 L)
    (hK : mvpoly_poly_lin_indep_le_lem π₀ * mvpoly_poly_lin_indep_le_lem a + mvpoly_poly_lin_indep_le_lem b * (mvpoly_poly_lin_indep_le_lem π₀ + 1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l)) ≤ K) :
    CoreArithmeticNs42 P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := ArtinGaloisNs544.matrix_linear_eq_lem_192 hk hP h a b hK
  unfold CoreArithmeticNs42
  convert this using 1
  rw [pow_succ]
  ring

theorem CoreArithmeticNs42.combinatorics_graph_prop_lem_1104 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : CoreArithmeticNs42 P k D π₀ B F) (a b : 𝓞 L)
    (hK : mvpoly_poly_lin_indep_le_lem π₀ * mvpoly_poly_lin_indep_le_lem a + mvpoly_poly_lin_indep_le_lem b * (mvpoly_poly_lin_indep_le_lem π₀ + 1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l)) ≤ K) (n : ℕ) :
    CoreArithmeticNs42 P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.sum_eq_zero_lem_56 hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem CoreArithmeticNs42.abelian_heights_eq_lem_2182 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, mvpoly_poly_lin_indep_le_lem π₀ * mvpoly_poly_lin_indep_le_lem (a i) + mvpoly_poly_lin_indep_le_lem (b i) * (mvpoly_poly_lin_indep_le_lem π₀ + 1 + ∑ l ∈ range k, mvpoly_poly_lin_indep_le_lem (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : CoreArithmeticNs42 P k D π₀ B F) :
    CoreArithmeticNs42 P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).combinatorics_graph_prop_lem_1104 hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have matrix_linear_eq_lem_9940 : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, matrix_linear_eq_lem_9940]
    exact h'

theorem card_coeff_prod_le_lem_8 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, mvpoly_poly_lin_indep_le_lem (a i) ≤ H) (hb : ∀ i ∈ s, mvpoly_poly_lin_indep_le_lem (b i) ≤ H) (l : ℕ) :
    mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [combinatorics_graph_le_lem_2586]
    · simp [coeff_one, combinatorics_graph_eq_zero_lem_400]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : mvpoly_poly_lin_indep_le_lem ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, combinatorics_graph_eq_zero_lem_400]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have core_arithmetic_eq_lem_15176 := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at core_arithmetic_eq_lem_15176 ⊢
    calc mvpoly_poly_lin_indep_le_lem (a i * u + b i * v) ≤ mvpoly_poly_lin_indep_le_lem (a i * u) + mvpoly_poly_lin_indep_le_lem (b i * v) := combinatorics_graph_le_lem_1886 _ _
      _ ≤ mvpoly_poly_lin_indep_le_lem (a i) * mvpoly_poly_lin_indep_le_lem u + mvpoly_poly_lin_indep_le_lem (b i) * mvpoly_poly_lin_indep_le_lem v := add_le_add (has_sum_eq_lem_32 _ _) (has_sum_eq_lem_32 _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (log_height_le_lem_84 _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) core_arithmetic_eq_lem_15176 (log_height_le_lem_84 _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem card_nat_deg_prod_le_lem_2 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem coeff_sum_mem_of_nat_deg_lem_12 {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def IsCoreArithmeticLePred36 (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem submodule_le_of_witt_mvpoly_lem {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, mvpoly_poly_lin_indep_le_lem (a i) ≤ H) (hb : ∀ i ∈ s, mvpoly_poly_lin_indep_le_lem (b i) ≤ H) {a' b' : 𝓞 L} (ha' : mvpoly_poly_lin_indep_le_lem a' ≤ H)
    (hb' : mvpoly_poly_lin_indep_le_lem b' ≤ H) :
    mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * mvpoly_poly_lin_indep_le_lem a' + mvpoly_poly_lin_indep_le_lem b' *
             (mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      IsCoreArithmeticLePred36 H s.card := by
  have hc := card_coeff_prod_le_lem_8 s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, mvpoly_poly_lin_indep_le_lem ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (log_height_le_lem_84 _) zero_le_one) (sum_nonneg fun l _ => log_height_le_lem_84 _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (log_height_le_lem_84 _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = IsCoreArithmeticLePred36 H s.card := by unfold IsCoreArithmeticLePred36; ring

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.CombinatoricsGraphNs1056
