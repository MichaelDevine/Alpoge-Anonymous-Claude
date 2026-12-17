module
public import Proofs.WittVector.WittNumberFieldMvpoly4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace NumberFieldMvpolyNs29
open aux_sym_4249 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_237 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem aux_sym_2555 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem aux_decl_294 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem aux_sym_6647 : house (0 : F) = 0 := by
  unfold house
  simp

theorem aux_sym_3753 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem aux_sym_5406 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using aux_sym_3753
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (aux_lem_237 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_sym_2555 _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_269 (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def mvpolySumDef_30 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def aux_sym_7156 (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem finsupp_lem_51 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (aux_sym_7156 ι d) (mvpolySumDef_30 θ d l) (Finsupp.single l 1) := by
  unfold mvpolySumDef_30
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (aux_sym_7156 ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (aux_sym_7156 ι d) (l, a))
  simpa [aux_sym_7156] using this

theorem aux_lem_6427 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvpolySumDef_30 θ d l) 1 := by
  unfold mvpolySumDef_30
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem coeff_le_of_mvpoly_lem_20 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvpolySumDef_30 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (aux_sym_2555 _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [aux_eq_lem_269, map_mul, map_pow, ← aux_eq_lem_269, ← aux_eq_lem_269]
      refine (aux_lem_237 _ _).trans (mul_le_mul ?_ (hP _) (aux_sym_2555 _) (by positivity))
      refine (aux_sym_5406 _ _).trans ((pow_le_pow_left₀ (aux_sym_2555 _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, aux_eq_lem_269, map_zero, aux_sym_6647]
      positivity
  unfold mvpolySumDef_30
  rw [Finset.mul_sum, coeff_sum, aux_eq_lem_269, map_sum]
  refine (aux_decl_294 _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def mvpolyAevalDef_52 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvpolySumDef_30 θ d l) (monomial m 1)

theorem aux_eq_lem_15007 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvpolyAevalDef_52 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvpolyAevalDef_52
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem finsupp_eq_lem_174 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvpolyAevalDef_52 θ d (Finsupp.single a b + f) = mvpolySumDef_30 θ d a ^ b * mvpolyAevalDef_52 θ d f := by
  unfold mvpolyAevalDef_52
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def aux_sym_8606 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (aux_sym_7156 ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem aux_lem_26104 (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : aux_sym_8606 θ d P v e H) (a : ι) (b : ℕ) :
    aux_sym_8606 θ d (mvpolySumDef_30 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvpolySumDef_30 θ d a ^ (b + 1) * P = (mvpolySumDef_30 θ d a ^ b * P) * mvpolySumDef_30 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (finsupp_lem_51 θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (aux_lem_6427 θ d a)
      convert this using 1
      omega
    · intro n
      have := coeff_le_of_mvpoly_lem_20 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem sum_lem_157 (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    aux_sym_8606 θ d (mvpolyAevalDef_52 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [aux_eq_lem_15007]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using aux_sym_3753
      · rw [aux_eq_lem_269, map_zero, aux_sym_6647]
        simp
  | single_add a b f ha hb ih =>
    rw [finsupp_eq_lem_174]
    have := aux_lem_26104 θ d M hM hM1 _ _ _ _ ih a b
    have aux_sym_4847 : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [aux_sym_4847]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def mvpolyAevalDef_31 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvpolySumDef_30 θ d l) (aux_sym_5556 (Δ : 𝓞 F) k P)

theorem eq_of_mvpoly_lem_62 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    aux_sym_5556 Δ (k + 1) P = C Δ * aux_sym_5556 Δ k P := by
  unfold aux_sym_5556
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem aux_lem_27524 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (aux_sym_7156 ι d) (mvpolyAevalDef_52 θ d m) m :=
  (sum_lem_157 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem coeff_finsupp_eq_of_mvpoly_lem_24 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (mvpolyAevalDef_31 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (aux_sym_7156 ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (aux_sym_7156 ι d) n).sum fun _ t => t) *
      (mvpolyAevalDef_52 θ d (Finsupp.weight (aux_sym_7156 ι d) n)).coeff n := by
  classical
  have h_step_12338 : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvpolySumDef_30 θ d l) (monomial m c) = C c * mvpolyAevalDef_52 θ d m := by
    intro m c
    unfold mvpolyAevalDef_52
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold mvpolyAevalDef_31 aux_sym_5556
  rw [map_sum, coeff_sum]
  simp_rw [h_step_12338, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (aux_sym_7156 ι d) n → (mvpolyAevalDef_52 θ d m).coeff n = 0 := by
    intro m aux_sym_8036
    by_contra hc
    exact aux_sym_8036 (aux_lem_27524 θ d m hc).symm
  by_cases h0 : Finsupp.weight (aux_sym_7156 ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (aux_sym_7156 ι d) n)]
    · intro m _ aux_sym_8036
      rw [hz m aux_sym_8036, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have aux_sym_8036 : m ≠ Finsupp.weight (aux_sym_7156 ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m aux_sym_8036, mul_zero]

theorem coeff_sum_eq_of_mvpoly_lem_10 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem aux_le_lem_6537 (d k : ℕ) : k * aux_sym_1105 d + k * d + k * d * aux_sym_1105 d + aux_sym_1105 d ≤ auxDef_4974 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have aux_sym_6640 : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have h_step_56180 : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have aux_sym_1538 : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_44035 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * aux_sym_1105 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold aux_sym_1105
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_step_56180)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk aux_sym_1538).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have aux_sym_8971 : k * d * aux_sym_1105 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold aux_sym_1105
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_step_44035)
  have aux_sym_705 : aux_sym_1105 d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold aux_sym_1105
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul aux_sym_6640 h_step_56180))
  have E : auxDef_4974 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold auxDef_4974
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 aux_sym_8971 aux_sym_705
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem log_coeff_le_of_mvpoly_lem_4 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (aux_sym_8921 : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((mvpolyAevalDef_31 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * aux_sym_17 Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with h_step_20107
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have h_step_14570 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have aux_sym_2101 : 0 ≤ aux_sym_17 Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (mvpolyAevalDef_31 θ d Δ k P).coeff n = 0
  · rw [hz, aux_eq_lem_269, map_zero, aux_sym_6647, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * aux_sym_17 Δ := mul_nonneg (Nat.cast_nonneg _) aux_sym_2101
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h_step_14570))
    linarith
  set m := Finsupp.weight (aux_sym_7156 ι d) n with hm
  have hc := coeff_finsupp_eq_of_mvpoly_lem_24 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have aux_sym_1068 : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans aux_sym_8921
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have aux_sym_4735 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [aux_eq_lem_269, map_pow, map_intCast]
    refine (aux_sym_5406 _ _).trans ((pow_le_pow_left₀ (aux_sym_2555 _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvpolyAevalDef_52 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((sum_lem_157 θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ aux_sym_4735 aux_sym_1068)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have aux_sym_8200 : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvpolyAevalDef_52 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [aux_eq_lem_269, map_mul, map_mul, ← aux_eq_lem_269, ← aux_eq_lem_269, ← aux_eq_lem_269]
    refine (aux_lem_237 _ _).trans ?_
    refine mul_le_mul ?_ h3 (aux_sym_2555 _) (by positivity)
    refine (aux_lem_237 _ _).trans ?_
    exact mul_le_mul h1 h2 (aux_sym_2555 _) (by positivity)
  have aux_sym_5417 : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvpolyAevalDef_52 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) aux_sym_4735, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) aux_sym_8200)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have h_step_22731 : Real.log A ≤ B := hB m
  have h_step_3645 : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have h_step_54600 : Real.log D = aux_sym_17 Δ := rfl
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h_step_3645 aux_sym_6142
  rw [h_step_54600] at aux_sym_5417
  linarith

end Final

theorem aux_decl_21 : numberFieldMvpolyPolyDef := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B aux_sym_8921 hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => mvpolyAevalDef_31 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, coeff_sum_eq_of_mvpoly_lem_10] at hn
    have h_step_30236 : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := coeff_finsupp_eq_of_mvpoly_lem_24 θ d Δ k (ρ q.1) n
    change (mvpolyAevalDef_31 θ d Δ k (ρ q.1)).coeff n ≠ 0 at h_step_30236
    rw [hc] at h_step_30236
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul h_step_30236)
    have hS := right_ne_zero_of_mul h_step_30236
    have hh := (sum_lem_157 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (aux_sym_7156 ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (aux_sym_8921 q.1)
  · intro q n
    rw [coeff_sum_eq_of_mvpoly_lem_10]
    refine (hT.log_fld_19 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := log_coeff_le_of_mvpoly_lem_4 d k θ Δ (ρ q.1) B hB0 (aux_sym_8921 q.1) (hB q.1) n
    have hX := le_of_number_field_lem_57 F
    have hc0 : (0 : ℝ) ≤ aux_sym_1105 d := Nat.cast_nonneg _
    have hΔ := hT.fld_2610
    have hθ := hT.hθ
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * aux_sym_1105 d + k * d + k * d * aux_sym_1105 d + aux_sym_1105 d : ℕ) : ℝ) ≤ (auxDef_4974 d k : ℝ) := by
      exact_mod_cast aux_le_lem_6537 d k
    push_cast at hN
    have aux_sym_7635 : (k : ℝ) * aux_sym_17 Δ ≤ k * (aux_sym_1105 d * numberFieldLogDef_31 F) := mul_le_mul_of_nonneg_left hΔ aux_sym_6142
    have aux_sym_4725 : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (aux_sym_1105 d * numberFieldLogDef_31 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ aux_sym_6653) aux_sym_6142
    have aux_sym_5959 : (k : ℝ) * d ≤ k * d * numberFieldLogDef_31 F := by nlinarith [mul_nonneg aux_sym_6142 aux_sym_6653]
    have aux_sym_6145 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ numberFieldLogDef_31 F by linarith)
    change Real.log (max 1 (house (((mvpolyAevalDef_31 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + aux_sym_1105 d * numberFieldLogDef_31 F ≤ B + auxDef_4974 d k * numberFieldLogDef_31 F
    nlinarith
  · intro i
    rw [eq_of_mvpoly_lem_62 _ _ _ (aux_sym_8921 i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * mvpolyAevalDef_31 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (mvpolyAevalDef_31 θ d Δ k (ρ i)).support, monomial n' (co ((mvpolyAevalDef_31 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, coeff_sum_eq_of_mvpoly_lem_10, eq_intCast, zsmul_eq_mul]
    ring

end NumberFieldMvpolyNs29

theorem aux_lem_32476 : numberFieldMvpolyPolyDef := NumberFieldMvpolyNs29.aux_decl_21

end aux_sym_5167
