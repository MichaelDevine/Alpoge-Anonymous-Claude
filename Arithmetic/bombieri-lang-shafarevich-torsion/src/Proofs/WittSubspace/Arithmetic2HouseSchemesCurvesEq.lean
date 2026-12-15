module
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace WittSubspaceHouseNs
open PlacedTensorLiouville MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem schemes_curves_eq_lem_22 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem sum_le_lem_332 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem abs_sum_ne_zero_lem {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem witt_subspace_eq_zero_lem_174 : house (0 : F) = 0 := by
  unfold house
  simp

theorem matrix_linear_le_lem_796 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem deriv_coeff_nat_deg_le_lem_6 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using matrix_linear_le_lem_796
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (schemes_curves_eq_lem_22 _ _).trans (mul_le_mul_of_nonneg_right ih (sum_le_lem_332 _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem mvpoly_poly_ideal_le_lem (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def mvpolyPolySumDef_58 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def IsSuppLePred2 (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem weighted_homog_prop_lem_30 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (IsSuppLePred2 ι d) (mvpolyPolySumDef_58 θ d l) (Finsupp.single l 1) := by
  unfold mvpolyPolySumDef_58
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (IsSuppLePred2 ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (IsSuppLePred2 ι d) (l, a))
  simpa [IsSuppLePred2] using this

theorem mvpoly_poly_coeff_le_lem_40 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvpolyPolySumDef_58 θ d l) 1 := by
  unfold mvpolyPolySumDef_58
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem coeff_le_of_mvpoly_poly_lem_36 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvpolyPolySumDef_58 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (sum_le_lem_332 _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [mvpoly_poly_ideal_le_lem, map_mul, map_pow, ← mvpoly_poly_ideal_le_lem, ← mvpoly_poly_ideal_le_lem]
      refine (schemes_curves_eq_lem_22 _ _).trans (mul_le_mul ?_ (hP _) (sum_le_lem_332 _) (by positivity))
      refine (deriv_coeff_nat_deg_le_lem_6 _ _).trans ((pow_le_pow_left₀ (sum_le_lem_332 _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, mvpoly_poly_ideal_le_lem, map_zero, witt_subspace_eq_zero_lem_174]
      positivity
  unfold mvpolyPolySumDef_58
  rw [Finset.mul_sum, coeff_sum, mvpoly_poly_ideal_le_lem, map_sum]
  refine (abs_sum_ne_zero_lem _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def mvpolyPolyDef_664 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvpolyPolySumDef_58 θ d l) (monomial m 1)

theorem witt_subspace_eq_lem_3226 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvpolyPolyDef_664 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvpolyPolyDef_664
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem witt_subspace_eq_lem_3360 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvpolyPolyDef_664 θ d (Finsupp.single a b + f) = mvpolyPolySumDef_58 θ d a ^ b * mvpolyPolyDef_664 θ d f := by
  unfold mvpolyPolyDef_664
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def CoreArithmeticNs3170 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (IsSuppLePred2 ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem norm_ne_of_exp_lem (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : CoreArithmeticNs3170 θ d P v e H) (a : ι) (b : ℕ) :
    CoreArithmeticNs3170 θ d (mvpolyPolySumDef_58 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvpolyPolySumDef_58 θ d a ^ (b + 1) * P = (mvpolyPolySumDef_58 θ d a ^ b * P) * mvpolyPolySumDef_58 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (weighted_homog_prop_lem_30 θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (mvpoly_poly_coeff_le_lem_40 θ d a)
      convert this using 1
      omega
    · intro n
      have := coeff_le_of_mvpoly_poly_lem_36 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem witt_subspace_eq_lem_2190 (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    CoreArithmeticNs3170 θ d (mvpolyPolyDef_664 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [witt_subspace_eq_lem_3226]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using matrix_linear_le_lem_796
      · rw [mvpoly_poly_ideal_le_lem, map_zero, witt_subspace_eq_zero_lem_174]
        simp
  | single_add a b f ha hb ih =>
    rw [witt_subspace_eq_lem_3360]
    have := norm_ne_of_exp_lem θ d M hM hM1 _ _ _ _ ih a b
    have sum_eq_lem_1098 : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [sum_eq_lem_1098]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def IsMvpolyPolyTotDegLePred12 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvpolyPolySumDef_58 θ d l) (IsMvpolyPolySuppLePred16 (Δ : 𝓞 F) k P)

theorem witt_subspace_eq_of_mvpoly_poly_lem_98 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    IsMvpolyPolySuppLePred16 Δ (k + 1) P = C Δ * IsMvpolyPolySuppLePred16 Δ k P := by
  unfold IsMvpolyPolySuppLePred16
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem mvpoly_poly_weighted_homog_eq_lem_20 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (IsSuppLePred2 ι d) (mvpolyPolyDef_664 θ d m) m :=
  (witt_subspace_eq_lem_2190 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem coeff_eq_of_mvpoly_poly_lem_220 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (IsMvpolyPolyTotDegLePred12 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (IsSuppLePred2 ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (IsSuppLePred2 ι d) n).sum fun _ t => t) *
      (mvpolyPolyDef_664 θ d (Finsupp.weight (IsSuppLePred2 ι d) n)).coeff n := by
  classical
  have h_abs_hyp_36 : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvpolyPolySumDef_58 θ d l) (monomial m c) = C c * mvpolyPolyDef_664 θ d m := by
    intro m c
    unfold mvpolyPolyDef_664
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold IsMvpolyPolyTotDegLePred12 IsMvpolyPolySuppLePred16
  rw [map_sum, coeff_sum]
  simp_rw [h_abs_hyp_36, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (IsSuppLePred2 ι d) n → (mvpolyPolyDef_664 θ d m).coeff n = 0 := by
    intro m coeff_ne_zero_of_val_lem
    by_contra hc
    exact coeff_ne_zero_of_val_lem (mvpoly_poly_weighted_homog_eq_lem_20 θ d m hc).symm
  by_cases h0 : Finsupp.weight (IsSuppLePred2 ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (IsSuppLePred2 ι d) n)]
    · intro m _ coeff_ne_zero_of_val_lem
      rw [hz m coeff_ne_zero_of_val_lem, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have coeff_ne_zero_of_val_lem : m ≠ Finsupp.weight (IsSuppLePred2 ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m coeff_ne_zero_of_val_lem, mul_zero]

theorem supp_coeff_mem_of_mvpoly_poly_lem_22 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem witt_subspace_le_lem_836 (d k : ℕ) : k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d ≤ cRel d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have schemes_curves_mem_lem_272 : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have h_poly_hyp_102 : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have core_arithmetic_eq_lem_3242 : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_eq_hyp_7690 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_poly_hyp_102)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk core_arithmetic_eq_lem_3242).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have MatrixLinearNs2338 : k * d * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_eq_hyp_7690)
  have MatrixLinearNs224 : primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul schemes_curves_mem_lem_272 h_poly_hyp_102))
  have E : cRel d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cRel
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 MatrixLinearNs2338 MatrixLinearNs224
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem log_coeff_le_of_mvpoly_poly_lem_4 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((IsMvpolyPolyTotDegLePred12 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * artinGaloisDef Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with h_step_hyp_22732
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have h_le_hyp_3986 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have combinatorics_graph_ne_zero_lem_98 : 0 ≤ artinGaloisDef Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (IsMvpolyPolyTotDegLePred12 θ d Δ k P).coeff n = 0
  · rw [hz, mvpoly_poly_ideal_le_lem, map_zero, witt_subspace_eq_zero_lem_174, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * artinGaloisDef Δ := mul_nonneg (Nat.cast_nonneg _) combinatorics_graph_ne_zero_lem_98
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_3986))
    linarith
  set m := Finsupp.weight (IsSuppLePred2 ι d) n with hm
  have hc := coeff_eq_of_mvpoly_poly_lem_220 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have artin_galois_eq_lem_782 : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans IsPolyCoeffNatDegLePred6
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have val_fld_2826 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [mvpoly_poly_ideal_le_lem, map_pow, map_intCast]
    refine (deriv_coeff_nat_deg_le_lem_6 _ _).trans ((pow_le_pow_left₀ (sum_le_lem_332 _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvpolyPolyDef_664 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((witt_subspace_eq_lem_2190 θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ val_fld_2826 artin_galois_eq_lem_782)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvpolyPolyDef_664 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [mvpoly_poly_ideal_le_lem, map_mul, map_mul, ← mvpoly_poly_ideal_le_lem, ← mvpoly_poly_ideal_le_lem, ← mvpoly_poly_ideal_le_lem]
    refine (schemes_curves_eq_lem_22 _ _).trans ?_
    refine mul_le_mul ?_ h3 (sum_le_lem_332 _) (by positivity)
    refine (schemes_curves_eq_lem_22 _ _).trans ?_
    exact mul_le_mul h1 h2 (sum_le_lem_332 _) (by positivity)
  have diff_on_diff_exists_lem_8 : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvpolyPolyDef_664 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) val_fld_2826, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) mvpoly_poly_tot_deg_le_lem_206)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have h_step_hyp_25724 : Real.log A ≤ B := hB m
  have h_step_hyp_4140 : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have h_le_hyp_15032 : Real.log D = artinGaloisDef Δ := rfl
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h_step_hyp_4140 core_arithmetic_exists_lem_758
  rw [h_le_hyp_15032] at diff_on_diff_exists_lem_8
  linarith

end Final

theorem ideal_exists_of_prime_lem : MvpolyPolyLogStruct := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B IsPolyCoeffNatDegLePred6 hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, supp_coeff_mem_of_mvpoly_poly_lem_22] at hn
    have h_eq_hyp_5220 : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := coeff_eq_of_mvpoly_poly_lem_220 θ d Δ k (ρ q.1) n
    change (IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ q.1)).coeff n ≠ 0 at h_eq_hyp_5220
    rw [hc] at h_eq_hyp_5220
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul h_eq_hyp_5220)
    have hS := right_ne_zero_of_mul h_eq_hyp_5220
    have hh := (witt_subspace_eq_lem_2190 θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (IsSuppLePred2 ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (IsPolyCoeffNatDegLePred6 q.1)
  · intro q n
    rw [supp_coeff_mem_of_mvpoly_poly_lem_22]
    refine (hT.prop_fld_682 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := log_coeff_le_of_mvpoly_poly_lem_4 d k θ Δ (ρ q.1) B hB0 (IsPolyCoeffNatDegLePred6 q.1) (hB q.1) n
    have hX := discr_abs_le_lem_20 F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.prop_fld_2086
    have hθ := hT.hθ
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d : ℕ) : ℝ) ≤ (cRel d k : ℝ) := by
      exact_mod_cast witt_subspace_le_lem_836 d k
    push_cast at hN
    have core_arithmetic_le_lem_4728 : (k : ℝ) * artinGaloisDef Δ ≤ k * (primitiveElementConstant d * discrLogAbsDef_16 F) := mul_le_mul_of_nonneg_left hΔ core_arithmetic_exists_lem_758
    have core_arithmetic_le_lem_2850 : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant d * discrLogAbsDef_16 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ core_arithmetic_exists_lem_828) core_arithmetic_exists_lem_758
    have core_arithmetic_le_lem_3670 : (k : ℝ) * d ≤ k * d * discrLogAbsDef_16 F := by nlinarith [mul_nonneg core_arithmetic_exists_lem_758 core_arithmetic_exists_lem_828]
    have core_arithmetic_le_lem_3792 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ discrLogAbsDef_16 F by linarith)
    change Real.log (max 1 (house (((IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant d * discrLogAbsDef_16 F ≤ B + cRel d k * discrLogAbsDef_16 F
    nlinarith
  · intro i
    rw [witt_subspace_eq_of_mvpoly_poly_lem_98 _ _ _ (IsPolyCoeffNatDegLePred6 i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ i)).support, monomial n' (co ((IsMvpolyPolyTotDegLePred12 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, supp_coeff_mem_of_mvpoly_poly_lem_22, eq_intCast, zsmul_eq_mul]
    ring

end WittSubspaceHouseNs

theorem witt_subspace_eq_lem_3478 : MvpolyPolyLogStruct := WittSubspaceHouseNs.ideal_exists_of_prime_lem

end Arithmetic2
