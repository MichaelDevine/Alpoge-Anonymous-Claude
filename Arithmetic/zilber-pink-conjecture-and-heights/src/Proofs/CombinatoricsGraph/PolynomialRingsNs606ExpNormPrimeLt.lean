import Mathlib
import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466
import Proofs.MatrixLinear.MatrixLinearNs1720ConvexMeasure642
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Filter Topology IsUltrametricDist
open PureShimura.E (ArtinGaloisNs2082)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.MatrixLinearNs1720

abbrev IsNormPrimeLtPred (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem combinatorics_graph_lt_lem_732 : 0 < IsNormPrimeLtPred l := abelianHeightsDef_526
theorem norm_le_lem_104 : IsNormPrimeLtPred l < 1 := matrixDef_4

theorem norm_le_lem_108 (k : ℕ) : IsNormPrimeLtPred l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : IsNormPrimeLtPred l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : IsNormPrimeLtPred l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have core_arithmetic_eq_lem_23628 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at core_arithmetic_eq_lem_23628
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def combinatoricsGraphDef_100 (A : CoreArithmeticNs1920 n ℚ_[l]) (k : ℕ) : CoreArithmeticNs1920 n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def IsNormSumLePred8 (A : CoreArithmeticNs1920 n ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l] := ∑' k, combinatoricsGraphDef_100 A k

theorem matrix_norm_le_lem_14 : ‖(1 : CoreArithmeticNs1920 n ℚ_[l])‖ ≤ 1 :=
  (norm_le_lem_1184 zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_abs_le_lem_120 (A : CoreArithmeticNs1920 n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact matrix_norm_le_lem_14
  · exact norm_pow_le' A hk

theorem norm_le_lem_56 (A : CoreArithmeticNs1920 n ℚ_[l]) (k : ℕ) : ‖combinatoricsGraphDef_100 A k‖ ≤ (IsNormPrimeLtPred l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold combinatoricsGraphDef_100
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (norm_abs_le_lem_120 A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos combinatorics_graph_lt_lem_732 k) (norm_le_lem_108 k)

theorem norm_le_lem_1038 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) (k : ℕ) : ‖combinatoricsGraphDef_100 A k‖ ≤ IsNormPrimeLtPred l ^ k := by
  refine (norm_le_lem_56 A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ combinatorics_graph_lt_lem_732, ← sq]
  exact h

theorem norm_le_lem_1152 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) : Summable fun k => ‖combinatoricsGraphDef_100 A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_lem_1038 h) (summable_geometric_of_lt_one combinatorics_graph_lt_lem_732.le norm_le_lem_104)

theorem norm_sum_le_lem_110 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) : Summable (combinatoricsGraphDef_100 A) := (norm_le_lem_1152 h).of_norm

theorem norm_sum_le_lem_94 {f : ℕ → CoreArithmeticNs1920 n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem combinatorics_graph_eq_lem_1426 (A : CoreArithmeticNs1920 n ℚ_[l]) : combinatoricsGraphDef_100 A 0 = 1 := by simp [combinatoricsGraphDef_100]
theorem norm_le_lem_1148 (A : CoreArithmeticNs1920 n ℚ_[l]) : combinatoricsGraphDef_100 A 1 = A := by simp [combinatoricsGraphDef_100]

theorem norm_le_lem_828 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) : ‖IsNormSumLePred8 A‖ ≤ 1 :=
  norm_sum_le_lem_94 (norm_sum_le_lem_110 h) zero_le_one fun k => (norm_le_lem_1038 h k).trans (pow_le_one₀ combinatorics_graph_lt_lem_732.le norm_le_lem_104.le)

theorem norm_le_lem_1070 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) :
    ‖IsNormSumLePred8 A - 1 - A‖ ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := norm_sum_le_lem_110 h
  have e : IsNormSumLePred8 A - 1 - A = ∑' k, combinatoricsGraphDef_100 A (k + 2) := by
    rw [IsNormSumLePred8, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, combinatorics_graph_eq_lem_1426, norm_le_lem_1148]
    abel
  rw [e]
  have h1 : (IsNormPrimeLtPred l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ combinatorics_graph_lt_lem_732, mul_one]
    exact h.trans (pow_le_of_le_one combinatorics_graph_lt_lem_732.le norm_le_lem_104.le two_ne_zero)
  refine norm_sum_le_lem_94 ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (norm_le_lem_56 A (k + 2)).trans ?_
  calc (IsNormPrimeLtPred l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((IsNormPrimeLtPred l)⁻¹ * ‖A‖) ^ k * ((IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem combinatorics_graph_eq_lem_5724 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem sum_mem_lem_1426 {A B : CoreArithmeticNs1920 n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ polynomialRingsDef_1072 ∈ Finset.HasAntidiagonal.antidiagonal k, combinatoricsGraphDef_100 A polynomialRingsDef_1072.1 * combinatoricsGraphDef_100 B polynomialRingsDef_1072.2 = combinatoricsGraphDef_100 (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun polynomialRingsDef_1072 hpq => ?_
  obtain ⟨p, q⟩ := polynomialRingsDef_1072
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [combinatoricsGraphDef_100]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, combinatorics_graph_eq_lem_5724]

theorem combinatorics_graph_eq_of_norm_lem_12 {A B : CoreArithmeticNs1920 n ℚ_[l]} (hA : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) (hB : ‖B‖ ≤ IsNormPrimeLtPred l ^ 2) (c : Commute A B) :
    IsNormSumLePred8 A * IsNormSumLePred8 B = IsNormSumLePred8 (A + B) := by
  show (∑' k, combinatoricsGraphDef_100 A k) * (∑' k, combinatoricsGraphDef_100 B k) = ∑' k, combinatoricsGraphDef_100 (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (norm_le_lem_1152 hA) (norm_le_lem_1152 hB)).trans
    (tsum_congr (sum_mem_lem_1426 c))

theorem norm_le_lem_218 : IsNormSumLePred8 (0 : CoreArithmeticNs1920 n ℚ_[l]) = 1 := by
  rw [IsNormSumLePred8, tsum_eq_single 0 fun k hk => by simp [combinatoricsGraphDef_100, zero_pow hk], combinatorics_graph_eq_lem_1426]

theorem combinatorics_graph_eq_of_norm_lem_2 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) : IsNormSumLePred8 A * IsNormSumLePred8 (-A) = 1 := by
  rw [combinatorics_graph_eq_of_norm_lem_12 h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, norm_le_lem_218]

def combinatoricsGraphDef_116 (L : MatrixMatrixSumStruct n) : IsPolynomialRingsEqPred490 n ℚ_[l] →ₗ[ℚ_[l]] CoreArithmeticNs1920 n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def combinatoricsGraphDef_128 (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : CoreArithmeticNs1920 n ℚ_[l] →ₗ[ℚ_[l]] IsPolynomialRingsEqPred490 n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem matrix_norm_le_lem_26 (M : CoreArithmeticNs1920 n ℚ_[l]) (v : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem norm_le_lem_990 (L : MatrixMatrixSumStruct n) (v : IsPolynomialRingsEqPred490 n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (norm_le_lem_1184 zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem sum_mem_lem_1844 (L : MatrixMatrixSumStruct n) {D : CoreArithmeticNs1920 n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ polynomialRingsDef_1072 ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose polynomialRingsDef_1072.1 • (ad L ℚ_[l] (D ^ polynomialRingsDef_1072.1 *ᵥ x) * D ^ polynomialRingsDef_1072.2) := by
  set MatrixLinearNs2280 := LinearMap.mulLeft ℚ_[l] D
  set CombinatoricsGraphNs470 := LinearMap.mulRight ℚ_[l] D
  set δ := MatrixLinearNs2280 - CombinatoricsGraphNs470
  have hc : Commute δ CombinatoricsGraphNs470 := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl CombinatoricsGraphNs470)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : MatrixLinearNs2280 = δ + CombinatoricsGraphNs470 := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (MatrixLinearNs2280 ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun polynomialRingsDef_1072 _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow polynomialRingsDef_1072.1 polynomialRingsDef_1072.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem combinatorics_graph_eq_of_norm_lem_16 (L : MatrixMatrixSumStruct n) {D : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖D‖ ≤ IsNormPrimeLtPred l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) :
    IsNormSumLePred8 D * ad L ℚ_[l] x = ad L ℚ_[l] (IsNormSumLePred8 D *ᵥ x) * IsNormSumLePred8 D := by
  let ψ : CoreArithmeticNs1920 n ℚ_[l] →ₗ[ℚ_[l]] CoreArithmeticNs1920 n ℚ_[l] := (combinatoricsGraphDef_116 L).comp (combinatoricsGraphDef_128 x)
  let h_step_hyp_31282 := LinearMap.toContinuousLinearMap ψ
  have hs := norm_sum_le_lem_110 h
  have hf : Summable fun p => ‖ψ (combinatoricsGraphDef_100 D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (norm_le_lem_990 L _).trans (matrix_norm_le_lem_26 _ _)) ((norm_le_lem_1152 h).mul_right ‖x‖)
  calc IsNormSumLePred8 D * ad L ℚ_[l] x = ∑' k, combinatoricsGraphDef_100 D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ polynomialRingsDef_1072 ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (combinatoricsGraphDef_100 D polynomialRingsDef_1072.1) * combinatoricsGraphDef_100 D polynomialRingsDef_1072.2 := tsum_congr fun k => by
      rw [combinatoricsGraphDef_100, smul_mul_assoc, sum_mem_lem_1844 L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun polynomialRingsDef_1072 hpq => ?_
      obtain ⟨p, q⟩ := polynomialRingsDef_1072
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [combinatoricsGraphDef_100, combinatoricsGraphDef_100, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, combinatorics_graph_eq_lem_5724]
      rfl
    _ = (∑' p, ψ (combinatoricsGraphDef_100 D p)) * ∑' q, combinatoricsGraphDef_100 D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (norm_le_lem_1152 h)).symm
    _ = ψ (IsNormSumLePred8 D) * IsNormSumLePred8 D := by
      rw [IsNormSumLePred8]
      congr 1
      exact (h_step_hyp_31282.map_tsum hs).symm
    _ = _ := rfl

theorem combinatorics_graph_prop_of_norm_lem_8 (L : MatrixMatrixSumStruct n) {D : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖D‖ ≤ IsNormPrimeLtPred l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : PureShimura.Lie.MatrixLinearNs34 L (IsNormSumLePred8 D) := by
  have h' : ‖-D‖ ≤ IsNormPrimeLtPred l ^ 2 := by rwa [norm_neg]
  have core_arithmetic_le_lem_2850 := combinatorics_graph_eq_of_norm_lem_2 h'
  rw [neg_neg] at core_arithmetic_le_lem_2850
  exact ⟨⟨⟨IsNormSumLePred8 D, IsNormSumLePred8 (-D), combinatorics_graph_eq_of_norm_lem_2 h, core_arithmetic_le_lem_2850⟩, rfl⟩, combinatorics_graph_eq_of_norm_lem_16 L h hD⟩

theorem combinatorics_graph_eq_lem_4688 (L : MatrixMatrixSumStruct n) (c : ℚ_[l]) (y x : IsPolynomialRingsEqPred490 n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, PureShimura.L.matrix_linear_eq_zero_lem_1314, PureShimura.L.matrix_linear_eq_lem_4996]

theorem combinatorics_graph_eq_of_norm_lem_4 (L : MatrixMatrixSumStruct n) {X : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖X‖ ≤ IsNormPrimeLtPred l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    matrixDef_514 L (IsNormSumLePred8 X) ∧ (IsNormSumLePred8 X)⁻¹ = IsNormSumLePred8 (-X) := by
  have h' : ‖-X‖ ≤ IsNormPrimeLtPred l ^ 2 := by rwa [norm_neg]
  have e : (IsNormSumLePred8 X)⁻¹ = IsNormSumLePred8 (-X) := Matrix.inv_eq_right_inv (combinatorics_graph_eq_of_norm_lem_2 h)
  refine ⟨⟨combinatorics_graph_prop_of_norm_lem_8 L h hD, (norm_le_lem_1184 zero_le_one).1 (norm_le_lem_828 h), ?_⟩, e⟩
  rw [e]; exact (norm_le_lem_1184 zero_le_one).1 (norm_le_lem_828 h')

theorem combinatorics_graph_mem_of_submodule_norm_lem {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) (V : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, IsNormSumLePred8 A *ᵥ v ∈ V := by
  intro v core_arithmetic_eq_lem_15176
  have hk : ∀ k, combinatoricsGraphDef_100 A k *ᵥ v ∈ V := fun k => by
    rw [combinatoricsGraphDef_100, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using core_arithmetic_eq_lem_15176
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => combinatoricsGraphDef_100 A k *ᵥ v) (IsNormSumLePred8 A *ᵥ v) :=
    (norm_sum_le_lem_110 h).hasSum.mapL (LinearMap.toContinuousLinearMap (combinatoricsGraphDef_128 v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem combinatorics_graph_eq_of_norm_lem_18 {A T : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) (c : Commute A T) : Commute (IsNormSumLePred8 A) T := by
  have hs := norm_sum_le_lem_110 h
  show IsNormSumLePred8 A * T = T * IsNormSumLePred8 A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show combinatoricsGraphDef_100 A k * T = T * combinatoricsGraphDef_100 A k
    rw [combinatoricsGraphDef_100, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem combinatorics_graph_eq_lem_2690 (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = IsNormPrimeLtPred l ^ m := by
  rw [IsNormPrimeLtPred, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem norm_le_lem_534 (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (m : ℕ) : MatrixLinearNs16 𝔥 m (1 : CoreArithmeticNs1920 n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem combinatorics_graph_eq_of_norm_lem_10 (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) {m : ℕ} {g : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖g - 1‖ ≤ IsNormPrimeLtPred l ^ m) : MatrixLinearNs16 𝔥 m g :=
  fun a ha sum_le_lem_288 => ⟨a, ha, by
    rw [combinatorics_graph_eq_lem_2690]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((matrix_norm_le_lem_26 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) sum_le_lem_288)).trans h⟩

theorem norm_le_lem_596 (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (m : ℕ) {g : CoreArithmeticNs1920 n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : MatrixLinearNs16 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem combinatorics_graph_prop_of_norm_lem_12 {𝔥 : CoreArithmeticNs2466 n ℚ_[l]} {m : ℕ} {u v : CoreArithmeticNs1920 n ℚ_[l]} (hu : ‖u‖ ≤ 1) (core_arithmetic_eq_lem_15176 : ‖v‖ ≤ 1)
    (pu : MatrixLinearNs16 𝔥 m u) (coreArithmeticDef_584 : MatrixLinearNs16 𝔥 m v) : MatrixLinearNs16 𝔥 m (u * v) := fun a ha sum_le_lem_288 => by
  obtain ⟨b, hb, cont_sum_eq_lem_2⟩ := coreArithmeticDef_584 a ha sum_le_lem_288
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (matrix_norm_le_lem_26 _ _).trans (mul_le_one₀ core_arithmetic_eq_lem_15176 (norm_nonneg _) sum_le_lem_288)
    · rw [norm_neg]
      rw [combinatorics_graph_eq_lem_2690] at cont_sum_eq_lem_2
      exact cont_sum_eq_lem_2.trans (pow_le_one₀ combinatorics_graph_lt_lem_732.le norm_le_lem_104.le)
  obtain ⟨b', hb', h_eq_hyp_2740⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ h_eq_hyp_2740)
  exact ((matrix_norm_le_lem_26 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans cont_sum_eq_lem_2

theorem norm_le_lem_932 (X X' : CoreArithmeticNs1920 n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_le_lem_604 _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (norm_le_lem_604 _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((norm_abs_le_lem_120 X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem norm_le_lem_1132 {X X' : CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ} (hr : r ≤ IsNormPrimeLtPred l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖IsNormSumLePred8 X' - IsNormSumLePred8 X - (X' - X)‖ ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have abelianHeightsDef_526 : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := norm_sum_le_lem_110 (hX.trans hr)
  have s2 := norm_sum_le_lem_110 (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : IsNormSumLePred8 X' - IsNormSumLePred8 X - (X' - X) = ∑' k, (combinatoricsGraphDef_100 X' (k + 2) - combinatoricsGraphDef_100 X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, combinatorics_graph_eq_lem_1426, norm_le_lem_1148] at a1 a2
    rw [IsNormSumLePred8, IsNormSumLePred8, ← a1, ← a2]
    abel
  rw [e]
  have hq : (IsNormPrimeLtPred l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ combinatorics_graph_lt_lem_732, mul_one]
    exact hr.trans (pow_le_of_le_one combinatorics_graph_lt_lem_732.le norm_le_lem_104.le two_ne_zero)
  refine norm_sum_le_lem_94 (t2.sub t1) (by positivity) fun k => ?_
  have e2 : combinatoricsGraphDef_100 X' (k + 2) - combinatoricsGraphDef_100 X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [combinatoricsGraphDef_100, combinatoricsGraphDef_100, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := norm_le_lem_108 (l := l) (k + 2)
  have p := norm_le_lem_932 X X' abelianHeightsDef_526 hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((IsNormPrimeLtPred l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos combinatorics_graph_lt_lem_732 _) f) p (norm_nonneg _) (by positivity)
    _ = ((IsNormPrimeLtPred l)⁻¹ * r) ^ k * ((IsNormPrimeLtPred l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((IsNormPrimeLtPred l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem norm_le_lem_640 {X X' : CoreArithmeticNs1920 n ℚ_[l]} {r : ℝ} (hr : r ≤ IsNormPrimeLtPred l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖IsNormSumLePred8 (-X) * IsNormSumLePred8 X' - 1 - (X' - X)‖ ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have abelianHeightsDef_526 : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ IsNormPrimeLtPred l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : IsNormSumLePred8 (-X) * IsNormSumLePred8 X = 1 := by
    have := combinatorics_graph_eq_of_norm_lem_2 h1
    rwa [neg_neg] at this
  have e : IsNormSumLePred8 (-X) * IsNormSumLePred8 X' - 1 - (X' - X) =
      IsNormSumLePred8 (-X) * (IsNormSumLePred8 X' - IsNormSumLePred8 X - (X' - X)) + (IsNormSumLePred8 (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have witt_subspace_eq_lem_336 : (IsNormPrimeLtPred l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos combinatorics_graph_lt_lem_732 2), mul_one]; exact hr
  have n1 : ‖IsNormSumLePred8 (-X) - 1‖ ≤ r := by
    have h2 := norm_le_lem_1070 h1
    have e2 : IsNormSumLePred8 (-X) - 1 = (IsNormSumLePred8 (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((IsNormPrimeLtPred l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ combinatorics_graph_lt_lem_732).2 norm_le_lem_104.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_le_lem_604 _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_lem_828 h1)).trans (norm_le_lem_1132 hr hX hX'))
  · refine (norm_le_lem_604 _ _).trans ?_
    calc ‖IsNormSumLePred8 (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (IsNormPrimeLtPred l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left abelianHeightsDef_526 one_le) (norm_nonneg _)

theorem norm_le_lem_844 {A : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖A‖ ≤ IsNormPrimeLtPred l ^ 2) : ‖IsNormSumLePred8 A - 1‖ ≤ ‖A‖ := by
  have e : IsNormSumLePred8 A - 1 = (IsNormSumLePred8 A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((norm_le_lem_1070 h).trans ?_) le_rfl)
  have q : (IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos combinatorics_graph_lt_lem_732 2), mul_one]; exact h
  calc (IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((IsNormPrimeLtPred l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section h_step_hyp_22816
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.MatrixLinearNs1720

theorem norm_exists_of_submodule_lem_16 (L : MatrixMatrixSumStruct n) (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (C : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])) (hC : C ⊓ matrix_linear_prop_lem_2132 L 𝔥 = ⊥) :
    ∃ (S : Finset (IsPolynomialRingsEqPred490 n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : CoreArithmeticNs1920 n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have PolynomialRingsNs1658 : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, IsNormPrimeLtPred l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (norm_le_lem_104 (l := l))
    refine ⟨N, ?_⟩
    calc IsNormPrimeLtPred l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have CombinatoricsGraphNs172 : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : IsPolynomialRingsEqPred490 n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : IsPolynomialRingsEqPred490 n ℚ_[l] →ₗ[ℚ_[l]] IsPolynomialRingsEqPred490 n ℚ_[l] := H'.projection 𝔥 hc.symm
  have h_step_hyp_15242 : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let h_step_hyp_26106 := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → IsPolynomialRingsEqPred490 n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (combinatoricsGraphDef_128 ((l : ℚ_[l]) ^ N • (s : IsPolynomialRingsEqPred490 n ℚ_[l]))) ∘ₗ (combinatoricsGraphDef_116 L) ∘ₗ C.subtype
  have h_step_hyp_50412 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : IsPolynomialRingsEqPred490 n ℚ_[l]))) := fun _ _ => rfl
  have h_step_hyp_24996 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (h_step_hyp_15242 _).1 ((h_step_hyp_50412 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ convexMeasureDef_642), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (IsPolynomialRingsEqPred490 n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : IsPolynomialRingsEqPred490 n ℚ_[l]) ∈ matrix_linear_prop_lem_2132 L 𝔥 := by
      simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [PureShimura.L.matrix_eq_lem_1910]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : IsPolynomialRingsEqPred490 n ℚ_[l]) ∈ C ⊓ matrix_linear_prop_lem_2132 L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, h_step_hyp_24212, hK0⟩ := Φ.exists_antilipschitzWith h_step_hyp_24996
  refine ⟨S, N, K0 * (2 * ‖h_step_hyp_26106‖) + 1, by positivity, PolynomialRingsNs1658, CombinatoricsGraphNs172, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖h_step_hyp_26106‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, h_tendsto_hyp_68, cont_sum_eq_lem_2⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : IsPolynomialRingsEqPred490 n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (h_step_hyp_15242 b).2 h_tendsto_hyp_68, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖h_step_hyp_26106‖ * δ :=
      (h_step_hyp_26106.le_opNorm _).trans (mul_le_mul_of_nonneg_left cont_sum_eq_lem_2 (norm_nonneg _))
    have polynomial_rings_not_lem_24 : ‖π (F *ᵥ w)‖ ≤ ‖h_step_hyp_26106‖ * ‖F‖ :=
      (h_step_hyp_26106.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((matrix_norm_le_lem_26 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (CombinatoricsGraphNs172 s s.2))) (norm_nonneg _))
    calc _ ≤ ‖h_step_hyp_26106‖ * δ + ‖h_step_hyp_26106‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 polynomial_rings_not_lem_24)
      _ ≤ ‖h_step_hyp_26106‖ * max δ ‖F‖ + ‖h_step_hyp_26106‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖h_step_hyp_26106‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖h_step_hyp_26106‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖h_step_hyp_26106‖) + 1) * max δ ‖F‖ := by nlinarith

end h_step_hyp_22816

section h_step_hyp_41230
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.MatrixLinearNs1720

theorem norm_le_lem_154 (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem norm_lt_lem_78 {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    IsNormPrimeLtPred l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← combinatorics_graph_eq_lem_2690] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem finrank_card_le_of_submodule_lem_8 (L : MatrixMatrixSumStruct n) (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (C : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])) (hC : C ⊓ matrix_linear_prop_lem_2132 L 𝔥 = ⊥)
    {r : ℝ} (abelianHeightsDef_526 : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (CoreArithmeticNs1920 n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, matrixDef_514 L g ∧ ArtinGaloisNs2082 r g 1 ∧ ∀ g' ∈ s, MatrixLinearNs16 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, PolynomialRingsNs1658, CombinatoricsGraphNs172, hsep⟩ := norm_exists_of_submodule_lem_16 L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let coreArithmeticDef_2754 := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] IsPolynomialRingsEqPred490 n ℚ_[l] := C.subtype ∘ₗ coreArithmeticDef_2754.equivFun.symm.toLinearMap
  have h_mem_hyp_624 : ∀ t, β t ∈ C := fun t => (coreArithmeticDef_2754.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp coreArithmeticDef_2754.equivFun.symm.injective
  obtain ⟨AlgClosureLoc6, h_step_hyp_20472, h_le_hyp_9416⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(coreArithmeticDef_2754 i : IsPolynomialRingsEqPred490 n ℚ_[l])‖
  have constantZero : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_le_hyp_7382 : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (coreArithmeticDef_2754 i : IsPolynomialRingsEqPred490 n ℚ_[l]) := by
      show ((coreArithmeticDef_2754.equivFun.symm t : C) : IsPolynomialRingsEqPred490 n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg constantZero fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(coreArithmeticDef_2754 j : IsPolynomialRingsEqPred490 n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have matrix_linear_eq_zero_lem_828 : 0 < IsNormPrimeLtPred l ^ 2 := pow_pos combinatorics_graph_lt_lem_732 2
  set μ := min (IsNormPrimeLtPred l ^ 2) (min r (IsNormPrimeLtPred l ^ 2 / K))
  have core_arithmetic_ne_zero_lem_264 : 0 < μ := lt_min matrix_linear_eq_zero_lem_828 (lt_min abelianHeightsDef_526 (div_pos matrix_linear_eq_zero_lem_828 K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos core_arithmetic_ne_zero_lem_264 (by linarith : (0 : ℝ) < B + 1)) (norm_le_lem_104 (l := l))
  set R := IsNormPrimeLtPred l ^ k * B
  have hR : R < μ := by
    have core_arithmetic_ne_zero_lem_632 : 0 ≤ IsNormPrimeLtPred l ^ k := pow_nonneg combinatorics_graph_lt_lem_732.le k
    calc R ≤ IsNormPrimeLtPred l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_ne_zero_lem_632
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have ArtinGaloisNs1956 : R ≤ IsNormPrimeLtPred l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have ArtinGaloisNs2232 : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (IsNormPrimeLtPred l)⁻¹ ^ 2 * R with h_step_hyp_9328
  have ArtinGaloisNs1226 : K * q < 1 := by
    have h1 : R < IsNormPrimeLtPred l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (IsNormPrimeLtPred l ^ 2)⁻¹ := by rw [h_step_hyp_9328, inv_pow]; ring
      _ < IsNormPrimeLtPred l ^ 2 * (IsNormPrimeLtPred l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ matrix_linear_eq_zero_lem_828.ne'
  have h_lt_hyp_1152 : (0 : ℝ) < AlgClosureLoc6 := NNReal.coe_pos.2 h_step_hyp_20472
  obtain ⟨M0, prop_fld_1538⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * AlgClosureLoc6 + 1)) (norm_le_lem_104 (l := l))
  have hM : IsNormPrimeLtPred l ^ M0 * (K * AlgClosureLoc6) ≤ 1 := by
    have p0 : 0 ≤ IsNormPrimeLtPred l ^ M0 := pow_nonneg combinatorics_graph_lt_lem_732.le M0
    calc IsNormPrimeLtPred l ^ M0 * (K * AlgClosureLoc6) ≤ IsNormPrimeLtPred l ^ M0 * (K * AlgClosureLoc6 + 1) := by gcongr; linarith
      _ ≤ (K * AlgClosureLoc6 + 1)⁻¹ * (K * AlgClosureLoc6 + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let absMeasurableDef : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have h_step_hyp_56320 : ∀ t, ‖absMeasurableDef t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_le_lem_154 _
  let X : (Fin d → Fin (l ^ m')) → CoreArithmeticNs1920 n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (absMeasurableDef t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (absMeasurableDef t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_le_lem_990 L _).trans (h_le_hyp_7382 _ (h_step_hyp_56320 t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → CoreArithmeticNs1920 n ℚ_[l] := fun t => IsNormSumLePred8 (X t)
  have mvpoly_poly_eq_zero_of_prime_val_lem : ∀ t, matrixDef_514 L (g t) ∧ (g t)⁻¹ = IsNormSumLePred8 (-X t) := fun t => combinatorics_graph_eq_of_norm_lem_4 L ((hX t).trans ArtinGaloisNs1956) (fun x => combinatorics_graph_eq_lem_4688 L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ MatrixLinearNs16 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' h_ne_hyp_304 hP
    set y := (l : ℚ_[l]) ^ k • (β (absMeasurableDef t') - β (absMeasurableDef t)) with h_step_hyp_37684
    have core_arithmetic_lt_lem_398 : y ∈ C := C.smul_mem _ (C.sub_mem (h_mem_hyp_624 _) (h_mem_hyp_624 _))
    have mvpolyPolyMvpolyDef_202 : ad L ℚ_[l] y = X t' - X t := by
      rw [h_step_hyp_37684, PureShimura.L.matrix_linear_eq_zero_lem_1314, PureShimura.L.matrix_linear_eq_lem_7996, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with h_diff_hyp_104
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := norm_le_lem_640 ArtinGaloisNs1956 (hX t) (hX t')
      rw [← mvpolyPolyMvpolyDef_202] at hb
      calc ‖F‖ = ‖IsNormSumLePred8 (-X t) * IsNormSumLePred8 (X t') - 1 - ad L ℚ_[l] y‖ := by rw [h_diff_hyp_104, (mvpoly_poly_eq_zero_of_prime_val_lem t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact norm_le_lem_990 L y
    have hy := hsep y core_arithmetic_lt_lem_398 F (IsNormPrimeLtPred l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, cont_sum_eq_lem_2⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (PolynomialRingsNs1658 s hs)) (CombinatoricsGraphNs172 s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (PolynomialRingsNs1658 s hs)), ?_⟩
      rw [combinatorics_graph_eq_lem_2690] at cont_sum_eq_lem_2
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [h_diff_hyp_104, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * IsNormPrimeLtPred l ^ m := by
      rcases le_total (IsNormPrimeLtPred l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_ne_hyp_304
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have log_eventually_lem_8 := norm_lt_lem_78 hi
    have d1 : IsNormPrimeLtPred l ^ m' < ‖absMeasurableDef t' - absMeasurableDef t‖ := log_eventually_lem_8.trans_le (norm_le_pi_norm (absMeasurableDef t' - absMeasurableDef t) i)
    have d2 : ‖absMeasurableDef t' - absMeasurableDef t‖ ≤ AlgClosureLoc6 * ‖β (absMeasurableDef t') - β (absMeasurableDef t)‖ := by
      have := h_le_hyp_9416.le_mul_dist (absMeasurableDef t') (absMeasurableDef t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = IsNormPrimeLtPred l ^ k * ‖β (absMeasurableDef t') - β (absMeasurableDef t)‖ := by
      rw [h_step_hyp_37684, norm_smul, norm_pow]
    have low : K * IsNormPrimeLtPred l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have core_arithmetic_ne_zero_lem_632 : 0 < IsNormPrimeLtPred l ^ k := pow_pos combinatorics_graph_lt_lem_732 k
      have h5 : IsNormPrimeLtPred l ^ m' < AlgClosureLoc6 * ‖β (absMeasurableDef t') - β (absMeasurableDef t)‖ := d1.trans_le d2
      calc K * (IsNormPrimeLtPred l ^ m' * IsNormPrimeLtPred l ^ k * IsNormPrimeLtPred l ^ M0)
          = IsNormPrimeLtPred l ^ k * IsNormPrimeLtPred l ^ m' * (IsNormPrimeLtPred l ^ M0 * K) := by ring
        _ ≤ IsNormPrimeLtPred l ^ k * IsNormPrimeLtPred l ^ m' * (1 / AlgClosureLoc6) := by
          gcongr
          rw [le_div_iff₀ h_lt_hyp_1152]
          linarith [hM]
        _ < IsNormPrimeLtPred l ^ k * (AlgClosureLoc6 * ‖β (absMeasurableDef t') - β (absMeasurableDef t)‖) * (1 / AlgClosureLoc6) := by gcongr
        _ = IsNormPrimeLtPred l ^ k * ‖β (absMeasurableDef t') - β (absMeasurableDef t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (mvpoly_poly_eq_zero_of_prime_val_lem t).1.1.1)]
    exact norm_le_lem_534 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro matrixLinearDef_936 hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(mvpoly_poly_eq_zero_of_prime_val_lem t).1, (matrix_norm_iff_lem abelianHeightsDef_526).1 ((norm_le_lem_844 ((hX t).trans ArtinGaloisNs1956)).trans_lt ((hX t).trans_lt ArtinGaloisNs2232)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end h_step_hyp_41230

def IsCardNcardAbsIffPred : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (𝔥 : CoreArithmeticNs2466 n ℚ_[l]) (T : CoreArithmeticNs1920 n ℚ_[l]), (matrix_linear_nonempty_lem_12 L).Nonempty →
  PureShimura.Lie.MatrixLinearNs34 L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ matrix_linear_prop_lem_2132 L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (CoreArithmeticNs1920 n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ matrix_linear_prop_lem_2132 L 𝔥) - 1)) ∧
      ∀ g, matrixDef_514 L g → g * T = T * g → ∃ g' ∈ s, matrixDef_514 L g' ∧ MatrixLinearNs16 𝔥 m (g'⁻¹ * g)

theorem IsMatrixLinearEqPred1772 (h2 : IsCardNcardAbsIffPred) : TensorLiouvilleNs22 := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, norm_le_lem_26⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (matrix_linear_prop_lem_2132 L 𝔥)
  have discrDef_14 : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ matrix_linear_prop_lem_2132 L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : matrix_linear_prop_lem_2132 L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := finrank_card_le_of_submodule_lem_8 L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := norm_le_lem_26 m
    refine ⟨s, ?_, hs'⟩
    rw [discrDef_14]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section h_step_hyp_55948
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem combinatorics_graph_mem_lem_192 (L : MatrixMatrixSumStruct n) {T : CoreArithmeticNs1920 n ℚ_[l]} (hT : PureShimura.Lie.MatrixLinearNs34 L T) {𝔥 : CoreArithmeticNs2466 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ matrix_linear_prop_lem_2132 L 𝔥, T *ᵥ x ∈ matrix_linear_prop_lem_2132 L 𝔥 := by
  intro x hx
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem finrank_le_lem_52 (L : MatrixMatrixSumStruct n) {T : CoreArithmeticNs1920 n ℚ_[l]} (hT : PureShimura.Lie.MatrixLinearNs34 L T) {𝔥 : CoreArithmeticNs2466 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ matrix_linear_prop_lem_2132 L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ matrix_linear_prop_lem_2132 L 𝔥) ≤
      Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ matrix_linear_prop_lem_2132 L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := matrix_linear_prop_lem_2132 L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (combinatorics_graph_mem_lem_192 L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l] ⧸ 𝔫) - 1
  omega

end h_step_hyp_55948

end PureShimura.PolynomialRingsNs606
