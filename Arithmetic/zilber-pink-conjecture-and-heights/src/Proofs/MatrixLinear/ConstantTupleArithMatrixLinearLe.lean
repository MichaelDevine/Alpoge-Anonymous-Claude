import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMemPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section arith

theorem matrix_linear_le_lem_124 (k : ℕ) : 2 ≤ constantSizeC k := by
  unfold constantSizeC
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem matrix_linear_le_lem_532 (k : ℕ) : 36 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have h_norm_lt_hyp_22 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold constantSizeC
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem matrix_linear_lt_lem_84 (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  have := matrix_linear_le_lem_124 k
  exact_mod_cast (show 0 < constantSizeC k by omega)

theorem matrix_linear_le_lem_172 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / constantSizeC k ≤ polynomialRingsDef_244 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ constantSizeC k := by exact_mod_cast matrix_linear_le_lem_532 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lt_hyp_346 := matrix_linear_lt_lem_84 k
  have core_arithmetic_eq_lem_1694 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [polynomialRingsDef_244, div_le_div_iff₀ h_lt_hyp_346 core_arithmetic_eq_lem_1694]
  nlinarith

theorem matrix_linear_lt_lem_320 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < artinGaloisDef_1422 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvpoly_poly_tot_deg_eq_lem_16 k := by unfold mvpoly_poly_tot_deg_eq_lem_16; positivity
  have he : 0 < polynomialRingsDef_244 k := by unfold polynomialRingsDef_244; positivity
  have hc : 0 < mvpoly_poly_coeff_le_lem_92 k s 1 := by
    unfold mvpoly_poly_coeff_le_lem_92
    rw [if_neg one_ne_zero]
    positivity
  unfold artinGaloisDef_1422
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_le_lem_1638 (x : CoreArithmeticNs30 ι φ s k) (l : ι) : (absDef_454 x l : ℝ) ≤ 1 := by
  have h2 := matrix_linear_le_lem_124 k
  have hx : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ constantSizeC k := max_le h2 hx.le
  simp only [absDef_454, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (matrix_linear_lt_lem_84 k)]
  exact_mod_cast hle

private theorem polynomial_rings_le_lem_774 (x : CoreArithmeticNs30 ι φ s k) (l : CombinatoricsGraphNs618 ι κ φ s) : (absDef_50 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact matrix_linear_le_lem_1638 x l
  · simp [absDef_50]
  · simp [absDef_50]
  · exact matrix_linear_le_lem_1638 x l
  · simp [absDef_50]

theorem matrix_linear_mem_lem_1458 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (l : ι) : (polynomialRingsDef_1220 κ x i (.inl l) : ℝ) = absDef_454 x l := by
  have hT : (Sum.inl l : CombinatoricsGraphNs618 ι κ φ s) ∈ IsAbsLePred118 κ i := by simp [IsAbsLePred118]
  simp only [polynomialRingsDef_1220, hT, ↓reduceIte]
  rfl

theorem matrix_linear_le_lem_520 (x : CoreArithmeticNs30 ι φ s k) (i : Fin s) (l : CombinatoricsGraphNs618 ι κ φ s) :
    (polynomialRingsDef_1220 κ x i l : ℝ) ≤ wittSubspaceDef_564 (IsAbsLePred118 κ i) l := by
  by_cases h : l ∈ IsAbsLePred118 κ i
  · simp only [polynomialRingsDef_1220, wittSubspaceDef_564, h, ↓reduceIte]
    exact polynomial_rings_le_lem_774 x l
  · simp [polynomialRingsDef_1220, wittSubspaceDef_564, h]

theorem matrix_linear_eq_lem_13852 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => τ l + c) b = deg_ne_lem p τ b + c * deg_ne_lem p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb =>
    rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
  | single v e =>
    simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem inj_eq_lem_518 : Function.Injective (primeDef_138 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : ConvexMeasureNs106 (absDef_140 ι κ φ n s) => u.1) h
  simp only [primeDef_138, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem matrix_linear_prop_lem_656 (ω : CombinatoricsGraphNs618 ι κ φ s → ℝ) (b : CombinatoricsGraphNs4 (fun _ : ι => n)) :
    deg_ne_lem p ω (Finsupp.mapDomain (primeDef_138 (κ := κ) (φ := φ) (s := s) n) b) = deg_ne_lem p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [Finsupp.mapDomain_add, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [deg_ne_lem, Finsupp.weight_single]
    rfl

theorem matrix_linear_prop_lem_252 {ω : CombinatoricsGraphNs618 ι κ φ s → ℝ} {γ : ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)}
    (h : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => ω (.inl l)) γ) :
    IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n P ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) ω γ := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  change a ∈ (rename (primeDef_138 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective inj_eq_lem_518] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [matrix_linear_prop_lem_656]
  exact supp_iff_lem_50.1 h b hb

theorem sum_prod_mem_lem_224 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs16 K dep), (∀ a, Q a ∈ IsSubmoduleAbsLePred p dep K ω γ) → ∏ a, Q a ∈ IsSubmoduleAbsLePred p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := witt_subspace_mem_lem_190 (h 0) (sum_prod_mem_lem_224 m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem matrix_linear_lt_lem_460 : PrimeCardStruct2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_eq_hyp_5914 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_ne_zero_hyp_934⟩ := h_eq_hyp_5914
  have h_le_hyp_6562 : 0 ≤ polynomialRingsDef_682 x i := by unfold polynomialRingsDef_682; positivity
  have h_eq_hyp_1590 := matrix_linear_le_lem_172 hk
  have he : 0 ≤ polynomialRingsDef_244 k := by unfold polynomialRingsDef_244; positivity
  have hfac : ∀ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (polynomialRingsDef_1220 κ x i l : ℝ)) (polynomialRingsDef_682 x i) := by
    intro a
    apply matrix_linear_prop_lem_252
    refine supp_iff_lem_50.2 fun b hb => ?_
    have h1 : deg_ne_lem p 1 b ≤ k := supp_iff_lem_50.1 (hP a).1 b hb
    have h2 : deg_ne_lem p τ b ≤ γ i := supp_iff_lem_50.1 (hP a).2 b hb
    have hc : 0 ≤ polynomialRingsDef_244 k / k + 3 / constantSizeC k := by unfold polynomialRingsDef_244; positivity
    have h3 : (polynomialRingsDef_244 k / k + 3 / constantSizeC k) * deg_ne_lem p 1 b ≤ (polynomialRingsDef_244 k / k + 3 / constantSizeC k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_step_hyp_50878 : polynomialRingsDef_244 k / k * k = polynomialRingsDef_244 k := by field_simp
    have h_step_hyp_2602 : 3 / (constantSizeC k : ℝ) * k = 3 * k / constantSizeC k := by ring
    have h4 : (polynomialRingsDef_244 k / k + 3 / constantSizeC k) * k = polynomialRingsDef_244 k + 3 * k / constantSizeC k := by rw [add_mul, h_step_hyp_50878, h_step_hyp_2602]
    have h5 := h_ne_zero_hyp_934 i
    have key : deg_ne_lem p (fun l => τ l + (polynomialRingsDef_244 k / k + 3 / constantSizeC k)) b ≤ polynomialRingsDef_682 x i := by
      rw [matrix_linear_eq_lem_13852]
      linarith
    refine (sum_le_lem_1482 (fun l => ?_) b).trans key
    show (polynomialRingsDef_1220 κ x i (.inl l) : ℝ) ≤ _
    rw [matrix_linear_mem_lem_1458]
    linarith [(hfτ l).2]
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_lem_224 m (fun a => IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := PolynomialRingsNs940.matrix_linear_mem_lem_974 (matrix_linear_le_lem_520 (κ := κ) x i) le_rfl hR
  have hmul := witt_subspace_mem_lem_190 mvpoly_poly_tot_deg_le_lem_206 hR'
  have hθ := matrix_linear_lt_lem_320 s hk
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le (matrix_linear_lt_lem_84 k) hN
  have ideal_iff_lem_88 := mul_le_mul_of_nonneg_right hm h_le_hyp_6562
  have h_le_hyp_7372 := mul_pos hθ h_le_hyp_1950
  refine supp_iff_lem_40.2 fun a ha => ?_
  have hd := supp_iff_lem_50.1 hmul a ha
  unfold polynomialRingsDef_222
  nlinarith

end Arithmetic2.ConstantTuple
