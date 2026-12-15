import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable [PolynomialRingsNs10]

section arith

private theorem polynomial_rings_le_lem_734 (k : ℕ) : 2 ≤ PolynomialRingsNs10.sz k := by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega

private theorem matrix_linear_le_lem_1020 (k : ℕ) : 36 * k ^ 3 ≤ PolynomialRingsNs10.sz k := by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega

private theorem mvpoly_poly_le_lem_124 (k : ℕ) : (0 : ℝ) < PolynomialRingsNs10.sz k := by
  have := polynomial_rings_le_lem_734 k
  exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by omega)

private theorem matrix_linear_le_lem_172 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / PolynomialRingsNs10.sz k ≤ CoreArithmeticNs200.polynomialRingsDef_1178
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ PolynomialRingsNs10.sz k := by exact_mod_cast matrix_linear_le_lem_1020 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_lt_hyp_346 := mvpoly_poly_le_lem_124 k
  have core_arithmetic_eq_lem_1694 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [CoreArithmeticNs200.polynomialRingsDef_1178, div_le_div_iff₀ h_lt_hyp_346 core_arithmetic_eq_lem_1694]
  nlinarith

private theorem matrix_linear_lt_lem_320 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < CoreArithmeticNs200.polynomialRingsDef_56 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < CoreArithmeticNs200.polynomialRingsDef_1106 k := by unfold CoreArithmeticNs200.polynomialRingsDef_1106; positivity
  have he : 0 < CoreArithmeticNs200.polynomialRingsDef_1178 k := by unfold CoreArithmeticNs200.polynomialRingsDef_1178; positivity
  have hc : 0 < CoreArithmeticNs200.polynomialRingsDef_958 k s 1 := by
    unfold CoreArithmeticNs200.polynomialRingsDef_958
    rw [if_neg one_ne_zero]
    positivity
  unfold CoreArithmeticNs200.polynomialRingsDef_56
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem matrix_linear_le_lem_1568 (x : PolynomialRingsStruct64 ι φ s k) (l : ι) : (absDef_326 x l : ℝ) ≤ 1 :=
    by
  have h2 := polynomial_rings_le_lem_734 k
  have hx : (x.1 l : ℕ) < PolynomialRingsNs10.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ PolynomialRingsNs10.sz k := max_le h2 hx.le
  simp only [absDef_326, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (mvpoly_poly_le_lem_124 k)]
  exact_mod_cast hle

private theorem polynomial_rings_le_lem_262 (x : PolynomialRingsStruct64 ι φ s k) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) :
    (IsSuppLePred2 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact matrix_linear_le_lem_1568 x l
  · simp [IsSuppLePred2]
  · simp [IsSuppLePred2]
  · exact matrix_linear_le_lem_1568 x l
  · simp [IsSuppLePred2]

private theorem matrix_linear_mem_lem_1458 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) (l : ι) : (polynomialRingsDef_628 κ x i
    (.inl l) : ℝ) = absDef_326 x l := by
  have hT : (Sum.inl l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) ∈ CoreArithmeticNs200.IsAbsLePred146 κ i :=
      by simp [CoreArithmeticNs200.IsAbsLePred146]
  simp only [polynomialRingsDef_628, hT, ↓reduceIte]
  rfl

private theorem matrix_linear_le_lem_520 (x : PolynomialRingsStruct64 ι φ s k) (i : Fin s) (l : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s) :
    (polynomialRingsDef_628 κ x i l : ℝ) ≤ wittSubspaceDef_564 (CoreArithmeticNs200.IsAbsLePred146 κ i) l := by
  by_cases h : l ∈ CoreArithmeticNs200.IsAbsLePred146 κ i
  · simp only [polynomialRingsDef_628, wittSubspaceDef_564, h, ↓reduceIte]
    exact polynomial_rings_le_lem_262 x l
  · simp [polynomialRingsDef_628, wittSubspaceDef_564, h]

private theorem matrix_linear_eq_lem_13852 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => τ l + c) b = deg_ne_lem p τ b + c * deg_ne_lem p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb =>
    rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
  | single v e =>
    simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem inj_eq_lem_518 : Function.Injective (CoreArithmeticNs200.primeDef_228 (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : ConvexMeasureNs106 (CoreArithmeticNs200.primeDef_182 ι κ φ n s) => u.1) h
  simp only [CoreArithmeticNs200.primeDef_228, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem matrix_linear_prop_lem_656 (ω : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℝ) (b : CombinatoricsGraphNs4 (fun _ : ι => n)) :
    deg_ne_lem p ω (Finsupp.mapDomain (CoreArithmeticNs200.primeDef_228 (κ := κ) (φ := φ) (s := s) n) b) = deg_ne_lem p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [Finsupp.mapDomain_add, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [deg_ne_lem, Finsupp.weight_single]
    rfl

private theorem matrix_linear_prop_lem_252 {ω : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℝ} {γ : ℝ} {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
    (fun _ : ι => n)}
    (h : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => ω (.inl l)) γ) :
    CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n P ∈ IsSubmoduleAbsLePred p (CoreArithmeticNs200.primeDef_182 ι κ φ n s)
        (MatrixLinearNs370.AlgClosureLoc6 p) ω γ := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  change a ∈ (rename (CoreArithmeticNs200.primeDef_228 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective inj_eq_lem_518] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [matrix_linear_prop_lem_656]
  exact supp_iff_lem_50.1 h b hb

private theorem sum_prod_mem_lem_224 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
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

theorem matrix_linear_lt_lem_182 : PrimeCardStruct := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_eq_hyp_5914 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_ne_zero_hyp_934⟩ := h_eq_hyp_5914
  have h_le_hyp_6562 : 0 ≤ polynomialRingsDef_1094 x i := by unfold polynomialRingsDef_1094; positivity
  have h_eq_hyp_1590 := matrix_linear_le_lem_172 hk
  have he : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k := by unfold CoreArithmeticNs200.polynomialRingsDef_1178; positivity
  have hfac : ∀ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      IsSubmoduleAbsLePred p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (polynomialRingsDef_628 κ x i l : ℝ))
              (polynomialRingsDef_1094 x i) := by
    intro a
    apply matrix_linear_prop_lem_252
    refine supp_iff_lem_50.2 fun b hb => ?_
    have h1 : deg_ne_lem p 1 b ≤ k := supp_iff_lem_50.1 (hP a).1 b hb
    have h2 : deg_ne_lem p τ b ≤ γ i := supp_iff_lem_50.1 (hP a).2 b hb
    have hc : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / PolynomialRingsNs10.sz k :=
        by unfold CoreArithmeticNs200.polynomialRingsDef_1178; positivity
    have h3 : (CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / PolynomialRingsNs10.sz k) * deg_ne_lem p 1 b ≤ (CoreArithmeticNs200.polynomialRingsDef_1178 k / k +
        3 / PolynomialRingsNs10.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_step_hyp_50878 : CoreArithmeticNs200.polynomialRingsDef_1178 k / k * k = CoreArithmeticNs200.polynomialRingsDef_1178 k := by field_simp
    have h_step_hyp_2602 : 3 / (PolynomialRingsNs10.sz k : ℝ) * k = 3 * k / PolynomialRingsNs10.sz k := by ring
    have h4 : (CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / PolynomialRingsNs10.sz k) * k = CoreArithmeticNs200.polynomialRingsDef_1178 k + 3 * k /
        PolynomialRingsNs10.sz k := by rw [add_mul, h_step_hyp_50878, h_step_hyp_2602]
    have h5 := h_ne_zero_hyp_934 i
    have key : deg_ne_lem p
        (fun l => τ l + (CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / PolynomialRingsNs10.sz k)) b ≤ polynomialRingsDef_1094 x i := by
      rw [matrix_linear_eq_lem_13852]
      linarith
    refine (sum_le_lem_1482 (fun l => ?_) b).trans key
    show (polynomialRingsDef_628 κ x i (.inl l) : ℝ) ≤ _
    rw [matrix_linear_mem_lem_1458]
    linarith [(hfτ l).2]
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_lem_224 m
      (fun a => CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := PolynomialRingsNs940.matrix_linear_mem_lem_974 (matrix_linear_le_lem_520 (κ := κ) x i) le_rfl hR
  have hmul := witt_subspace_mem_lem_190 mvpoly_poly_tot_deg_le_lem_206 hR'
  have hθ := matrix_linear_lt_lem_320 s hk
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le (mvpoly_poly_le_lem_124 k) hN
  have ideal_iff_lem_88 := mul_le_mul_of_nonneg_right hm h_le_hyp_6562
  have h_le_hyp_7372 := mul_pos hθ h_le_hyp_1950
  refine supp_iff_lem_40.2 fun a ha => ?_
  have hd := supp_iff_lem_50.1 hmul a ha
  unfold CoreArithmeticNs200.polynomialRingsDef_110
  nlinarith

end ExplicitBounds.MatrixLinearNs2654
