import Proofs.MatrixLinear.MatrixLinearNs1982MatrixLinearNs1818
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ComplexAnalytic.MatrixLinearNs1982CoreArithmeticNs3786
import Proofs.WittSubspace.MatrixLinearNs1982CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.CombinatoricsGraphNs1064.Y PureShimura.Z.PolynomialRingsNs1000
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110 core_arithmetic_iff_lem_476)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred idealIdealDef matrixMatrixDef_4)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {Z Z' n : IsPolynomialRingsEqPred490 D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)}
open PureShimura.E.MatrixLinearNs1048
open W (IsPolynomialRingsNeZeroPred IsMvpolyPolyExistsPred54)

def core_arithmetic_le_lem_4224 (a : D.MatrixLinearNs1498) (j : Fin a.m) : IsPolynomialRingsEqPred490 D.n ℂ := fun i => (a.N j i : ℂ)
def coreArithmeticDef_62 (a : D.MatrixLinearNs1498) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ coeff_eq_lem_6 D.L ℂ, ∃ j, Z = ω *ᵥ core_arithmetic_le_lem_4224 a j}
variable (a : D.MatrixLinearNs1498)
theorem submodule_mem_lem_46 (j : Fin a.m) : core_arithmetic_le_lem_4224 a j ∈ coreArithmeticDef_62 a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem matrixLinearDef_184 : Ab (coreArithmeticDef_62 a) := by
  have ind : ∀ A B A' B' : CoreArithmeticNs1920 D.n ℂ, (∀ ω ∈ coeff_eq_lem_6 D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (core_arithmetic_le_lem_4224 a j) * B = A' * ad D.L ℂ (core_arithmetic_le_lem_4224 a j) * B') → ∀ Z ∈ coreArithmeticDef_62 a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [submodule_matrix_mem_lem_6 o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [sum_eq_zero_lem_176, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [matrix_linear_eq_lem_7480, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ coeff_eq_lem_6 D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := mvpoly_poly_eq_lem_914.1
  have e : ∀ j, ad D.L ℂ (core_arithmetic_le_lem_4224 a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => matrix_eq_lem_2770 ℂ _
  have core_arithmetic_le_lem_4728 : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (core_arithmetic_le_lem_4224 a j) = ad D.L ℂ (core_arithmetic_le_lem_4224 a j) * ad D.L ℂ x) → ∀ Z ∈ coreArithmeticDef_62 a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : CoreArithmeticNs1920 D.n ℂ, (∀ ω ∈ coeff_eq_lem_6 D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (core_arithmetic_le_lem_4224 a j) * B = 0) → ∀ Z ∈ coreArithmeticDef_62 a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨core_arithmetic_le_lem_4728 Z' (fun j => core_arithmetic_le_lem_4728 _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := matrix_linear_eq_lem_4996 (L := D.L) (a.N j) (a.N i)
    rw [(a.polynomialRingsDef_124 j i i).1, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.polynomialRingsDef_124 i j l).2, map_zero]) Z m
theorem matrix_linear_mem_lem_1776 (j : Fin a.m) (ζ : ℂ) : a.sumDef_266 (Pi.single j ζ) = ζ • core_arithmetic_le_lem_4224 a j := by
  rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem matrix_linear_ne_zero_lem_38 (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem matrix_linear_eq_lem_3840 (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : ConvexMeasureSitesNs2 x (ζ • core_arithmetic_le_lem_4224 a j) := by
  rw [← matrix_linear_mem_lem_1776]; exact a.pos _ (matrix_linear_ne_zero_lem_38 a j h) x hx
variable (ψ k P) in
def PolynomialRingsNs922 : Prop := ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, ψ (arithmeticAction (γ ^ P) y) = D.detDef_26 (IsAbsPropPred2 D (γ ^ P)) y ^ k * ψ y
variable (cn : IsDiffAbsExistsPred)
include cn
theorem matrix_linear_eq_lem_458 (l : PolynomialRingsNs922 ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • core_arithmetic_le_lem_4224 a j) = ψ x := by
  obtain ⟨γ, g1, -, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 core_arithmetic_mem_lem_478 a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, matrix_linear_mem_lem_1776] at coreArithmeticDef_2204
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • core_arithmetic_le_lem_4224 a j) = IsAbsPropPred2 D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, core_arithmetic_eq_lem_1408, pow_zero]; exact (matrix_eq_lem_1670 (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (matrixLinearDef_184 a).add (Submodule.smul_mem _ _ (submodule_mem_lem_46 a j))
        (Submodule.smul_mem _ _ (submodule_mem_lem_46 a j)), ih, ← coreArithmeticDef_2204, pow_succ, CombinatoricsGraphNs1064.P.matrix_eq_lem_372]
  have b := core_arithmetic_mem_lem_812 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (pow_mem g1 P))
  rw [val, e, card_exists_lem_116 core_arithmetic_mem_lem_478 hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : ComplexAnalyticNs30 D) (P0 : 0 < P) {k' : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hψ : D.ComplexAnalyticNs154 ψ) (hf : f ∈ D.IsNormAbsExistsPred8) (hg : g ∈ D.IsNormAbsExistsPred8) (h_eq_hyp_9542 : PolynomialRingsNs922 ψ k P)
  (mvpoly_poly_le_of_submodule_lem : PolynomialRingsNs922 f (k + k') P) (matrixLinearDef_900 : PolynomialRingsNs922 g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg h_eq_hyp_9542 mvpoly_poly_le_of_submodule_lem matrixLinearDef_900 e n0
theorem derivDef_6 (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ ConvexMeasureOrderNs ψ k (core_arithmetic_le_lem_4224 a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (coreArithmeticDef_62 a).smul_mem ζ (submodule_mem_lem_46 a j)
  have up : ∀ u w, D.ComplexAnalyticNs154 u → PolynomialRingsNs922 u w P → CoreArithmeticNs3786 c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • core_arithmetic_le_lem_4224 a j) := fun u w h l ζ z v core_arithmetic_eq_lem_15176 => by
    have hx := (c.bij.1 v core_arithmetic_eq_lem_15176).1
    have o := matrix_linear_eq_lem_3840 a j hx z
    refine ⟨matrix_linear_eq_lem_5376 cn h c (F := fun ζ : ℂ => ζ • core_arithmetic_le_lem_4224 a j) (analyticAt_id.smul analyticAt_const) (fun q => (matrixLinearDef_184 a).polynomial_rings_eq_lem_90 (ms q)) core_arithmetic_eq_lem_15176 o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • core_arithmetic_le_lem_4224 a j) = val u w (c.pt v) (ζ • core_arithmetic_le_lem_4224 a j)
    rw [add_smul, (IsAbsPropPred42 cn (matrixLinearDef_184 a) hx (ms _) (ms _) o (matrix_linear_eq_lem_3840 a j (combinatorics_graph_eq_lem_30 o).1 (by simp))).2, matrix_linear_eq_lem_458 a cn l j (combinatorics_graph_eq_lem_30 o).1]
    rfl
  have convexMeasureDef_860 : ∀ u w, u ∈ D.IsNormAbsExistsPred8 → IsNormExistsPred56 c.Ω fun q => val u w (c.pt q.2) (q.1 • core_arithmetic_le_lem_4224 a j) := fun u w h v core_arithmetic_eq_lem_15176 => by
    obtain ⟨C, b, C0, hC⟩ := submodule_mem_lem_284 core_arithmetic_mem_lem_478 a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds core_arithmetic_eq_lem_15176, (c.matrix_linear_eq_lem_6810.1 v core_arithmetic_eq_lem_15176).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 log_sum_prod_exists_lem ζ z
    have := hC _ (c.bij.1 v' m1).1 log_sum_prod_exists_lem _ _ (matrix_linear_ne_zero_lem_38 a j z) (by rw [matrix_linear_mem_lem_1776]; exact combinatorics_graph_eq_lem_30 (matrix_linear_eq_lem_3840 a j (c.bij.1 v' m1).1 z) :
      D.SchemesCurvesNs116 _ _ (IsCombinatoricsGraphExistsPred (c.pt v') (D.e2 (ζ • core_arithmetic_le_lem_4224 a j))))
    rwa [matrix_linear_mem_lem_1776, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := artin_galois_exists_lem_16 (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ h_eq_hyp_9542) (up f _ hf.1 mvpoly_poly_le_of_submodule_lem) (up g _ hg.1 matrixLinearDef_900)
    (convexMeasureDef_860 f _ hf) (convexMeasureDef_860 g _ hg) (fun ζ z v core_arithmetic_eq_lem_15176 => by
      simp only [val]
      rw [e _ (combinatorics_graph_eq_lem_30 (matrix_linear_eq_lem_3840 a j (c.bij.1 v core_arithmetic_eq_lem_15176).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := matrix_linear_eq_lem_458 a cn matrixLinearDef_900 j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • core_arithmetic_le_lem_4224 a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => matrix_linear_eq_lem_3840 a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← matrix_linear_eq_lem_458 a cn h_eq_hyp_9542 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem core_arithmetic_eq_zero_lem_48 (s : IsPolynomialRingsNeZeroPred D) (b : ContainsSpecialLinear D) (matrixLinearDef_1292 : H.MatrixLinearNs130 a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.sumDef_266 fun j => I * t j)‖ ≤ S := by
  choose C C0 d using derivDef_6 a cn c P0 hψ hf hg h_eq_hyp_9542 mvpoly_poly_le_of_submodule_lem matrixLinearDef_900 e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ∃ j, Z = (r : ℂ) • (polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ core_arithmetic_le_lem_4224 a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ coreArithmeticDef_62 a := hV ▸ (AddSubmonoid.closure_le (S := (coreArithmeticDef_62 a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (coreArithmeticDef_62 a).smul_mem _ (Submodule.subset_span ⟨_, matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 o), j, rfl⟩))
  have lin_indep_exists_lem : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → IsPolynomialRingsEqPred490 D.n ℂ),
      (∀ i, ConvexMeasureOrderNs ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.sumDef_266 fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_896 s b matrixLinearDef_1292 P0 δ0
    have cast : ∀ (B : CoreArithmeticNs1920 D.n ℚ) j, polynomial_rings_eq_of_matrix_lem_166 B *ᵥ core_arithmetic_le_lem_4224 a j = fun i => ((B *ᵥ submoduleDef_248 (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [polynomial_rings_eq_of_matrix_lem_166, core_arithmetic_le_lem_4224, submoduleDef_248, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (polynomial_rings_eq_of_matrix_lem_166 (η p.1) *ᵥ core_arithmetic_le_lem_4224 a p.2) =
        ∑ j, (t j : ℂ) • (polynomial_rings_eq_of_matrix_lem_166 (∑ i, r i • η i) *ᵥ core_arithmetic_le_lem_4224 a j) := fun r t => by
      have : polynomial_rings_eq_of_matrix_lem_166 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • polynomial_rings_eq_of_matrix_lem_166 (η i) := Matrix.ext fun _ _ => by simp [polynomial_rings_eq_of_matrix_lem_166, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => polynomial_rings_eq_of_matrix_lem_166 (η p.1) *ᵥ core_arithmetic_le_lem_4224 a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (matrixLinearDef_184 a) (submodule_mem_lem_46 a _) (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (pow_mem (u1 p.1).1 P)) (h_eq_hyp_9542 _ (u1 p.1).1)
      rwa [show IsAbsPropPred2 D (γ p.1 ^ P) = polynomial_rings_eq_of_matrix_lem_166 (submoduleDef_162 (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_20322 (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, mul_smul I, ← Finset.smul_sum]
      rw [lin, wittMvpolyPolyDef_84, show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := lin_indep_exists_lem 1 one_pos
  obtain ⟨S, hS⟩ := ArtinGaloisStruct12 cn (matrixLinearDef_184 a) w v1 hψ c (by positivity) v2 a.matrix_linear_exists_lem_198
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := lin_indep_exists_lem δ δ0
  obtain ⟨τ, h_lt_hyp_930, h_le_hyp_8912, h_le_hyp_5996⟩ := v3 t t0
  have := ((hS x hx).core_arithmetic_prop_lem_8 cn (matrixLinearDef_184 a) w v1 (a.matrix_linear_exists_lem_198.2 hx) h_lt_hyp_930 Finset.univ 0 (zero_mem _)).2
  rw [zero_add, h_le_hyp_5996] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h_le_hyp_8912 C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
