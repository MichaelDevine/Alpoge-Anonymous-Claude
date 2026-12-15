import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.CoreArithmetic.FPolynomialRingsNs2228
import Proofs.ComplexAnalytic.FAckermannBound
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.GL

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

structure ArtinGaloisNs2300 where
  n : ℕ
  PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  CoreArithmeticNs782 : Finset (Fin n)
  prop_fld_1970 : ∀ i, a (a i) = a i
  prop_fld_2190 : ∀ i, a i ∈ CoreArithmeticNs782 → i ∈ CoreArithmeticNs782

abbrev ComplexAnalyticNs196 (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev MatrixStruct82 (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev MatrixLinearNs920 (n : ℕ) : Type := ℕ → X n 0 → MatrixStruct82 n

def toC {n : ℕ} (g : MatrixStruct82 n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : MatrixStruct82 n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def matrixDef_840 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ComplexAnalyticNs196 n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def matrixLinearDef_1398 {n : ℕ} (g : MatrixStruct82 n) : ComplexAnalyticNs196 n → ℂ := matrixDef_840 (toC g)

def IsDetAbsLePred (D : ArtinGaloisNs2300) (T : ℝ) (N : Fin D.n → ℕ) (g : MatrixStruct82 D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    IsMvpolyPolyPropPred20 D.PolynomialRingsNs1066 D.a D.CoreArithmeticNs782 (toR g) z

def MatrixLinearNs1090 (T : ℕ → ℝ) : Prop := Tendsto T PolynomialRingsNs2228 atTop ∧ ∀ m, 1 ≤ T m

def CoreArithmeticNs872 (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n) : Prop :=
  ArtinGaloisNs2186 S (fun m x => IsDetAbsLePred D (T m) (N m) (g m x) x.1 ∧ ¬ ArtinGaloisNs2220 D.PolynomialRingsNs1066 D.a D.CoreArithmeticNs782 x.1)

def IsMatrixLinearEventuallyPred24 {n : ℕ} (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) : Prop :=
  ∀ᶠ m in PolynomialRingsNs2228, ∃ g₀ : MatrixStruct82 n, ∀ x ∈ S m, g m x = g₀

def IsMvpolyPolyTotDegEventuallyPred2 {n : ℕ} (δ : ℕ) (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) (J : Finset (ComplexAnalyticNs196 n)) : Prop :=
  ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (ComplexAnalyticNs196 n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_1398 (g m x)) G = 0

def IsMatrixLinearExistsPred324 {n : ℕ} (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) (J : Finset (ComplexAnalyticNs196 n)) : Prop := ∃ δ : ℕ, IsMvpolyPolyTotDegEventuallyPred2 δ S g J

def IsMvpolyPolyCardExistsPred52 {n : ℕ} (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (ComplexAnalyticNs196 n), J.card = k + 1 → IsMvpolyPolyTotDegEventuallyPred2 δ S g J

def mvpolyPolySuppDef_66 {n : ℕ} (j : ComplexAnalyticNs196 n) (G : MvPolynomial (ComplexAnalyticNs196 n) ℂ) : MvPolynomial (ComplexAnalyticNs196 n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def IsMatrixLinearEqPred1788 : Prop :=
  (∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → False) → TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28

def MatrixLinearNs2180 (D : ArtinGaloisNs2300) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.CoreArithmeticNs782)

def IsArtinGaloisLtPred92 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def MvpolyPolyCardStruct66 : Prop :=
  TendstoStruct4 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S →
    ∃ (S' : ArtinGaloisNs56 D.n 0) (Ti : Finset (Fin D.n)), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ Ti ⊆ MatrixLinearNs2180 D ∧
      ArtinGaloisNs2186 S' (fun m x => ∀ i ∈ MatrixLinearNs2180 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def IsArtinGaloisLtPred32 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Ti : Finset (Fin D.n)), MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → Ti ⊆ MatrixLinearNs2180 D →
    ArtinGaloisNs2186 S (fun m x => ∀ i ∈ MatrixLinearNs2180 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    ArtinGaloisNs2186 S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def IsMatrixLinearExistsPred436 : Prop :=
  TendstoStruct4 → TendstoCardStruct → IsArtinGaloisLtPred92 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0)
    (g : MatrixLinearNs920 D.n) (I : Finset (Fin D.n)), MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S →
    ArtinGaloisNs2186 S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : ArtinGaloisNs56 D.n 0) (matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 : ℕ → Fin D.n → ℤ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      ArtinGaloisNs2186 S' (fun m x => ∀ i ∈ I, g m x i 0 0 = matrix_linear_eq_lem_2192 m i ∧ g m x i 1 1 = mvpoly_poly_det_exists_lem_2 m i)

def IsMatrixLinearPropPred40 (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n) (I : Finset (Fin D.n))
    (matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.CoreArithmeticNs782 ∧
    ArtinGaloisNs2186 S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = matrix_linear_eq_lem_2192 m i ∧ g m x i 1 1 = mvpoly_poly_det_exists_lem_2 m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def IsSubmoduleAbsSumEventuallyPred {n : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := IsSubmoduleAbsSumEventuallyPred T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨ArtinGaloisNs674, h2⟩ := hν η hη
    refine ⟨C1 + ArtinGaloisNs674, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, norm_le_lem_26⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (norm_le_lem_26 x hx)
    have e2 : (C1 + ArtinGaloisNs674) * T m ^ η = C1 * T m ^ η + ArtinGaloisNs674 * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def IsMatrixLinearEqPred986 {n : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 n 0) : Prop :=
  ∀ S' : ArtinGaloisNs56 n 0, ArtinGaloisNs1778 S' S → ContainsSpecialLinear T S' → Loc T S' = Loc T S

def IsMatrixLinearExistsPred530 : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : ArtinGaloisNs56 n 0), ContainsSpecialLinear T S → ∃ S' : ArtinGaloisNs56 n 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ IsMatrixLinearEqPred986 T S'

theorem matrix_linear_prop_lem_2402 {n : ℕ} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 n 0} (h : IsMatrixLinearEqPred986 T S) (hs : ArtinGaloisNs1778 S' S)
    (hb : ContainsSpecialLinear T S') : IsMatrixLinearEqPred986 T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def IsMatrixExistsPred70 : Prop :=
  TendstoStruct4 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → IsMatrixLinearEqPred986 T S →
    ∃ S' : ArtinGaloisNs56 D.n 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → ArtinGaloisNs2186 S' (fun m x => MatrixLinearNs1324 T m < (x.1 j).im)

def IsDetMatrixNeZeroPred (D : ArtinGaloisNs2300) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  artinGaloisDef_534 z ∈ IsMvpolyPolyAbsEqZeroPred2 D.PolynomialRingsNs1066 ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.CoreArithmeticNs782 → G i 1 0 ≠ 0)

structure MatrixLinearNs70 (D : ArtinGaloisNs2300) where
  PolynomialRingsNs1072 : ℕ
  ℓ : ℕ
  val_fld_2394 : ℕ
  sum_le_lem_288 : ℕ
  emb : ℕ → X D.n 0 → X PolynomialRingsNs1072 ℓ
  combinatoricsGraphDef_260 : ℕ → X PolynomialRingsNs1072 ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X PolynomialRingsNs1072 ℓ → Fin D.n → ℂ
  f : Fin sum_le_lem_288 → ℕ → X PolynomialRingsNs1072 ℓ → ℂ
  h : ℕ → X PolynomialRingsNs1072 ℓ →ₗ[ℂ] (Fin val_fld_2394 → ℂ)
  eg : ComplexAnalyticNs196 D.n → Fin PolynomialRingsNs1072
  matrixLinearDef_936 : ℕ → ComplexAnalyticNs196 D.n → ℤ
  MatrixLinearNs898 : Fin ℓ → Fin D.n → ℚ

open Classical in
def MatrixLinearNs70.CombinatoricsGraphNs800 {D : ArtinGaloisNs2300} (MatrixLinearNs718 : MatrixLinearNs70 D) (S : ArtinGaloisNs56 D.n 0) : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ :=
  fun m => (S m).image (MatrixLinearNs718.emb m)

open Classical in
def MatrixLinearNs70.pull {D : ArtinGaloisNs2300} (MatrixLinearNs718 : MatrixLinearNs70 D) (S : ArtinGaloisNs56 D.n 0) (S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ) : ArtinGaloisNs56 D.n 0 :=
  fun m => (S m).filter (fun x => MatrixLinearNs718.emb m x ∈ S' m)

structure MatrixLinearNs70.Spec {D : ArtinGaloisNs2300} (MatrixLinearNs718 : MatrixLinearNs70 D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0)
    (g : MatrixLinearNs920 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (MatrixLinearNs718.emb m) (S m : Set (X D.n 0))
  base : Base T (MatrixLinearNs718.CombinatoricsGraphNs800 S)
  prop_fld_596 : ∀ i, IsCoreArithmeticExistsPred364 T (MatrixLinearNs718.CombinatoricsGraphNs800 S) (MatrixLinearNs718.f i)
  prop_fld_484 : ∀ i, ArtinGaloisNs2186 (MatrixLinearNs718.CombinatoricsGraphNs800 S) (fun m x => MatrixLinearNs718.f i m x = 0)
  prop_fld_1592 : ∀ e, ∃ i, ∀ m x, MatrixLinearNs718.f i m x = MvPolynomial.eval (matrixDef_840 (MatrixLinearNs718.combinatoricsGraphDef_260 m x)) (Pm e m)
  prop_fld_654 : ∀ m, ∀ x ∈ S m, MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) = toC (g m x)
  prop_fld_1870 : ∀ m, ∀ x ∈ S m, MatrixLinearNs718.zeta m (MatrixLinearNs718.emb m x) = x.1
  inj_fld : Function.Injective MatrixLinearNs718.eg
  prop_fld_564 : ∀ m x (e : ComplexAnalyticNs196 D.n),
    matrixDef_840 (MatrixLinearNs718.combinatoricsGraphDef_260 m x) e = (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (MatrixLinearNs718.eg e)
  prop_fld_524 : ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin D.n → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x) ∧ ∀ x, ‖abelianHeightsDef_72 x‖ ≤ T m ^ C * ‖x‖
  deriv_coeff_nat_deg_eq_lem_10 : ∀ m x, x.2 = fun i => ∑ j, ((MatrixLinearNs718.MatrixLinearNs898 i j : ℚ) : ℂ) * MatrixLinearNs718.zeta m x j
  convex_measure_eq_lem_6880 : MatrixLinearNs718.ℓ + Module.finrank ℚ Λ = D.n
  prop_fld_1978 : ∀ κ : Fin MatrixLinearNs718.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i) ∉ Λ
  prop_fld_2002 : MatrixLinearNs718.val_fld_2394 ≤ MatrixLinearNs718.ℓ
  prop_fld_1166 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ x' ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, MatrixLinearNs718.h m x = MatrixLinearNs718.h m x'
  h_bound : MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x x' : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖MatrixLinearNs718.h m x - MatrixLinearNs718.h m x'‖)
  encode : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → IsDetMatrixNeZeroPred D (MatrixLinearNs718.combinatoricsGraphDef_260 m x) (MatrixLinearNs718.zeta m x)
  core_arithmetic_eq_lem_5498 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → MatrixLinearNs718.combinatoricsGraphDef_260 m x = MatrixLinearNs718.combinatoricsGraphDef_260 m x₀ → MatrixLinearNs718.zeta m x = MatrixLinearNs718.zeta m x₀ → x = x₀

def ArtinGaloisNs2546 : Prop :=
  TendstoStruct4 → TendstoCardStruct → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (I : Finset (Fin D.n)) (matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 : ℕ → Fin D.n → ℤ),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → IsMatrixLinearPropPred40 D T S g I matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      ArtinGaloisNs2186 S (fun m x => MatrixLinearNs1324 T m < (x.1 j).im)) →
    ∀ (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, ArtinGaloisNs2186 S (fun m x => MvPolynomial.eval (matrixLinearDef_1398 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : ArtinGaloisNs56 D.n 0) (MatrixLinearNs718 : MatrixLinearNs70 D), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ MatrixLinearNs718.Spec T N S' g (Loc T S) Pm

def IsNormEventuallyPred10 : Prop :=
  TendstoStruct4 → TendstoCardStruct → ∀ (α : Type) (T : ℕ → ℝ), MatrixLinearNs1090 T → ∀ (S : CoreArithmeticStruct102 α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    ContainsSpecialLinear T S → ∃ (S' : CoreArithmeticStruct102 α) (x0 : ℕ → α) (η' : ℝ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 0 < η' ∧
      (∀ᶠ m in PolynomialRingsNs2228, x0 m ∈ S' m) ∧ ∀ i, ArtinGaloisNs2186 S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def IsAnalyticNormSumEventuallyPred : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), MatrixLinearNs1090 T → ∀ S : ArtinGaloisNs56 N ℓ, Base T S →
    ∀ (h_step_hyp_4124 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in PolynomialRingsNs2228, ‖complexAnalyticDef_42 (h_step_hyp_4124 m)‖ ≤ 1 / 2) ∨
        ArtinGaloisNs2186 S (fun m x => MatrixLinearNs1324 T m < (h_step_hyp_4124 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      IsCoreArithmeticExistsPred364 T S (fun m x => φ (complexAnalyticDef_42 (h_step_hyp_4124 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def IsAbsSumEventuallyPred2 : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), MatrixLinearNs1090 T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in PolynomialRingsNs2228, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (val_fld_2394 : ℕ) (IsCoreArithmeticLePred400 : Fin val_fld_2394 → Fin n) (ρ : ℕ → Fin n → Fin val_fld_2394 → ℚ), val_fld_2394 ≤ ℓ ∧
      (∀ᶠ m in PolynomialRingsNs2228, ∀ i, ε m i = ∑ k, ρ m i k • ε m (IsCoreArithmeticLePred400 k)) ∧
      (val_fld_2394 = ℓ → ∃ C' : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (IsCoreArithmeticLePred400 k) l : ℚ) : ℂ) * E l‖)

def IsLinIndepSubmoduleSumIffPred : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun h_step_hyp_11860 : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + h_step_hyp_11860.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * h_step_hyp_11860.2 i

def IsMatrixLinearEqPred826 : Prop :=
  IsNormEventuallyPred10 → IsAnalyticNormSumEventuallyPred → IsAbsSumEventuallyPred2 → IsLinIndepSubmoduleSumIffPred → TensorLiouvilleNs66.F.IsTendstoEqPred14 → TensorLiouvilleNs66.F.IsTendstoEqPred10 → TensorLiouvilleNs66.F.IsTendstoEqPred12 → TensorLiouvilleNs66.F.IsTendstoEqPred16 → TensorLiouvilleNs66.F.IsComplexAnalyticEqPred40 → ArtinGaloisNs2546

def IsMvpolyPolySubmoduleEqPred : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs1090 T → MatrixLinearNs718.Spec T N S g Λ Pm →
    (ContainsSpecialLinear T S → ContainsSpecialLinear T (MatrixLinearNs718.CombinatoricsGraphNs800 S)) ∧
    (∀ (k : ℕ) (h_step_hyp_48394 : Fin k → ComplexAnalyticNs196 D.n), ArtinGaloisNs2186 (MatrixLinearNs718.CombinatoricsGraphNs800 S) (IsComplexAnalyticExistsPred54 T (MatrixLinearNs718.eg ∘ h_step_hyp_48394))) ∧
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs1778 (MatrixLinearNs718.pull S S') S ∧ ContainsSpecialLinear T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleExistsPred14 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs1090 T → MatrixLinearNs718.Spec T N S g Λ Pm → ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → IsAbsSumEventuallyPred T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleEventuallyPred2 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs1090 T → MatrixLinearNs718.Spec T N S g Λ Pm → MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ → 0 < MatrixLinearNs718.ℓ →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) →
    (∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin MatrixLinearNs718.PolynomialRingsNs1072 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleEventuallyPred6 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs1090 T → MatrixLinearNs718.Spec T N S g Λ Pm → ∀ (k : ℕ) (h_step_hyp_48394 : Fin k → ComplexAnalyticNs196 D.n), Function.Injective h_step_hyp_48394 →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) →
    (∃ Dg : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (MatrixLinearNs718.eg (h_step_hyp_48394 i))) G = 0) →
    IsMatrixLinearExistsPred324 (MatrixLinearNs718.pull S S') g (Finset.univ.image h_step_hyp_48394)

def ArtinGaloisNs678 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs718.Spec T N S g Λ Pm →
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, AnalyticAt ℂ y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearNs718.zeta m (y s) = x.1) →
      (∀ e e' : ComplexAnalyticNs196 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![matrixDef_840 (MatrixLinearNs718.combinatoricsGraphDef_260 m (y s)) e, matrixDef_840 (MatrixLinearNs718.combinatoricsGraphDef_260 m (y s)) e'] H = 0) →
      ArtinGaloisNs2220 D.PolynomialRingsNs1066 D.a D.CoreArithmeticNs782 x.1

def IsMvpolyPolyContEventuallyPred4 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D),
    MatrixLinearNs718.Spec T N S g Λ Pm →
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ContinuousAt y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
        MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) = MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) ∧ MatrixLinearNs718.zeta m (y s) = MatrixLinearNs718.zeta m (MatrixLinearNs718.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = MatrixLinearNs718.emb m x

theorem matrix_linear_mem_lem_1988 : IsMvpolyPolyContEventuallyPred4 := by
  intro D T N S g Λ Pm MatrixLinearNs718 hF
  filter_upwards [hF.core_arithmetic_eq_lem_5498] with m hm
  intro x hx y hy hy0 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := by
    unfold MatrixLinearNs70.CombinatoricsGraphNs800
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs1 det_eq_lem_132
  exact hs1 det_eq_lem_132.1 det_eq_lem_132.2.1 det_eq_lem_132.2.2.1 det_eq_lem_132.2.2.2

def IsMvpolyPolyIdealNeZeroPred : Prop :=
  ∀ (n : ℕ) (ConvexMeasureNs1902 : Finset (ComplexAnalyticNs196 n)) (δ : ℕ), 1 ≤ δ → ∀ G : ComplexAnalyticNs196 n → MvPolynomial (ComplexAnalyticNs196 n) ℂ,
    (∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧ (G j).vars ⊆ insert j ConvexMeasureNs1902 ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (ComplexAnalyticNs196 n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ ConvexMeasureNs1902 → G j ∈ P) ∧
        ∀ F : MvPolynomial (ComplexAnalyticNs196 n) ℂ, F.vars ⊆ ConvexMeasureNs1902 → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem mvpoly_poly_supp_ne_zero_lem_8 (hC : TensorLiouvilleNs66.B.MvpolyPolyCardStruct34) : IsMvpolyPolyIdealNeZeroPred := by
  intro n ConvexMeasureNs1902 δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set (ComplexAnalyticNs196 n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (ComplexAnalyticNs196 n) ConvexMeasureNs1902 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (ComplexAnalyticNs196 n) ℂ))) ⊆ TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (ComplexAnalyticNs196 n) = 4 * n := by
    simp only [ComplexAnalyticNs196, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (ComplexAnalyticNs196 n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (ComplexAnalyticNs196 n) - ConvexMeasureNs1902.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def IsMvpolyPolyPropPred118 {n : ℕ} (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) (Pm : ComplexAnalyticNs196 n → ℕ → MvPolynomial (ComplexAnalyticNs196 n) ℂ)
    (ConvexMeasureNs1902 : Finset (ComplexAnalyticNs196 n)) : Prop :=
  ∀ j, j ∉ ConvexMeasureNs1902 → ∀ᶠ m in PolynomialRingsNs2228, (Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_1398 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0

def IsMatrixLinearPropPred46 {N ℓ a h_step_hyp_39910 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def IsMatrixLinearPropPred86 {N ℓ a h_step_hyp_39910 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_hyp_39910 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def IsMvpolyPolySubmoduleEqPred2 : Prop :=
  ArtinGaloisNs678 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D)
    (k : ℕ) (h_step_hyp_48394 : Fin k → ComplexAnalyticNs196 D.n),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → MatrixLinearNs718.Spec T N S g Λ Pm → IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs2186 S' (IsMatrixLinearPropPred46 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394)) → False

def IsMvpolyPolySubmoduleLePred : Prop :=
  IsMvpolyPolyIdealNeZeroPred → ArtinGaloisNs678 → TendstoStruct4 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0)
    (g : MatrixLinearNs920 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (MatrixLinearNs718 : MatrixLinearNs70 D) (k : ℕ) (h_step_hyp_48394 : Fin k → ComplexAnalyticNs196 D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective h_step_hyp_48394 → MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → MatrixLinearNs718.Spec T N S g Λ Pm →
    IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs2186 S' (IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394)) →
      ∃ (S'' : ArtinGaloisNs56 D.n 0) (g' : MatrixLinearNs920 D.n), ArtinGaloisNs1778 S'' (MatrixLinearNs718.pull S S') ∧ ContainsSpecialLinear T S'' ∧
        CoreArithmeticNs872 D T N S'' g' ∧ IsMatrixLinearEventuallyPred24 S'' g'

def IsMvpolyPolyCardExistsPred8 : Prop :=
  TendstoStruct4 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n)
    (k : ℕ) (ConvexMeasureNs1902 : Finset (ComplexAnalyticNs196 D.n)), MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g k →
    ConvexMeasureNs1902.card = k →
    ∃ S' : ArtinGaloisNs56 D.n 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ (IsMatrixLinearExistsPred324 S' g ConvexMeasureNs1902 ∨
      ∃ (Pm : ComplexAnalyticNs196 D.n → ℕ → MvPolynomial (ComplexAnalyticNs196 D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, ArtinGaloisNs2186 S' (fun m x => MvPolynomial.eval (matrixLinearDef_1398 (g m x)) (Pm e m) = 0)) ∧
        IsMvpolyPolyPropPred118 S' g Pm ConvexMeasureNs1902)

def IsCardExistsPred22 : Prop :=
  ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n) (k : ℕ)
    (ConvexMeasureNs1902 : Finset (ComplexAnalyticNs196 D.n)), MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g k → ConvexMeasureNs1902.card = k →
    ∃ S' : ArtinGaloisNs56 D.n 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 1 ≤ k ∧
      (IsMatrixLinearExistsPred324 S' g ConvexMeasureNs1902 ∨ ∃ g' : MatrixLinearNs920 D.n, CoreArithmeticNs872 D T N S' g' ∧ IsMatrixLinearEventuallyPred24 S' g')

def IsCardEqPred10 : Prop :=
  TensorLiouvilleNs66.F.IsTendstoInjExistsPred → IsMvpolyPolyIdealNeZeroPred → TendstoStruct4 → TendstoCardStruct → IsArtinGaloisLtPred92 → MvpolyPolyCardStruct66 → IsArtinGaloisLtPred32 → IsMatrixLinearExistsPred436 → IsMatrixLinearExistsPred530 → IsMatrixExistsPred70 → ArtinGaloisNs2546 → IsMvpolyPolySubmoduleEqPred →
    IsMvpolyPolySubmoduleExistsPred14 → ArtinGaloisNs678 → IsMvpolyPolySubmoduleEqPred2 → IsMvpolyPolySubmoduleLePred → IsMvpolyPolyCardExistsPred8 → IsMvpolyPolySubmoduleEventuallyPred6 → IsMvpolyPolySubmoduleEventuallyPred2 → IsCardExistsPred22

theorem card_eq_lem_662 {n : ℕ} (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n) : IsMvpolyPolyCardExistsPred52 S g (4 * n) := by
  refine ⟨1, le_rfl, fun J matrix_eq_zero_lem_168 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (ComplexAnalyticNs196 n) = n * (2 * 2) := by simp [ComplexAnalyticNs196, Fintype.card_prod, Fintype.card_fin]
  omega

def IsMatrixLinearEqPred1470 : Prop := ∀ (n : ℕ) (S : ArtinGaloisNs56 n 0) (g : MatrixLinearNs920 n), IsMatrixLinearEventuallyPred24 S g → IsMvpolyPolyCardExistsPred52 S g 0

theorem matrix_linear_eq_lem_1210 : IsMatrixLinearEqPred1470 := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using matrix_eq_zero_lem_168)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (matrixLinearDef_1398 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => matrixLinearDef_1398 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (matrixLinearDef_1398 g₀ e) : MvPolynomial (ComplexAnalyticNs196 n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (ComplexAnalyticNs196 n) ℂ).totalDegree
            (MvPolynomial.C (matrixLinearDef_1398 g₀ e) : MvPolynomial (ComplexAnalyticNs196 n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def ConvexMeasureNs386 : Prop :=
  IsCardExistsPred22 → ∀ (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n),
    MatrixLinearNs1090 T → CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → False

def WittSubspaceWeightNs6 : Prop :=
  TensorLiouvilleNs66.F.IsTendstoInjExistsPred → IsMvpolyPolyIdealNeZeroPred → TendstoStruct4 → TendstoCardStruct → IsMatrixLinearEqPred1788 → IsArtinGaloisLtPred92 → MvpolyPolyCardStruct66 → IsArtinGaloisLtPred32 → IsMatrixLinearExistsPred436 → IsMatrixLinearExistsPred530 → IsMatrixExistsPred70 → ArtinGaloisNs2546 →
    IsMvpolyPolySubmoduleEqPred → IsMvpolyPolySubmoduleExistsPred14 → ArtinGaloisNs678 → IsMvpolyPolySubmoduleEqPred2 → IsMvpolyPolySubmoduleLePred → IsMvpolyPolyCardExistsPred8 → IsMvpolyPolySubmoduleEventuallyPred6 → IsMvpolyPolySubmoduleEventuallyPred2 → IsCardEqPred10 → ConvexMeasureNs386 → TensorLiouvilleNs66.IsMvpolyPolyMatrixExistsPred28

theorem matrix_linear_eq_lem_2806 : TensorLiouvilleNs66.GL.WittSubspaceWeightNs6 := by
  intro absDef_436 artin_galois_eq_lem_1364 pf pc st h_step_hyp_38552 h_step_hyp_51130 h_step_hyp_45796 h_step_hyp_54760 n1 convexMeasureDef_106 coreArithmeticDef_2204 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 li core_arithmetic_le_lem_2090
  exact st (core_arithmetic_le_lem_2090 (li absDef_436 artin_galois_eq_lem_1364 pf pc h_step_hyp_38552 h_step_hyp_51130 h_step_hyp_45796 h_step_hyp_54760 n1 convexMeasureDef_106 coreArithmeticDef_2204 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730))

end

end TensorLiouvilleNs66.GL
