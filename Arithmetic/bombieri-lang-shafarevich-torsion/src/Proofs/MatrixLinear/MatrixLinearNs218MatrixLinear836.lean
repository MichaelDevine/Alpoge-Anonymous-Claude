import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.CoreArithmetic.FPolynomialRingsNs2228
import Proofs.ComplexAnalytic.FAckermannBound
import Proofs.PolynomialRings.BProd94
import Proofs.MatrixLinear.GLArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.MatrixLinearNs218

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

def matrixLinearDef_836 {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure ArtinGaloisNs80 where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [tot_deg_eq_of_mvpoly_poly_lem_16 : DecidableEq ι]
  L : Type
  PolynomialRingsNs756 : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  ArtinGaloisNs636 : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] ArtinGaloisNs80.fin ArtinGaloisNs80.tot_deg_eq_of_mvpoly_poly_lem_16

structure ArtinGaloisNs80.ConvexMeasureSitesNs2 (M : ArtinGaloisNs80) : Prop where
  tot_deg_le_fld_8 : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  abs_iff_lem_184 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.PolynomialRingsNs756 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.ArtinGaloisNs636 m d ζ → M.ArtinGaloisNs636 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (matrixLinearDef_836 d') (M.R l m ζ) = 0) → M.ArtinGaloisNs636 m d' ζ

def IsMvpolyPolyEventuallyPred4 (M : ArtinGaloisNs80) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.PolynomialRingsNs756 m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev MatrixLinearNs920 (M : ArtinGaloisNs80) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def CoreArithmeticNs872 (M : ArtinGaloisNs80) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) : Prop :=
  ArtinGaloisNs2186 S (fun m x => M.ArtinGaloisNs636 m (g m x) x.1 ∧ ¬ IsMvpolyPolyEventuallyPred4 M m x.1)

def IsMatrixLinearEventuallyPred24 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) : Prop :=
  ∀ᶠ m in PolynomialRingsNs2228, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def IsMvpolyPolyTotDegEventuallyPred2 {M : ArtinGaloisNs80} (δ : ℕ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) G = 0

def IsMatrixLinearExistsPred324 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, IsMvpolyPolyTotDegEventuallyPred2 δ S g J

def IsMvpolyPolyCardExistsPred52 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → IsMvpolyPolyTotDegEventuallyPred2 δ S g J

def mvpolyPolySuppDef_66 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem matrix_linear_eq_of_mvpoly_poly_lem_556 {n : ℕ} (j : TensorLiouvilleNs66.GL.ComplexAnalyticNs196 n) (G : MvPolynomial (TensorLiouvilleNs66.GL.ComplexAnalyticNs196 n) ℂ) :
    TensorLiouvilleNs66.GL.mvpolyPolySuppDef_66 j G = mvpolyPolySuppDef_66 j G := rfl

def IsMvpolyPolyPropPred118 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (ConvexMeasureNs1902 : Finset M.ι) : Prop :=
  ∀ j, j ∉ ConvexMeasureNs1902 → ∀ᶠ m in PolynomialRingsNs2228, (Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0

structure MatrixLinearNs70 (M : ArtinGaloisNs80) where
  PolynomialRingsNs1072 : ℕ
  ℓ : ℕ
  val_fld_2394 : ℕ
  sum_le_lem_288 : ℕ
  emb : ℕ → X M.K 0 → X PolynomialRingsNs1072 ℓ
  combinatoricsGraphDef_260 : ℕ → X PolynomialRingsNs1072 ℓ → M.ι → ℂ
  zeta : ℕ → X PolynomialRingsNs1072 ℓ → Fin M.K → ℂ
  f : Fin sum_le_lem_288 → ℕ → X PolynomialRingsNs1072 ℓ → ℂ
  h : ℕ → X PolynomialRingsNs1072 ℓ →ₗ[ℂ] (Fin val_fld_2394 → ℂ)
  eg : M.ι → Fin PolynomialRingsNs1072
  matrixLinearDef_936 : ℕ → M.ι → ℤ
  MatrixLinearNs898 : Fin ℓ → Fin M.K → ℚ

open Classical in
def MatrixLinearNs70.CombinatoricsGraphNs800 {M : ArtinGaloisNs80} (MatrixLinearNs718 : MatrixLinearNs70 M) (S : ArtinGaloisNs56 M.K 0) : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ :=
  fun m => (S m).image (MatrixLinearNs718.emb m)

open Classical in
def MatrixLinearNs70.pull {M : ArtinGaloisNs80} (MatrixLinearNs718 : MatrixLinearNs70 M) (S : ArtinGaloisNs56 M.K 0) (S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ) : ArtinGaloisNs56 M.K 0 :=
  fun m => (S m).filter (fun x => MatrixLinearNs718.emb m x ∈ S' m)

structure MatrixLinearNs70.Spec {M : ArtinGaloisNs80} (MatrixLinearNs718 : MatrixLinearNs70 M) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (MatrixLinearNs718.emb m) (S m : Set (X M.K 0))
  base : Base T (MatrixLinearNs718.CombinatoricsGraphNs800 S)
  prop_fld_596 : ∀ i, IsCoreArithmeticExistsPred364 T (MatrixLinearNs718.CombinatoricsGraphNs800 S) (MatrixLinearNs718.f i)
  prop_fld_484 : ∀ i, ArtinGaloisNs2186 (MatrixLinearNs718.CombinatoricsGraphNs800 S) (fun m x => MatrixLinearNs718.f i m x = 0)
  prop_fld_1592 : ∀ e, ∃ i, ∀ m x, MatrixLinearNs718.f i m x = MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m x) (Pm e m)
  prop_fld_654 : ∀ m, ∀ x ∈ S m, MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) = matrixLinearDef_836 (g m x)
  prop_fld_1870 : ∀ m, ∀ x ∈ S m, MatrixLinearNs718.zeta m (MatrixLinearNs718.emb m x) = x.1
  inj_fld : Function.Injective MatrixLinearNs718.eg
  prop_fld_564 : ∀ m x (e : M.ι), MatrixLinearNs718.combinatoricsGraphDef_260 m x e = (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (MatrixLinearNs718.eg e)
  prop_fld_524 : ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin M.K → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x) ∧ ∀ x, ‖abelianHeightsDef_72 x‖ ≤ T m ^ C * ‖x‖
  deriv_coeff_nat_deg_eq_lem_10 : ∀ m x, x.2 = fun i => ∑ j, ((MatrixLinearNs718.MatrixLinearNs898 i j : ℚ) : ℂ) * MatrixLinearNs718.zeta m x j
  convex_measure_eq_lem_6880 : MatrixLinearNs718.ℓ + Module.finrank ℚ Λ = M.K
  prop_fld_1978 : ∀ κ : Fin MatrixLinearNs718.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i) ∉ Λ
  prop_fld_2002 : MatrixLinearNs718.val_fld_2394 ≤ MatrixLinearNs718.ℓ
  prop_fld_1166 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ x' ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, MatrixLinearNs718.h m x = MatrixLinearNs718.h m x'
  h_bound : MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ → ∃ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x x' : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖MatrixLinearNs718.h m x - MatrixLinearNs718.h m x'‖)
  encode : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → M.PolynomialRingsNs756 m (MatrixLinearNs718.combinatoricsGraphDef_260 m x) (MatrixLinearNs718.zeta m x)
  core_arithmetic_eq_lem_5498 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → MatrixLinearNs718.combinatoricsGraphDef_260 m x = MatrixLinearNs718.combinatoricsGraphDef_260 m x₀ → MatrixLinearNs718.zeta m x = MatrixLinearNs718.zeta m x₀ → x = x₀

def IsMvpolyPolyTotDegExistsPred28 (M : ArtinGaloisNs80) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → TensorLiouvilleNs66.GL.IsMatrixLinearEqPred986 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, ArtinGaloisNs2186 S (fun m x => MvPolynomial.eval (matrixLinearDef_836 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : ArtinGaloisNs56 M.K 0) (MatrixLinearNs718 : MatrixLinearNs70 M), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ MatrixLinearNs718.Spec T S' g (TensorLiouvilleNs66.GL.Loc T S) Pm

def IsMvpolyPolySubmoduleEqPred : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MatrixLinearNs718.Spec T S g Λ Pm →
    (ContainsSpecialLinear T S → ContainsSpecialLinear T (MatrixLinearNs718.CombinatoricsGraphNs800 S)) ∧
    (∀ (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι), ArtinGaloisNs2186 (MatrixLinearNs718.CombinatoricsGraphNs800 S) (IsComplexAnalyticExistsPred54 T (MatrixLinearNs718.eg ∘ h_step_hyp_48394))) ∧
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs1778 (MatrixLinearNs718.pull S S') S ∧ ContainsSpecialLinear T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleExistsPred14 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MatrixLinearNs718.Spec T S g Λ Pm → ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → IsAbsSumEventuallyPred T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ TensorLiouvilleNs66.GL.Loc T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleEventuallyPred2 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MatrixLinearNs718.Spec T S g Λ Pm → MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ → 0 < MatrixLinearNs718.ℓ →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) →
    (∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin MatrixLinearNs718.PolynomialRingsNs1072 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ TensorLiouvilleNs66.GL.Loc T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleEventuallyPred6 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MatrixLinearNs718.Spec T S g Λ Pm → ∀ (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι), Function.Injective h_step_hyp_48394 →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) →
    (∃ Dg : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (MatrixLinearNs718.eg (h_step_hyp_48394 i))) G = 0) →
    IsMatrixLinearExistsPred324 (MatrixLinearNs718.pull S S') g (Finset.univ.image h_step_hyp_48394)

def ArtinGaloisNs678 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M), MatrixLinearNs718.Spec T S g Λ Pm →
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, AnalyticAt ℂ y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearNs718.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e'] H = 0) →
      IsMvpolyPolyEventuallyPred4 M m x.1

def IsMvpolyPolySubmoduleEqPred2 : Prop :=
  ArtinGaloisNs678 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M) (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → MatrixLinearNs718.Spec T S g Λ Pm → IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs2186 S' (TensorLiouvilleNs66.GL.IsMatrixLinearPropPred46 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394)) → False

def IsMvpolyPolySubmoduleLePred : Prop :=
  TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 → ArtinGaloisNs678 → TendstoStruct4 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (δ : ℕ), M.ConvexMeasureSitesNs2 → 1 ≤ k → Function.Injective h_step_hyp_48394 → TensorLiouvilleNs66.GL.MatrixLinearNs1090 T →
    CoreArithmeticNs872 M S g → MatrixLinearNs718.Spec T S g Λ Pm → IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs2186 S' (TensorLiouvilleNs66.GL.IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394)) →
      ∃ (S'' : ArtinGaloisNs56 M.K 0) (g' : MatrixLinearNs920 M), ArtinGaloisNs1778 S'' (MatrixLinearNs718.pull S S') ∧ ContainsSpecialLinear T S'' ∧
        CoreArithmeticNs872 M S'' g' ∧ IsMatrixLinearEventuallyPred24 S'' g'

def IsMvpolyPolyCardExistsPred8 : Prop :=
  TendstoStruct4 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (k : ℕ) (ConvexMeasureNs1902 : Finset M.ι),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g k → ConvexMeasureNs1902.card = k →
    ∃ S' : ArtinGaloisNs56 M.K 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ (IsMatrixLinearExistsPred324 S' g ConvexMeasureNs1902 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, ArtinGaloisNs2186 S' (fun m x => MvPolynomial.eval (matrixLinearDef_836 (g m x)) (Pm e m) = 0)) ∧
        IsMvpolyPolyPropPred118 S' g Pm ConvexMeasureNs1902)

def IsCardExistsPred22 (M : ArtinGaloisNs80) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (k : ℕ) (ConvexMeasureNs1902 : Finset M.ι), TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S →
    IsMvpolyPolyCardExistsPred52 S g k → ConvexMeasureNs1902.card = k →
    ∃ S' : ArtinGaloisNs56 M.K 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 1 ≤ k ∧
      (IsMatrixLinearExistsPred324 S' g ConvexMeasureNs1902 ∨ ∃ g' : MatrixLinearNs920 M, CoreArithmeticNs872 M S' g' ∧ IsMatrixLinearEventuallyPred24 S' g')

def IsCardEqPred10 : Prop :=
  TensorLiouvilleNs66.F.IsTendstoInjExistsPred → TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 → TendstoStruct4 → TendstoCardStruct → TensorLiouvilleNs66.GL.IsMatrixLinearExistsPred530 → IsMvpolyPolySubmoduleEqPred → IsMvpolyPolySubmoduleExistsPred14 → ArtinGaloisNs678 → IsMvpolyPolySubmoduleEqPred2 → IsMvpolyPolySubmoduleLePred →
    IsMvpolyPolyCardExistsPred8 → IsMvpolyPolySubmoduleEventuallyPred6 → IsMvpolyPolySubmoduleEventuallyPred2 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ), M.ConvexMeasureSitesNs2 → IsMvpolyPolyTotDegExistsPred28 M T → IsCardExistsPred22 M T

theorem card_eq_lem_662 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) : IsMvpolyPolyCardExistsPred52 S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J matrix_eq_zero_lem_168 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem matrix_linear_prop_lem_802 {M : ArtinGaloisNs80} (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (hc : IsMatrixLinearEventuallyPred24 S g) :
    IsMvpolyPolyCardExistsPred52 S g 0 := by
  refine ⟨1, le_rfl, fun J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using matrix_eq_zero_lem_168)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (matrixLinearDef_836 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => matrixLinearDef_836 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (matrixLinearDef_836 g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (matrixLinearDef_836 g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def ConvexMeasureNs386 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ), IsCardExistsPred22 M T → ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → False

def IsMatrixLinearEqPred740 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ), M.ConvexMeasureSitesNs2 → TensorLiouvilleNs66.F.IsTendstoInjExistsPred → TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 → TendstoStruct4 → TendstoCardStruct → IsMvpolyPolyTotDegExistsPred28 M T →
    ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → False

theorem matrix_linear_prop_lem_2058 (n1 : TensorLiouvilleNs66.GL.IsMatrixLinearExistsPred530) (h_step_hyp_49808 : IsMvpolyPolySubmoduleEqPred) (h_step_hyp_35738 : IsMvpolyPolySubmoduleExistsPred14) (artin_galois_eq_lem_10278 : ArtinGaloisNs678) (h_step_hyp_10436 : IsMvpolyPolySubmoduleEqPred2) (h_step_hyp_50858 : IsMvpolyPolySubmoduleLePred)
    (h_step_hyp_9674 : IsMvpolyPolyCardExistsPred8) (h_step_hyp_44390 : IsMvpolyPolySubmoduleEventuallyPred6) (h_step_hyp_45730 : IsMvpolyPolySubmoduleEventuallyPred2) (li : IsCardEqPred10) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) : IsMatrixLinearEqPred740 := by
  intro M T hM absDef_436 polynomialRingsDef_124 pf pc fr S g hT hR hB
  exact core_arithmetic_le_lem_2090 M T (li absDef_436 polynomialRingsDef_124 pf pc n1 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 M T hM fr) S g hT hR hB

abbrev CoreArithmeticNs2294 (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev MatrixLinearStruct310 (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def subsetEqualIndicator {n k : ℕ} (ζ : CoreArithmeticNs2294 n k → ℂ) : CoreArithmeticNs2294 n k → ℂ :=
  Sum.elim (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (ζ (Sum.inl i))) (fun j => complexAnalyticDef_42 (ζ (Sum.inr j)))

def mvpolyPolyDef_420 {c c' : ℕ} (d : MatrixLinearStruct310 c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def IsMvpolyPolyPropPred208 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : MatrixLinearStruct310 c c' → ℂ) (ζ : CoreArithmeticNs2294 n k → ℂ) : Prop :=
  (∀ F ∈ PolynomialRingsNs1066, MvPolynomial.eval (subsetEqualIndicator ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, mvpolyPolyDef_420 d e 0 0 * mvpolyPolyDef_420 d e 1 1 - mvpolyPolyDef_420 d e 0 1 * mvpolyPolyDef_420 d e 1 0 ≠ 0 ∧
      mvpolyPolyDef_420 d e 0 0 * ζ (Sum.inl (pr e).1) + mvpolyPolyDef_420 d e 0 1 =
        ζ (Sum.inl (pr e).2) * (mvpolyPolyDef_420 d e 1 0 * ζ (Sum.inl (pr e).1) + mvpolyPolyDef_420 d e 1 1) ∧
      ((pr e).1 = (pr e).2 → mvpolyPolyDef_420 d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def IsMvpolyPolyPropPred72 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : MatrixLinearStruct310 c c' → ℤ) (ζ : CoreArithmeticNs2294 n k → ℂ) : Prop :=
  IsMvpolyPolyPropPred208 pr PolynomialRingsNs1066 a (matrixLinearDef_836 d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def IsMvpolyPolyPropPred58 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : CoreArithmeticNs2294 n k → ℂ) : Prop :=
  ∃ (d : ℂ → MatrixLinearStruct310 c c' → ℂ) (ζ : ℂ → CoreArithmeticNs2294 n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), IsMvpolyPolyPropPred208 pr PolynomialRingsNs1066 a (d s) (ζ s)) ∧
    ∀ e e' : MatrixLinearStruct310 c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def IsMvpolyPolyCardExistsPred : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (MatrixLinearNs1282 : Finset (CoreArithmeticNs2294 n k → ℂ)), (∀ ζ ∈ MatrixLinearNs1282, ∃ d : MatrixLinearStruct310 c c' → ℤ, IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d ζ) →
      c0 * T ^ ε < (MatrixLinearNs1282.card : ℝ) → ∃ p ∈ MatrixLinearNs1282, IsMvpolyPolyPropPred58 pr PolynomialRingsNs1066 a p

def mvpolyPolyDef_626 {n k : ℕ} (x : Fin (n + k) → ℂ) : CoreArithmeticNs2294 n k → ℂ := fun v => x (finSumFinEquiv v)

def mvpolyPolyDef_1148 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : CoreArithmeticNs2294 n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (MatrixLinearStruct310 c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : MatrixLinearStruct310 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : MatrixLinearStruct310 c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : MatrixLinearStruct310 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : MatrixLinearStruct310 c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : MatrixLinearStruct310 c c'))

def mvpolyPolyDef_1368 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : ArtinGaloisNs80 where
  K := n + k
  ι := MatrixLinearStruct310 c c'
  L := Fin c ⊕ Fin c'
  PolynomialRingsNs756 m d x := IsMvpolyPolyPropPred208 pr PolynomialRingsNs1066 (a m) d (mvpolyPolyDef_626 x)
  ArtinGaloisNs636 m d x := IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 (T m) (a m) d (mvpolyPolyDef_626 x)
  R l m x := mvpolyPolyDef_1148 pr (a m) (mvpolyPolyDef_626 x) l

def IsTotDegLePred2 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : CoreArithmeticNs2294 n k → ℂ)
    (l : Fin c ⊕ Fin c'), (mvpolyPolyDef_1148 pr a ζ l).totalDegree ≤ 1

def IsMvpolyPolyEqZeroPred38 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : MatrixLinearStruct310 c c' → ℂ) (ζ : CoreArithmeticNs2294 n k → ℂ), IsMvpolyPolyPropPred208 pr PolynomialRingsNs1066 a d ζ →
    ∀ l, MvPolynomial.eval d (mvpolyPolyDef_1148 pr a ζ l) = 0

def IsMvpolyPolyEqZeroPred4 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : MatrixLinearStruct310 c c' → ℤ) (ζ ζ' : CoreArithmeticNs2294 n k → ℂ),
    IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d ζ → IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d' ζ' → (∀ l, MvPolynomial.eval (matrixLinearDef_836 d') (mvpolyPolyDef_1148 pr a ζ l) = 0) →
    IsMvpolyPolyPropPred72 pr PolynomialRingsNs1066 T a d' ζ

theorem matrix_linear_prop_of_mvpoly_poly_lem_280 (h1 : IsTotDegLePred2) (h2 : IsMvpolyPolyEqZeroPred38) (h3 : IsMvpolyPolyEqZeroPred4) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a).ConvexMeasureSitesNs2 :=
  ⟨fun l m x => h1 n k c c' pr (a m) (mvpolyPolyDef_626 x) l,
    fun m d x hR l => h2 n k c c' pr PolynomialRingsNs1066 (a m) d (mvpolyPolyDef_626 x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr PolynomialRingsNs1066 (T m) (a m) d d' (mvpolyPolyDef_626 x) (mvpolyPolyDef_626 x') h h' hr⟩

def IsMvpolyPolyEqPred28 : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : ArtinGaloisNs56 (n + k) 0) (g : MatrixLinearNs920 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a)),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) S g → ContainsSpecialLinear T S → False) → IsMvpolyPolyCardExistsPred

def IsMvpolyPolyExistsPred304 : Prop :=
  TendstoStruct4 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : ArtinGaloisNs56 (n + k) 0) (g : MatrixLinearNs920 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a)),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) S g → ContainsSpecialLinear T S → TensorLiouvilleNs66.GL.IsMatrixLinearEqPred986 T S →
    ∃ (S' : ArtinGaloisNs56 (n + k) 0) (σ : Fin (n + k) → ℝ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ TensorLiouvilleNs66.GL.Loc T S →
        ArtinGaloisNs2186 S' (fun m x => MatrixLinearNs1324 T m < σ j * (x.1 j).im)

def MatrixLinearNs70.IsMatrixLinearExistsPred478 {M : ArtinGaloisNs80} (MatrixLinearNs718 : MatrixLinearNs70 M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : MatrixLinearNs718.val_fld_2394 = MatrixLinearNs718.ℓ) (h_step_hyp_15034 : Fin MatrixLinearNs718.ℓ → Fin MatrixLinearNs718.PolynomialRingsNs1072), ∀ (m : ℕ) (x : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ) (l : Fin MatrixLinearNs718.ℓ),
    MatrixLinearNs718.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (h_step_hyp_15034 l)

def IsMvpolyPolyEqPred66 : Prop :=
  TendstoStruct4 → TendstoCardStruct → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : ArtinGaloisNs56 (n + k) 0) (g : MatrixLinearNs920 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a)) (σ : Fin (n + k) → ℝ),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) S g → ContainsSpecialLinear T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ TensorLiouvilleNs66.GL.Loc T S →
      ArtinGaloisNs2186 S (fun m x => MatrixLinearNs1324 T m < σ j * (x.1 j).im)) →
    ∀ (Pm : MatrixLinearStruct310 c c' → ℕ → MvPolynomial (MatrixLinearStruct310 c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, ArtinGaloisNs2186 S (fun m x => MvPolynomial.eval (matrixLinearDef_836 (g m x)) (Pm e m) = 0)) →
      ∃ (S' : ArtinGaloisNs56 (n + k) 0) (MatrixLinearNs718 : MatrixLinearNs70 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a)), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
        MatrixLinearNs718.Spec T S' g (TensorLiouvilleNs66.GL.Loc T S) Pm ∧ MatrixLinearNs718.IsMatrixLinearExistsPred478 T

def IsMvpolyPolyEqPred82 : Prop :=
  TensorLiouvilleNs66.GL.IsNormEventuallyPred10 → TensorLiouvilleNs66.GL.IsAnalyticNormSumEventuallyPred → TensorLiouvilleNs66.GL.IsLinIndepSubmoduleSumIffPred → TensorLiouvilleNs66.F.IsTendstoEqPred14 → TensorLiouvilleNs66.F.IsTendstoEqPred10 → TensorLiouvilleNs66.F.IsTendstoEqPred12 → TensorLiouvilleNs66.F.IsTendstoEqPred16 →
    TensorLiouvilleNs66.F.IsComplexAnalyticEqPred40 → IsMvpolyPolyEqPred66

theorem matrix_linear_prop_of_mvpoly_poly_lem_464 (convexMeasureDef_106 : IsMvpolyPolyExistsPred304) (coreArithmeticDef_2204 : IsMvpolyPolyEqPred66) (pf : TendstoStruct4) (pc : TendstoCardStruct) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (PolynomialRingsNs1066 : Finset (MvPolynomial (CoreArithmeticNs2294 n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : IsMvpolyPolyTotDegExistsPred28 (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) T := by
  intro S g hT hR hB hM Pm δ IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
  obtain ⟨S1, σ, hs1, hB1, hσ, h_step_hyp_25610, hL⟩ := convexMeasureDef_106 pf n k c c' pr PolynomialRingsNs1066 T a S g hT hR hB hM
  have h_zmod_eq_hyp_14 : TensorLiouvilleNs66.GL.Loc T S1 = TensorLiouvilleNs66.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨CoreArithmeticNs2740, MatrixLinearNs718, det_eq_lem_132, val_fld_2436, hF, -⟩ := coreArithmeticDef_2204 pf pc n k c c' pr PolynomialRingsNs1066 T a S1 g σ hT (core_arithmetic_prop_lem_3008 hR hs1) hB1
    hσ h_step_hyp_25610 (fun j hj => hL j (by rwa [h_zmod_eq_hyp_14] at hj)) Pm δ IsPolyCoeffNatDegLePred6 (fun e => core_arithmetic_prop_lem_3008 (h_mem_hyp_1406 e) hs1)
  refine ⟨CoreArithmeticNs2740, MatrixLinearNs718, fun m => (det_eq_lem_132 m).trans (hs1 m), val_fld_2436, ?_⟩
  rw [← h_zmod_eq_hyp_14]
  exact hF

theorem matrix_linear_prop_lem_914 (absDef_436 : TensorLiouvilleNs66.F.IsTendstoInjExistsPred) (polynomialRingsDef_124 : TensorLiouvilleNs66.B.MvpolyPolyCardStruct34) (pf : TendstoStruct4) (pc : TendstoCardStruct) (desc : IsMatrixLinearEqPred740)
    (st : IsMvpolyPolyEqPred28) (h1 : IsTotDegLePred2) (h2 : IsMvpolyPolyEqZeroPred38) (h3 : IsMvpolyPolyEqZeroPred4) (convexMeasureDef_106 : IsMvpolyPolyExistsPred304) (coreArithmeticDef_2204 : IsMvpolyPolyEqPred66) : IsMvpolyPolyCardExistsPred :=
  st fun _ _ _ _ pr PolynomialRingsNs1066 T a S g hT hR hB =>
    desc (mvpolyPolyDef_1368 pr PolynomialRingsNs1066 T a) T (matrix_linear_prop_of_mvpoly_poly_lem_280 h1 h2 h3 pr PolynomialRingsNs1066 T a) absDef_436 polynomialRingsDef_124 pf pc
      (matrix_linear_prop_of_mvpoly_poly_lem_464 convexMeasureDef_106 coreArithmeticDef_2204 pf pc pr PolynomialRingsNs1066 T a) S g hT hR hB

def IsMatrixLinearEqPred1964 : Prop :=
  TensorLiouvilleNs66.F.IsTendstoInjExistsPred → TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 → TendstoStruct4 → TendstoCardStruct → TensorLiouvilleNs66.GL.IsMatrixLinearExistsPred530 → IsMvpolyPolySubmoduleEqPred → IsMvpolyPolySubmoduleExistsPred14 → ArtinGaloisNs678 → IsMvpolyPolySubmoduleEqPred2 → IsMvpolyPolySubmoduleLePred →
    IsMvpolyPolyCardExistsPred8 → IsMvpolyPolySubmoduleEventuallyPred6 → IsMvpolyPolySubmoduleEventuallyPred2 → IsCardEqPred10 → ConvexMeasureNs386 → IsMvpolyPolyEqPred28 → IsTotDegLePred2 → IsMvpolyPolyEqZeroPred38 → IsMvpolyPolyEqZeroPred4 → IsMvpolyPolyExistsPred304 → IsMvpolyPolyEqPred66 → IsMvpolyPolyCardExistsPred

theorem matrix_linear_eq_lem_1158 : IsMatrixLinearEqPred1964 := by
  intro absDef_436 polynomialRingsDef_124 pf pc n1 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 li core_arithmetic_le_lem_2090 st h1 h2 h3 convexMeasureDef_106 coreArithmeticDef_2204
  exact matrix_linear_prop_lem_914 absDef_436 polynomialRingsDef_124 pf pc (matrix_linear_prop_lem_2058 n1 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 li core_arithmetic_le_lem_2090) st h1 h2 h3 convexMeasureDef_106 coreArithmeticDef_2204

end

end TensorLiouvilleNs66.MatrixLinearNs218
