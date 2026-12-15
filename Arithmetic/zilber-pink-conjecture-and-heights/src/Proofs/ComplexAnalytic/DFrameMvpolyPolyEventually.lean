import Proofs.CoreArithmetic.CoreArithmeticNs116CoreArithmeticEqPart3
import Proofs.MatrixLinear.MatrixLinearFrameNs2FrameSumEq2064
import Proofs.ComplexAnalytic.ComplexAnalyticFrameNsFrameMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2594MatrixLinearMatrix
import Proofs.PolynomialRings.Count2PolynomialRingsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2372.Count2.D

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218 TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearFrameNs2 TensorLiouvilleNs66.MatrixLinearNs218.ComplexAnalyticFrameNs

def IsMvpolyPolyEventuallyPred4 (M : ArtinGaloisNs80) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.ArtinGaloisNs636 m d₀ p ∧ MatrixLinearNs2372.Count2.Germ (M.PolynomialRingsNs756 m) d₀ p

def CoreArithmeticNs872 (M : ArtinGaloisNs80) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) : Prop :=
  ArtinGaloisNs2186 S (fun m x => M.ArtinGaloisNs636 m (g m x) x.1 ∧ ¬ IsMvpolyPolyEventuallyPred4 M m x.1)

structure MvpolyPolyMvpolyStruct12 (M : ArtinGaloisNs80) : Prop where
  abs_iff_lem_184 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.PolynomialRingsNs756 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.ArtinGaloisNs636 m d ζ → M.ArtinGaloisNs636 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (matrixLinearDef_836 d') (M.R l m ζ) = 0) → M.ArtinGaloisNs636 m d' ζ

structure MvpolyPolyStruct326 {M : ArtinGaloisNs80} (MatrixLinearNs718 : MatrixLinearNs70 M) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M)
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
  encode : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → M.PolynomialRingsNs756 m (MatrixLinearNs718.combinatoricsGraphDef_260 m x) (MatrixLinearNs718.zeta m x)
  core_arithmetic_eq_lem_5498 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x₀ ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, MatrixLinearNs718.f i m x = 0) →
    MatrixLinearNs718.h m x = MatrixLinearNs718.h m x₀ → MatrixLinearNs718.combinatoricsGraphDef_260 m x = MatrixLinearNs718.combinatoricsGraphDef_260 m x₀ → MatrixLinearNs718.zeta m x = MatrixLinearNs718.zeta m x₀ → x = x₀

def IsMvpolyPolyTotDegExistsPred28 (M : ArtinGaloisNs80) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → TensorLiouvilleNs66.GL.IsMatrixLinearEqPred986 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, ArtinGaloisNs2186 S (fun m x => MvPolynomial.eval (matrixLinearDef_836 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : ArtinGaloisNs56 M.K 0) (MatrixLinearNs718 : MatrixLinearNs70 M), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ MvpolyPolyStruct326 MatrixLinearNs718 T S' g (TensorLiouvilleNs66.GL.Loc T S) Pm

def IsMvpolyPolySubmoduleEqPred : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm →
    (ContainsSpecialLinear T S → ContainsSpecialLinear T (MatrixLinearNs718.CombinatoricsGraphNs800 S)) ∧
    (∀ (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι), ArtinGaloisNs2186 (MatrixLinearNs718.CombinatoricsGraphNs800 S) (IsComplexAnalyticExistsPred54 T (MatrixLinearNs718.eg ∘ h_step_hyp_48394))) ∧
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs1778 (MatrixLinearNs718.pull S S') S ∧ ContainsSpecialLinear T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleExistsPred14 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm → ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → IsAbsSumEventuallyPred T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ TensorLiouvilleNs66.GL.Loc T (MatrixLinearNs718.pull S S')

def IsMvpolyPolySubmoduleEventuallyPred6 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm → ∀ (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι), Function.Injective h_step_hyp_48394 →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) →
    (∃ Dg : ℕ, ∀ᶠ m in PolynomialRingsNs2228, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (MatrixLinearNs718.eg (h_step_hyp_48394 i))) G = 0) →
    IsMatrixLinearExistsPred324 (MatrixLinearNs718.pull S S') g (Finset.univ.image h_step_hyp_48394)

def ArtinGaloisNs678 : Prop :=
  ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M), MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm →
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, M.ArtinGaloisNs636 m (g m x) x.1 → ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, AnalyticAt ℂ y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearNs718.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e'] H = 0) →
      IsMvpolyPolyEventuallyPred4 M m x.1

def IsMvpolyPolySubmoduleEqPred2 : Prop :=
  ArtinGaloisNs678 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M) (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι),
    TensorLiouvilleNs66.GL.MatrixLinearNs1090 T → CoreArithmeticNs872 M S g → MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm → IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) →
    ∀ S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ArtinGaloisNs1778 S' (MatrixLinearNs718.CombinatoricsGraphNs800 S) → ContainsSpecialLinear T S' →
      ArtinGaloisNs2186 S' (TensorLiouvilleNs66.GL.IsMatrixLinearPropPred46 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394)) → False

def IsMvpolyPolySubmoduleLePred : Prop :=
  TensorLiouvilleNs66.B.MvpolyPolyCardStruct34 → ArtinGaloisNs678 → TendstoStruct4 → ∀ (M : ArtinGaloisNs80) (T : ℕ → ℝ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (MatrixLinearNs718 : MatrixLinearNs70 M) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (δ : ℕ), MvpolyPolyMvpolyStruct12 M → 1 ≤ k → Function.Injective h_step_hyp_48394 → TensorLiouvilleNs66.GL.MatrixLinearNs1090 T →
    CoreArithmeticNs872 M S g → MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm → IsMvpolyPolyPropPred118 S g Pm (Finset.univ.image h_step_hyp_48394) → 1 ≤ δ →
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

section frame

variable {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {MatrixLinearNs718 : MatrixLinearNs70 M}

theorem card_mem_lem_22 (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) (m : ℕ) : (MatrixLinearNs718.CombinatoricsGraphNs800 S m).card = (S m).card := by
  classical
  unfold MatrixLinearNs70.CombinatoricsGraphNs800
  convert Finset.card_image_of_injOn (hF.inj m)

theorem complex_analytic_eq_lem_658 (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    matrixLinearDef_836 (g m x) e = (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg e) := by
  rw [← hF.prop_fld_654 m x hx]
  exact hF.prop_fld_564 m _ e

theorem sum_eq_lem_1788 (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin MatrixLinearNs718.ℓ) :
    (MatrixLinearNs718.emb m x).2 i = ∑ j, ((MatrixLinearNs718.MatrixLinearNs898 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.deriv_coeff_nat_deg_eq_lem_10 m (MatrixLinearNs718.emb m x), hF.prop_fld_1870 m x hx]

end frame

theorem complex_analytic_eq_lem_198 : IsMvpolyPolySubmoduleEqPred := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF
  refine ⟨fun hB => ?_, fun k h_step_hyp_48394 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (matrix_linear_iff_lem_908.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_mem_lem_22 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := card_iff_lem_30.mp hy
    intro i
    refine ⟨g m x (h_step_hyp_48394 i) - MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i), ?_⟩
    have h1 := complex_analytic_eq_lem_658 hF hx (h_step_hyp_48394 i)
    have h2 : matrixLinearDef_836 (g m x) (h_step_hyp_48394 i) = ((g m x (h_step_hyp_48394 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_lem_808 hS' m

theorem complex_analytic_eq_lem_1000 : IsMvpolyPolySubmoduleExistsPred14 := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i, hF.prop_fld_1978 κ hκ, ?_⟩
  rw [abs_sum_le_lem_110]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_eq_hyp_450⟩ := matrix_linear_iff_lem_908.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (MatrixLinearNs718.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • MatrixLinearNs718.MatrixLinearNs898 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [sum_eq_lem_1788 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_eq_hyp_450
  rw [e1, sum_eq_lem_2064] at h3
  exact h3.trans (log_le_lem_244 (hT.2 m) hη)

theorem complex_analytic_eq_lem_94 : IsMvpolyPolySubmoduleEventuallyPred6 := by
  intro M T S g Λ Pm MatrixLinearNs718 hT hF k h_step_hyp_48394 matrix_eq_zero_lem_168 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_ne_zero_hyp_1506, h_eq_hyp_7670, h_step_hyp_8710⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_step_hyp_48394 i) - MvPolynomial.C ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_step_hyp_48394 i) - ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_ne_zero_hyp_1506
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_step_hyp_48394
      (fun i => ((MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvpoly_poly_eq_lem_1078, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, matrix_eq_zero_lem_168.extend_apply, hcan]
  · intro v core_arithmetic_eq_lem_15176
    have h1 := MvPolynomial.vars_bind₁ σ G core_arithmetic_eq_lem_15176
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvpoly_poly_subset_lem_2 (h_step_hyp_48394 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvpoly_poly_tot_deg_le_lem_10 σ (fun i => mvpoly_poly_tot_deg_le_lem_144 _ _ _) G).trans h_eq_hyp_7670
  · intro x hx
    obtain ⟨hxS, h_eq_hyp_450⟩ := matrix_linear_iff_lem_908.mp hx
    rw [mvpoly_poly_eq_lem_1078, ← h_step_hyp_8710 _ h_eq_hyp_450]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, complex_analytic_eq_lem_658 hF hxS, hcan]

theorem complex_analytic_eq_lem_264 : ArtinGaloisNs678 := by
  intro M T S g Λ Pm MatrixLinearNs718 hF
  obtain ⟨C, hz⟩ := hF.prop_fld_524
  filter_upwards [hF.encode, hz] with m h_step_hyp_16682 h_norm_sum_le_hyp_2
  obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, hζ, -⟩ := h_norm_sum_le_hyp_2
  intro x hx hgd y hy hy0 matrix_linear_eq_of_mvpoly_poly_lem_12 hnc hH
  have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (y s), fun s => MatrixLinearNs718.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e) = fun s =>
        (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (MatrixLinearNs718.eg e) :=
      funext fun s => hF.prop_fld_564 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (matrix_linear_eq_lem_7604 _ hy))
  · have e1 : (fun s => MatrixLinearNs718.zeta m (y s)) = fun s => h_step_hyp_4124 + abelianHeightsDef_72 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (matrix_linear_eq_lem_12216 abelianHeightsDef_72 hy)
  · show MatrixLinearNs718.zeta m (y 0) = x.1
    rw [hy0, hF.prop_fld_1870 m x hx]
  · show MatrixLinearNs718.combinatoricsGraphDef_260 m (y 0) = matrixLinearDef_836 (g m x)
    rw [hy0, hF.prop_fld_654 m x hx]
  · filter_upwards [ht.eventually (h_step_hyp_16682 _ hx'), matrix_linear_eq_of_mvpoly_poly_lem_12] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {MatrixLinearNs718 : MatrixLinearNs70 M}

theorem complex_analytic_eq_lem_682 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm)
    (m : ℕ) {u : W → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (u s) e) w := by
  have complexAnalyticDef_42 : (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (u s) e) =
      fun s => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (MatrixLinearNs718.eg e) :=
    funext fun s => hF.prop_fld_564 m _ e
  rw [complexAnalyticDef_42]
  exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_eq_lem_696 _ hu))

theorem cont_eventually_lem (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ContinuousAt y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
        MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) = MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) ∧ MatrixLinearNs718.zeta m (y s) = MatrixLinearNs718.zeta m (MatrixLinearNs718.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = MatrixLinearNs718.emb m x := by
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

theorem complex_analytic_prop_of_mvpoly_poly_lem_4 (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ)
    (v : Fin k → ℂ)
    (h_eventually_hyp_136 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_hyp_48394 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_hyp_48394) ∧
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e] P = 0 := by
  classical
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  set c := MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) with hc
  have hcx : c = matrixLinearDef_836 (g m x) := by rw [hc, hF.prop_fld_654 m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_step_hyp_48394 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_step_hyp_48394 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_step_hyp_48394 i' = h_step_hyp_48394 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have matrix_eq_zero_lem_168 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ ConvexMeasureNs1902, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_eventually_hyp_136] with s hs
    intro e' matrix_linear_eq_zero_lem_1192
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 matrix_linear_eq_zero_lem_1192
    rw [hc, hF.prop_fld_564, hF.prop_fld_564, hs.2 i, hβ]
    ring
  by_cases he : e ∈ ConvexMeasureNs1902
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [matrix_eq_zero_lem_168] with s hs
      simp [hs e he]
  · obtain ⟨h_ne_zero_hyp_400, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvpoly_poly_eq_lem_1508, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvpoly_poly_coeff_eq_lem_142, h1, Polynomial.coeff_zero]
    · filter_upwards [h_eventually_hyp_136, matrix_eq_zero_lem_168] with s hs hJs
      rw [mvpoly_poly_eq_lem_284]
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
      rw [← hs.1 i0, matrix_linear_eq_zero_lem_1390]
      apply mvpoly_poly_eq_lem_470
      intro e' matrix_linear_eq_zero_lem_1192
      rcases Finset.mem_insert.1 (h_ne_zero_hyp_400 matrix_linear_eq_zero_lem_1192) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem complex_analytic_prop_of_inj_lem_2 (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (Θ : (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_le_hyp_6660 : Θ 0 = MatrixLinearNs718.emb m x)
    (h_eventually_hyp_80 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (Θ v) = 0) ∧
      MatrixLinearNs718.h m (Θ v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
      ∀ i, (Θ v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_hyp_48394 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_hyp_48394) ∧
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0)
    (h_exists_hyp_154 : ∃ (h_step_hyp_4124 : Fin M.K → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x)
    (h_step_hyp_24072 : ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, AnalyticAt ℂ y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearNs718.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e'] H = 0) →
      IsMvpolyPolyEventuallyPred4 M m x.1)
    (hnA : ¬ IsMvpolyPolyEventuallyPred4 M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MatrixLinearNs718.zeta m (Θ v) = x.1 := by
  obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, hζ⟩ := h_exists_hyp_154
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_eventually_hyp_80)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), MatrixLinearNs718.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, core_arithmetic_eq_lem_15176, witt_subspace_prop_lem_538⟩ := hex
  let y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs core_arithmetic_eq_lem_15176 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = MatrixLinearNs718.emb m x := by simp [y, h_le_hyp_6660]
  have matrixLinearDef_1242 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_eventually_hyp_136 := matrixLinearDef_1242.eventually h_eventually_hyp_80
  have h_mem_hyp_1634 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_step_hyp_24072 y (hyA 0 h_mem_hyp_1634) hy0 (h_eventually_hyp_136.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro deriv_card_coeff_prop_lem
    have h_mem_hyp_1534 : AnalyticOnNhd ℂ (fun s => MatrixLinearNs718.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => MatrixLinearNs718.zeta m (y s)) = fun s => h_step_hyp_4124 + abelianHeightsDef_72 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (complex_analytic_eq_lem_144 abelianHeightsDef_72 (hyA s hs))
    have h_zmod_eq_hyp_14 := h_mem_hyp_1534.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_mem_hyp_1634 deriv_card_coeff_prop_lem
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply witt_subspace_prop_lem_538
    have := h_zmod_eq_hyp_14 h1
    simpa [y] using this
  · intro e e'
    have h_eventually_hyp_192 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + s * v i := by
      filter_upwards [h_eventually_hyp_136] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := complex_analytic_prop_of_mvpoly_poly_lem_4 hF m x hx k h_step_hyp_48394 hinj y v h_eventually_hyp_192 hLc e
    obtain ⟨Q, hQ, hQe⟩ := complex_analytic_prop_of_mvpoly_poly_lem_4 hF m x hx k h_step_hyp_48394 hinj y v h_eventually_hyp_192 hLc e'
    exact mvpoly_poly_eventually_lem_6 (complex_analytic_eq_lem_682 hF m (hyA 0 h_mem_hyp_1634) e) (complex_analytic_eq_lem_682 hF m (hyA 0 h_mem_hyp_1634) e') hP hQ hPe hQe

theorem complex_analytic_prop_of_inj_lem_4 (hM : MvpolyPolyMvpolyStruct12 M) (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_le_hyp_6660 : Θ 0 = MatrixLinearNs718.emb m x)
    (h_eventually_hyp_80 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (Θ v) = 0) ∧
      MatrixLinearNs718.h m (Θ v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
      ∀ i, (Θ v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    (deriv_card_coeff_prop_lem : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MatrixLinearNs718.zeta m (Θ v) = x.1)
    (h_step_hyp_16682 : ∀ᶠ x'' in 𝓝 (MatrixLinearNs718.emb m x), (∀ i, MatrixLinearNs718.f i m x'' = 0) →
      MatrixLinearNs718.h m x'' = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) → M.PolynomialRingsNs756 m (MatrixLinearNs718.combinatoricsGraphDef_260 m x'') (MatrixLinearNs718.zeta m x'')) :
    (mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_step_hyp_48394 →
      F ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0) ∧
    (∀ F ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0,
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) F = 0) := by
  refine ⟨prime_prop_lem_28 fun e => complex_analytic_eq_lem_682 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
    rw [mvpoly_poly_iff_lem_82]
    filter_upwards [h_eventually_hyp_80] with v core_arithmetic_eq_lem_15176
    show MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) (Pm e m) = 0
    rw [← matrix_linear_eq_zero_lem_1390]
    exact core_arithmetic_eq_lem_15176.1 i0
  · intro F h_step_hyp_38258 h_eq_hyp_1120
    refine complex_analytic_eq_zero_of_mvpoly_poly_lem_24 hTm hinj (fun e => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ)) (fun e => (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg e))
      ?_ h_step_hyp_38258 h_eq_hyp_1120
    filter_upwards [h_eventually_hyp_80] with v core_arithmetic_eq_lem_15176
    intro i
    show MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v) (h_step_hyp_48394 i) = (MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    rw [hF.prop_fld_564, core_arithmetic_eq_lem_15176.2.2 i]
  · intro l
    rw [mvpoly_poly_iff_lem_82]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
      rw [← h_le_hyp_6660]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_eventually_hyp_80, deriv_card_coeff_prop_lem, ht.eventually h_step_hyp_16682] with v core_arithmetic_eq_lem_15176 hz hA
    have hR := hM.abs_iff_lem_184 m _ _ (hA core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_eq_hyp_1120
    have h0 : MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ 0)) F = 0 := (mvpoly_poly_iff_lem_82.1 h_eq_hyp_1120).self_of_nhds
    rw [h_le_hyp_6660, hF.prop_fld_654 m x hx] at h0
    exact h0

end frame

theorem complex_analytic_eq_lem_288 : IsMvpolyPolySubmoduleEqPred2 := by
  intro val_fld_2790 M T S g Λ Pm MatrixLinearNs718 k h_step_hyp_48394 hT h_step_hyp_52782 hF hLc S' hS' val_fld_6034 h_step_hyp_10822
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  have h_eventually_hyp_34 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j : M.ι, j ∉ ConvexMeasureNs1902 → ((Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := val_fld_6034
  obtain ⟨m, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := ((val_fld_2790 M T S g Λ Pm MatrixLinearNs718 hF).and (h_step_hyp_52782.and (h_eventually_hyp_34.and
    (h_step_hyp_10822.and (hcard.and (cont_eventually_lem hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_eq_hyp_4190 := hS' m hx'
  unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_eq_hyp_4190
  obtain ⟨y, hyA, hy0, h_step_hyp_37684, h_eventually_hyp_136⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) with hc
  have hcx : c = matrixLinearDef_836 (g m x) := by rw [hc, hF.prop_fld_654 m x hx]
  have h_eventually_hyp_54 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ ConvexMeasureNs1902, MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e = c e := by
    filter_upwards [h_eventually_hyp_136] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.prop_fld_564, hF.prop_fld_564]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_step_hyp_1538 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ ConvexMeasureNs1902
    · exact h_eventually_hyp_54.mono fun u hu => hu e he
    · obtain ⟨h_ne_zero_hyp_400, hlc⟩ := h3 e he
      have h_eq_hyp_2628 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_step_hyp_55996
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_eq_hyp_2628
        rw [← hcx, ← mvpoly_poly_coeff_eq_lem_142, ← h_step_hyp_55996, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e) 0 := by
        have : (fun u => MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e) =
            fun u => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (MatrixLinearNs718.eg e) :=
          funext fun u => hF.prop_fld_564 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_eventually_hyp_136, h_eventually_hyp_54] with u hu matrix_eq_zero_lem_168
        obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
        have h0 : MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (y u)) (Pm e m) = 0 := by
          rw [← matrix_linear_eq_zero_lem_1390]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_step_hyp_55996, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvpoly_poly_eq_lem_470
        intro i hi
        rcases Finset.mem_insert.1 (h_ne_zero_hyp_400 hi) with h | h
        · subst h
          simp
        · by_cases h_eq_hyp_2712 : i = e
          · subst h_eq_hyp_2712
            simp
          · simp only [if_neg h_eq_hyp_2712, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (matrix_eq_zero_lem_168 i h).symm
      have := complex_analytic_eventually_of_cont_lem_2 hφc (Polynomial.finite_setOfPred_isRoot hQ) witt_subspace_prop_of_mvpoly_poly_lem_138
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have matrix_linear_mem_lem_2216 : ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) = MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_step_hyp_1538] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact h_eventually_hyp_136.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_step_hyp_19990 := core_arithmetic_eq_lem_23628 x hx y hyc hy0 ((h_eventually_hyp_136.and (matrix_linear_mem_lem_2216.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.prop_fld_1870 m x hx]⟩)
    apply h_step_hyp_37684
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => MatrixLinearNs718.emb m x) h_step_hyp_19990]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, matrix_linear_mem_lem_2216.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem complex_analytic_eq_lem_490 : IsMvpolyPolyCardExistsPred8 := by
  intro h_step_hyp_47394 M T S g k ConvexMeasureNs1902 hT h_step_hyp_52782 val_fld_6034 h_step_hyp_25732 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_step_hyp_25732
  let IsMvpolyPolyDerivExistsPred14 : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j ConvexMeasureNs1902 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) G = 0
  let MatrixLinearNs556 : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 j m G then h.2.choose else 0
  have h_measurable_hyp_90 : ∀ j, j ∉ ConvexMeasureNs1902 → ∀ᶠ m in PolynomialRingsNs2228, IsMvpolyPolyDerivExistsPred14 j m (MatrixLinearNs556 j m) := by
    intro j hj
    have matrix_eq_zero_lem_168 : IsMvpolyPolyTotDegEventuallyPred2 δ S g (insert j ConvexMeasureNs1902) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine matrix_eq_zero_lem_168.mono fun m hm => ?_
    have hh : j ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 j m G := ⟨hj, hm⟩
    simp only [MatrixLinearNs556, dif_pos hh]
    exact hh.2.choose_spec
  have IsPolyCoeffNatDegLePred6 : ∀ e m, (MatrixLinearNs556 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 e m G
    · simp only [MatrixLinearNs556, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [MatrixLinearNs556, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → CoreArithmeticStruct102 (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ ConvexMeasureNs1902 →
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ ConvexMeasureNs1902 ∧
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) = 0
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ ConvexMeasureNs1902 → MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_step_hyp_29132, hF⟩ := h_step_hyp_47394 (X M.K 0) T hT.1 S (Option M.ι) F val_fld_6034 hcov
  refine ⟨S', hsub, h_step_hyp_29132, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨MatrixLinearNs556, δ, hδ, IsPolyCoeffNatDegLePred6, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ ConvexMeasureNs1902
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 e m G) := fun h => h.1 he
        simp only [MatrixLinearNs556, dif_neg hh, map_zero]
      · exact (h_measurable_hyp_90 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_measurable_hyp_90 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exfalso
      have h_step_hyp_31142 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_step_hyp_31142] at h_step_hyp_29132
      exact core_arithmetic_eq_of_tendsto_lem_8 T hT.1 h_step_hyp_29132
    · refine ⟨δ, (h_measurable_hyp_90 j hj).mono fun m hm => ?_⟩
      refine ⟨mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m), complex_analytic_ne_zero_of_mvpoly_poly_lem_2 j hm.1, ?_, (tot_deg_le_of_mvpoly_poly_lem_322 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := complex_analytic_subset_of_mvpoly_poly_lem j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem complex_analytic_eq_lem_570 : IsMvpolyPolySubmoduleLePred := by
  intro hC val_fld_2790 h_step_hyp_47394 M T S g Λ Pm MatrixLinearNs718 k h_step_hyp_48394 δ hM hk hinj hT h_step_hyp_52782 hF hLc hδ IsPolyCoeffNatDegLePred6 S' hS' val_fld_6034 h_step_hyp_10822
  classical
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  have h_eventually_hyp_34 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j : M.ι, j ∉ ConvexMeasureNs1902 → ((Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.prop_fld_524
  have hz' : ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin M.K → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x :=
    hz.mono fun m hm => by
      obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, h1, -⟩ := hm
      exact ⟨h_step_hyp_4124, abelianHeightsDef_72, h1⟩
  let h_step_hyp_10594 : ℕ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ → (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ := fun m x' =>
    if h : TensorLiouvilleNs66.GL.IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394) m x' then h.choose else fun _ => x'
  let pc : ℕ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (h_step_hyp_10594 m x' v)) 0
  have h_step_hyp_16078 : ArtinGaloisNs1778 (MatrixLinearNs718.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have matrix_linear_exists_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.pull S S' m,
      (pc m (MatrixLinearNs718.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (MatrixLinearNs718.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ ConvexMeasureNs1902 → F ∈ pc m (MatrixLinearNs718.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (MatrixLinearNs718.emb m x)) ∧
      (∀ F ∈ pc m (MatrixLinearNs718.emb m x), MvPolynomial.eval (matrixLinearDef_836 (g m x)) F = 0) := by
    filter_upwards [val_fld_2790 M T S g Λ Pm MatrixLinearNs718 hF, h_step_hyp_52782, h_eventually_hyp_34, h_step_hyp_10822, hF.encode, hz'] with m h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    intro x hx
    obtain ⟨hxS, h_eq_hyp_450⟩ := Finset.mem_filter.1 hx
    have val_fld_3886 : TensorLiouvilleNs66.GL.IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394) m (MatrixLinearNs718.emb m x) := h4 _ h_eq_hyp_450
    have hΘ : h_step_hyp_10594 m (MatrixLinearNs718.emb m x) = val_fld_3886.choose := by simp only [h_step_hyp_10594, dif_pos val_fld_3886]
    have hs := val_fld_3886.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_ne_zero_hyp_1368, h_step_hyp_28428⟩ := hs
    have h_eventually_hyp_84 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v) = 0) ∧
        MatrixLinearNs718.h m (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
        ∀ i, (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i :=
      h_step_hyp_28428.mono fun v core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun i => by
        have := congrFun core_arithmetic_eq_lem_15176.2.2 i
        simpa using this⟩
    have h_step_hyp_47970 : ∀ j, j ∉ ConvexMeasureNs1902 → (Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have deriv_card_coeff_prop_lem := complex_analytic_prop_of_inj_lem_2 hF m x hxS k h_step_hyp_48394 hinj (h_step_hyp_10594 m (MatrixLinearNs718.emb m x)) hA h_ne_zero_hyp_1368 h_eventually_hyp_84 h_step_hyp_47970 core_arithmetic_eq_lem_23628
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact complex_analytic_prop_of_inj_lem_4 hM hF m x hxS k h_step_hyp_48394 hinj hTm (h_step_hyp_10594 m (MatrixLinearNs718.emb m x)) hA h_ne_zero_hyp_1368 h_eventually_hyp_84 deriv_card_coeff_prop_lem
      (h5 _ hx')
  have hne' : ∀ᶠ m in PolynomialRingsNs2228, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := val_fld_6034
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (MatrixLinearNs718.pull S S' m).image fun x => pc m (MatrixLinearNs718.emb m x)
  have hcard : ∀ᶠ m in PolynomialRingsNs2228, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [matrix_linear_exists_lem_288, h_eventually_hyp_34, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_eq_hyp_4190 := hS' m hx'
    unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
    obtain ⟨x0, h_step_hyp_17540, -⟩ := Finset.mem_image.1 h_eq_hyp_4190
    refine card_le_of_mvpoly_poly_lem_44 hC ConvexMeasureNs1902 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, IsPolyCoeffNatDegLePred6 j m⟩
      intro h0
      have h_deriv_hyp_28 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_step_hyp_17540
      rw [h_deriv_hyp_28]
      simp [mvpolyPolySuppDef_66]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_step_hyp_38258 h_eq_hyp_1120 => hp3 F h_step_hyp_38258 h_eq_hyp_1120⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (MatrixLinearNs718.emb m x))) K
  let MatrixLinearNs1762 : Fin (K + 1) → CoreArithmeticStruct102 (X M.K 0) := fun i m =>
    (MatrixLinearNs718.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.pull S S' m, ∃ i, x ∈ MatrixLinearNs1762 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_step_hyp_8516 : ContainsSpecialLinear T (MatrixLinearNs718.pull S S') := by
    obtain ⟨η, hη, hc⟩ := val_fld_6034
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (MatrixLinearNs718.pull S S' m).image (MatrixLinearNs718.emb m) := by
      intro x' hx'
      have h_eq_hyp_4190 := hS' m hx'
      unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_eq_hyp_4190
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_step_hyp_39130, hFi⟩ :=
    h_step_hyp_47394 (X M.K 0) T hT.1 (MatrixLinearNs718.pull S S') (Fin (K + 1)) MatrixLinearNs1762 h_step_hyp_8516 hcov
  have h_eventually_hyp_50 : ∀ᶠ m in PolynomialRingsNs2228, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_step_hyp_39130
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_step_hyp_39130, ?_, ?_⟩
  · filter_upwards [matrix_linear_exists_lem_288, h_step_hyp_52782, hcard, h_eventually_hyp_50] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_eq_hyp_3022 := hsub m hp0
    have hxS := h_step_hyp_16078 m hxP
    have h_eq_hyp_1990 := h_step_hyp_16078 m h_eq_hyp_3022
    have h_step_hyp_62116 : pc m (MatrixLinearNs718.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (MatrixLinearNs718.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_eq_hyp_3022)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_step_hyp_62116), min_eq_left (hlt _ hm0)] at c1 c2
    have h_step_hyp_50286 : pc m (MatrixLinearNs718.emb m x) = pc m (MatrixLinearNs718.emb m (p0 m)) :=
      (List.idxOf_inj h_step_hyp_62116).1 (c1.trans c2.symm)
    obtain ⟨h_step_hyp_22106, -⟩ := hR _ h_eq_hyp_1990
    obtain ⟨h_step_hyp_55412, h_step_hyp_53902⟩ := hR x hxS
    refine ⟨?_, h_step_hyp_53902⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_step_hyp_55412 h_step_hyp_22106 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_step_hyp_50286] at hmem
    exact (hm _ h_eq_hyp_3022).2.2.2.2 _ hmem
  · filter_upwards [h_eventually_hyp_50] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem complex_analytic_prop_of_mvpoly_poly_lem_20 {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {MatrixLinearNs718 : MatrixLinearNs70 M}
    (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) (hF : MvpolyPolyStruct326 MatrixLinearNs718 T S g Λ Pm) (S' : ArtinGaloisNs56 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ)
    (polynomial_rings_eq_lem_148 : ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin MatrixLinearNs718.PolynomialRingsNs1072 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    IsMatrixLinearEventuallyPred24 (MatrixLinearNs718.pull S S') g := by
  filter_upwards [polynomial_rings_eq_lem_148 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ := hm
  have h_prime_mem_hyp_6 : 0 < T m := by linarith
  have key : ∀ x ∈ MatrixLinearNs718.pull S S' m, ∀ x' ∈ MatrixLinearNs718.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := matrix_linear_iff_lem_908.mp hx
    obtain ⟨h_eq_hyp_8490, h2'⟩ := matrix_linear_iff_lem_908.mp hx'
    funext e
    have e1 := complex_analytic_eq_lem_658 hF h1 e
    have e2 := complex_analytic_eq_lem_658 hF h_eq_hyp_8490 e
    have mvpoly_poly_eq_lem_1986 := (norm_le_pi_norm _ (MatrixLinearNs718.eg e)).trans (matrix_linear_exists_lem_1318 _ h2)
    have polynomial_rings_eq_lem_4406 := (norm_le_pi_norm _ (MatrixLinearNs718.eg e)).trans (matrix_linear_exists_lem_1318 _ h2')
    have matrix_linear_eq_lem_9940 : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((MatrixLinearNs718.emb m x).1 - t0) (MatrixLinearNs718.eg e) - ((MatrixLinearNs718.emb m x').1 - t0) (MatrixLinearNs718.eg e)) := by
      simp only [matrixLinearDef_836] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have matrix_linear_eq_lem_662 : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg h_prime_mem_hyp_6.le, Real.rpow_two, sq]
    have polynomial_rings_eq_lem_3516 : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [matrix_linear_eq_lem_9940, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_prime_mem_hyp_6]
      have := (norm_sub_le _ _).trans (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)
      rw [matrix_linear_eq_lem_662] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this h_prime_mem_hyp_6.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one h_prime_mem_hyp_6]; linarith
    rw [Complex.norm_intCast] at polynomial_rings_eq_lem_3516
    have polynomial_rings_exists_lem_690 : |g m x e - g m x' e| < 1 := by exact_mod_cast polynomial_rings_eq_lem_3516
    have := Int.abs_lt_one_iff.mp polynomial_rings_exists_lem_690
    omega
  by_cases hn : (MatrixLinearNs718.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def IsCardExistsPred136 (M : ArtinGaloisNs80) (T : ℕ → ℝ) : Prop :=
  ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → IsMatrixLinearEventuallyPred24 S g → False

theorem sum_le_lem_4 (M : ArtinGaloisNs80) (T : ℕ → ℝ) (hM : MvpolyPolyMvpolyStruct12 M) (fr : IsMvpolyPolyTotDegExistsPred28 M T) (kill : IsCardExistsPred136 M T)
    (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (ConvexMeasureNs1902 : Finset M.ι) (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) (hR : CoreArithmeticNs872 M S g)
    (hB : ContainsSpecialLinear T S) (hK : IsMvpolyPolyCardExistsPred52 S g ConvexMeasureNs1902.card) :
    ∃ S' : ArtinGaloisNs56 M.K 0, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ IsMatrixLinearExistsPred324 S' g ConvexMeasureNs1902 := by
  classical
  have pf := TensorLiouvilleNs66.F.TensorLiouvilleNs196.tensor_liouville_eq_lem_214
  obtain ⟨S1, hs1, hB1, hc1⟩ := complex_analytic_eq_lem_490 pf M T S g ConvexMeasureNs1902.card ConvexMeasureNs1902 hT hR hB hK rfl
  have hR1 : CoreArithmeticNs872 M S1 g := core_arithmetic_prop_lem_3008 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, IsPolyCoeffNatDegLePred6, h_mem_hyp_1406, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨PolynomialRingsNs136, h_le_hyp_1842, val_fld_3474, h_le_hyp_9894⟩ := TensorLiouvilleNs66.GL.MatrixLinearNs2594.matrix_linear_eq_lem_11116 M.K T S1 hB1
  have h_step_hyp_53540 : CoreArithmeticNs872 M PolynomialRingsNs136 g := core_arithmetic_prop_lem_3008 hR1 h_le_hyp_1842
  obtain ⟨ArtinGaloisNs2390, MatrixLinearNs718, h_lt_hyp_2168, h_eq_hyp_5020, hF⟩ := fr PolynomialRingsNs136 g hT h_step_hyp_53540 val_fld_3474 h_le_hyp_9894 Pm δ IsPolyCoeffNatDegLePred6
    (fun e => core_arithmetic_prop_lem_3008 (h_mem_hyp_1406 e) h_le_hyp_1842)
  have h_eq_hyp_5282 : CoreArithmeticNs872 M ArtinGaloisNs2390 g := core_arithmetic_prop_lem_3008 h_step_hyp_53540 h_lt_hyp_2168
  have h_step_hyp_63122 : ArtinGaloisNs1778 ArtinGaloisNs2390 S1 := polynomial_rings_prop_lem_868 h_lt_hyp_2168 h_le_hyp_1842
  have h_step_hyp_51898 : ArtinGaloisNs1778 ArtinGaloisNs2390 S := polynomial_rings_prop_lem_868 h_step_hyp_63122 hs1
  let h_step_hyp_48394 : Fin ConvexMeasureNs1902.card → M.ι := fun i => ((ConvexMeasureNs1902.equivFin.symm i : ConvexMeasureNs1902) : M.ι)
  have hJi : Function.Injective h_step_hyp_48394 := Subtype.val_injective.comp ConvexMeasureNs1902.equivFin.symm.injective
  have h_step_hyp_37242 : Finset.univ.image h_step_hyp_48394 = ConvexMeasureNs1902 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (ConvexMeasureNs1902.equivFin.symm i).2
    · intro he
      exact ⟨ConvexMeasureNs1902.equivFin ⟨e, he⟩, by simp [h_step_hyp_48394]⟩
  have h_step_hyp_62620 : IsMvpolyPolyPropPred118 ArtinGaloisNs2390 g Pm (Finset.univ.image h_step_hyp_48394) := by
    rw [h_step_hyp_37242]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_280 hlc h_step_hyp_63122
  obtain ⟨h_ne_zero_hyp_872, hInt, analyticMatrixDef⟩ := complex_analytic_eq_lem_198 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF
  obtain ⟨S', hs', hB', hex⟩ := TensorLiouvilleNs66.CoreArithmeticNs116.core_arithmetic_eq_lem_13946 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ MatrixLinearNs718.sum_le_lem_288 MatrixLinearNs718.val_fld_2394 ConvexMeasureNs1902.card T hT.1
    (MatrixLinearNs718.CombinatoricsGraphNs800 ArtinGaloisNs2390) (h_ne_zero_hyp_872 h_eq_hyp_5020)
    hF.base MatrixLinearNs718.f hF.prop_fld_596 hF.prop_fld_484 MatrixLinearNs718.h hF.prop_fld_2002 (MatrixLinearNs718.eg ∘ h_step_hyp_48394) (hF.inj_fld.comp hJi)
    (hInt ConvexMeasureNs1902.card h_step_hyp_48394)
  obtain ⟨hps, h_step_hyp_24618⟩ := analyticMatrixDef S' hs' hB'
  have hpS : ArtinGaloisNs1778 (MatrixLinearNs718.pull ArtinGaloisNs2390 S') S := polynomial_rings_prop_lem_868 hps h_step_hyp_51898
  rcases hex with hw | ⟨schemes_curves_mem_lem_272, hrel⟩ | ⟨-, -, polynomial_rings_eq_lem_148⟩ | h4 | ⟨schemes_curves_mem_lem_272, h5⟩
  · obtain ⟨v, h_eq_hyp_8526, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_1000 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF S' hs' hw
    rw [h_le_hyp_9894 _ (polynomial_rings_prop_lem_868 hps h_lt_hyp_2168) h_step_hyp_24618] at core_arithmetic_eq_lem_15176
    exact (h_eq_hyp_8526 core_arithmetic_eq_lem_15176).elim
  · refine ⟨MatrixLinearNs718.pull ArtinGaloisNs2390 S', hpS, h_step_hyp_24618, ?_⟩
    have h2 := complex_analytic_eq_lem_94 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF ConvexMeasureNs1902.card h_step_hyp_48394 hJi S' hs' hrel
    rwa [h_step_hyp_37242] at h2
  · exact (kill _ g (core_arithmetic_prop_lem_3008 hR hpS) h_step_hyp_24618 (complex_analytic_prop_of_mvpoly_poly_lem_20 hT hF S' polynomial_rings_eq_lem_148)).elim
  · exact (complex_analytic_eq_lem_288 complex_analytic_eq_lem_264 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 ConvexMeasureNs1902.card h_step_hyp_48394 hT h_eq_hyp_5282 hF h_step_hyp_62620 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, h_le_hyp_15102, hR'', hC''⟩ := complex_analytic_eq_lem_570 TensorLiouvilleNs66.B.ConvexMeasureNs28.combinatorics_graph_eq_lem_2632 complex_analytic_eq_lem_264 pf M T ArtinGaloisNs2390
      g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 ConvexMeasureNs1902.card h_step_hyp_48394 δ hM schemes_curves_mem_lem_272 hJi hT h_eq_hyp_5282 hF h_step_hyp_62620 hδ IsPolyCoeffNatDegLePred6 S' hs' hB' h5
    exact (kill S'' g' hR'' h_le_hyp_15102 hC'').elim

theorem finrank_exists_of_card_abs_lem (M : ArtinGaloisNs80) (T : ℕ → ℝ) (hM : MvpolyPolyMvpolyStruct12 M) (fr : IsMvpolyPolyTotDegExistsPred28 M T) (kill : IsCardExistsPred136 M T)
    (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M) (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) (hR : CoreArithmeticNs872 M S g) (hB : ContainsSpecialLinear T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : ArtinGaloisNs56 M.K 0), CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := sum_le_lem_4 M T hM fr kill S g ∅ hT hR hB hK
      exact polynomial_rings_not_lem_38 hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : ArtinGaloisNs56 M.K 0) (δ : ℕ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, IsMvpolyPolyTotDegEventuallyPred2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, core_arithmetic_eq_lem_5312 S, hB, le_rfl, by simp⟩
        · intro J h_step_hyp_55064 _ ih2 hc
          obtain ⟨S1, h_step_hyp_59176, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨CoreArithmeticNs2740, det_eq_lem_132, val_fld_2436, abelianHeightsDef_210, hrel⟩ := sum_le_lem_4 M T hM fr kill S1 g J hT (core_arithmetic_prop_lem_3008 hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J h_step_hyp_55064)]; exact polynomial_rings_prop_lem_366 hK hs1)
          refine ⟨CoreArithmeticNs2740, max h_step_hyp_59176 abelianHeightsDef_210, polynomial_rings_prop_lem_868 det_eq_lem_132 hs1, val_fld_2436, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact polynomial_rings_prop_lem_1194 hrel (le_max_right _ _)
          · exact polynomial_rings_prop_lem_1194 (polynomial_rings_prop_lem_28 (hr1 J' hJ') det_eq_lem_132) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J matrix_eq_zero_lem_168 => (Finset.mem_powersetCard.mp matrix_eq_zero_lem_168).2)
      exact ih S' (core_arithmetic_prop_lem_3008 hR hs') hB'
        ⟨δ, hδ, fun J matrix_eq_zero_lem_168 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, matrix_eq_zero_lem_168⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (TensorLiouvilleNs66.MatrixLinearNs218.card_eq_lem_662 S g)

end

end MatrixLinearNs2372.Count2.D
