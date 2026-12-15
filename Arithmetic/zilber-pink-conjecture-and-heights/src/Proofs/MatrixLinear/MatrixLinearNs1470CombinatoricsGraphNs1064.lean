import Proofs.CoreArithmetic.MatrixLinearNs1470CoreArithmeticNs226

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs1470
open Matrix Complex CoreArithmeticNs192 Finset MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

open MatrixLinearNs2372 (toC IsMvpolyPolyMvpolyLePred2 matrixLinearDef_416 co matrixLinearDef_1386 IsPolynomialRingsExistsPred102 slice matrixDef_106 matrixDef_792)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def CombinatoricsGraphNs1064 (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem CombinatoricsGraphNs1064.const (A : Matrix κ μ ℂ) : CombinatoricsGraphNs1064 (fun _ => A) x := fun _ _ => analyticAt_const
theorem CombinatoricsGraphNs1064.add {f f' : E → Matrix κ μ ℂ} (h : CombinatoricsGraphNs1064 f x) (h' : CombinatoricsGraphNs1064 f' x) : CombinatoricsGraphNs1064 (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem CombinatoricsGraphNs1064.core_arithmetic_prop_lem_12 {f f' : E → Matrix κ μ ℂ} (h : CombinatoricsGraphNs1064 f x) (h' : CombinatoricsGraphNs1064 f' x) : CombinatoricsGraphNs1064 (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem CombinatoricsGraphNs1064.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : CombinatoricsGraphNs1064 f x) : CombinatoricsGraphNs1064 (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem CombinatoricsGraphNs1064.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : CombinatoricsGraphNs1064 f x) (h' : CombinatoricsGraphNs1064 f' x) :
    CombinatoricsGraphNs1064 (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : CombinatoricsGraphNs1064 (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem CombinatoricsGraphNs1064.coreArithmeticDef_34 [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : CombinatoricsGraphNs1064 f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem CombinatoricsGraphNs1064.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : CombinatoricsGraphNs1064 f x) :
    CombinatoricsGraphNs1064 (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.coreArithmeticDef_34
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem CombinatoricsGraphNs1064.det (h : CombinatoricsGraphNs1064 f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem CombinatoricsGraphNs1064.core_arithmetic_eq_lem_90 (h : CombinatoricsGraphNs1064 f x) (d : (f x).det ≠ 0) : CombinatoricsGraphNs1064 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (CombinatoricsGraphNs1064.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem PolynomialRingsNs606 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) : matrixDef_724 L J₀ * (matrixDef_724 L J₀ * matrixDef_724 L J₀) = -matrixDef_724 L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [matrixDef_724, ← matrix_eq_lem_346]
  exact this

theorem MatrixLinearStruct10 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) : ∃ (B : Matrix (Fin n) (Fin (matrixLinearDef_510 L J₀)) ℂ) (C : Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, matrixDef_724 L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((matrixDef_724 L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ matrixDef_724 L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((matrixDef_724 L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [matrixDef_724, ← matrix_eq_lem_346]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have core_arithmetic_le_lem_4728 : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have core_arithmetic_le_lem_2850 : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have ideal_norm_ideal_iff_lem : ∀ y : Fin n → ℝ, (matrixDef_724 L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [matrixDef_724, ← matrix_eq_lem_346]; simp [mulVec, dotProduct]
    refine ⟨⟨matrixDef_724 L J₀ *ᵥ matrixDef_724 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • matrixDef_724 L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        PolynomialRingsNs606 h, neg_mulVec]
    · show ((matrixDef_724 L J₀ *ᵥ matrixDef_724 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • matrixDef_724 L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [ideal_norm_ideal_iff_lem, ideal_norm_ideal_iff_lem]
      simp)
  have d : Module.finrank ℂ F = matrixLinearDef_510 L J₀ := by
    rw [matrixLinearDef_510, Matrix.rank, ← core_arithmetic_le_lem_2850, LinearMap.finrank_range_of_inj core_arithmetic_le_lem_4728, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem matrix_eq_lem_776 {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem matrixLinearDef_1116 (pt : IsPolynomialRingsExistsPred100) (combinatorics_graph_eq_lem_462 : IsMatrixLinearExistsPred158) : MvpolyPolyCoeffStruct60 := by
  intro g n m L J₀ c h
  obtain ⟨B, C, IsCoreArithmeticLtPred24, hB⟩ := MatrixLinearStruct10 h
  have e0 : matrixDef_724 L J₀ * B = I • B := matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (contDef_18 ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (lin_indep_inj_eq_lem_4 c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ArtinGaloisNs1088 g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.complexAnalyticDef_2 c.τ₀, contDef_18 ℂ c (ζ s) = IsMvpolyPolyMvpolyLePred2 c.τ₀ s ∧
      matrixDef_724 L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (matrixDef_792 (IsPolynomialRingsExistsPred102 c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (matrixDef_106 (IsPolynomialRingsExistsPred102 c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (IsMvpolyPolyMvpolyLePred2 c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have abs_exists_lem_12 : matrix_linear_mem_lem_2370 L ℂ * matrixDef_724 L J₀ = -((matrixDef_724 L J₀)ᵀ * matrix_linear_mem_lem_2370 L ℂ) := eq_neg_of_add_eq_zero_right (matrix_eq_zero_lem_202 _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ matrixDef_478 L ℂ ∘ₗ ζ).domRestrict (slice c.complexAnalyticDef_2 c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ matrixDef_724 L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, abs_exists_lem_12, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (matrixDef_724 L J₀ *ᵥ matrixDef_724 L J₀ *ᵥ v + I • matrixDef_724 L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            PolynomialRingsNs606 h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have matrix_linear_mem_lem_1776 := a (B *ᵥ w)
        rw [matrix_eq_lem_1910, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (matrix_eq_zero_lem_202 (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_eq_lem_1910, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at matrix_linear_mem_lem_1776
        linear_combination (-I / 2) * matrix_linear_mem_lem_1776 - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ matrix_linear_mem_lem_2370 L ℂ *ᵥ v) * I_sq
      have matrix_linear_ne_zero_lem_38 : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [matrix_linear_ne_zero_lem_38, map_zero] at r
      exact Subtype.ext (((MatrixLinearNs2372.core_arithmetic_eq_lem_2146 g _ c.mem).2.1 0 (zero_mem _) (by simp [PolynomialRingsNs660])).unique
        ⟨(split c s.2).1, by rw [matrixLinearDef_416, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2]⟩))
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, -⟩ := MatrixLinearNs2372.matrix_linear_eq_lem_1422 g _ c.mem
  let U : MatrixLinearNs718 L J₀ → Matrix (Fin (matrixLinearDef_510 L J₀)) (Fin (matrixLinearDef_510 L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (matrixDef_724 L J₀ * matrixDef_724 L J₀ + I • matrixDef_724 L J₀)) * of F
  let S : MatrixLinearNs718 L J₀ → ArtinGaloisNs1088 g := fun F => ((slice c.complexAnalyticDef_2 c.τ₀).subtype ∘ₗ μ) ((1 + matrixDef_724 L J₀ * matrixDef_724 L J₀) * of F * (U F)⁻¹)
  have matrix_linear_eq_lem_4104 : coreArithmeticDef_782 L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [core_arithmetic_le_lem_1308, map_zero, coreArithmeticDef_782, matrix_linear_eq_lem_13338, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.ArtinGaloisNs2824 τ x → IsFrame L J₀ x (coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * matrix_linear_mem_lem_2370 L ℂ * (coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) * B) = Bᴴ * matrix_linear_mem_lem_2370 L ℂ * B ∧ ∀ F, IsFrame L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := artin_galois_eq_lem_7100 o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨core_arithmetic_le_lem_4728, hc⟩ := hc _ r
    have mu : ((slice c.complexAnalyticDef_2 c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : matrixDef_724 L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * matrixDef_724 L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← matrix_linear_eq_lem_4996, z, matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, map_neg, map_smul]
    have ex : coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [coreArithmeticDef_782, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : matrixDef_724 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : matrixDef_724 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize coreArithmeticDef_782 L (-ζ (co c.τ₀ τ)) = X' at core_arithmetic_le_lem_4728
    generalize coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) = X at core_arithmetic_le_lem_4728 hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (matrixDef_724 L J₀ * matrixDef_724 L J₀ + I • matrixDef_724 L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + matrixDef_724 L J₀ * matrixDef_724 L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have matrixLinearDef_962 : Bᴴ * matrix_linear_mem_lem_2370 L ℂ * matrixDef_724 L J₀ = I • (Bᴴ * matrix_linear_mem_lem_2370 L ℂ) := by
      rw [Matrix.mul_assoc, abs_exists_lem_12, Matrix.mul_neg, ← Matrix.mul_assoc, show (matrixDef_724 L J₀)ᵀ = (matrixDef_724 L J₀)ᴴ by
        rw [matrixDef_724, ← matrix_eq_lem_346]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => inj_eq_lem_454 c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact matrix_eq_lem_776 fun v => by
        rw [matrix_eq_lem_346, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 core_arithmetic_le_lem_4728, Matrix.one_mul, IsCoreArithmeticLtPred24, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * matrix_linear_mem_lem_2370 L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * matrix_linear_mem_lem_2370 L ℂ = K at matrixLinearDef_962
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, matrixLinearDef_962,
        Matrix.smul_mul I K, matrixLinearDef_962, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have matrixDef_400 : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := matrix_eq_lem_776 fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [matrixDef_400, mulVec_mulVec, matrixDef_724, ← matrix_eq_lem_346, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, IsCoreArithmeticLtPred24, one_mulVec, u, matrixDef_400]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, IsCoreArithmeticLtPred24, Matrix.one_mul]
    have linear_recurrence_eq_lem_228 : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := witt_subspace_prop_lem_2 f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ linear_recurrence_eq_lem_228, f2.symm ▸ f1⟩
    show ((slice c.complexAnalyticDef_2 c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ linear_recurrence_eq_lem_228.isUnit]
  have core_arithmetic_ne_zero_lem_572 : ∀ F, CombinatoricsGraphNs1064 U F := fun F => (CombinatoricsGraphNs1064.const _).mul (CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 F)
  refine ⟨fun τ => (coreArithmeticDef_782 L (ζ (co c.τ₀ τ)) * B :), fun F => matrixLinearDef_1386 c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (core_arithmetic_ne_zero_lem_572 F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - IsPolynomialRingsExistsPred102 c.τ₀).det ≠ 0 := fun e => (sqrtNormIntegralDef _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := CombinatoricsGraphNs1064.matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixDef_478 L ℂ ∘ₗ ζ) (((((CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 τ).core_arithmetic_prop_lem_12 (CombinatoricsGraphNs1064.const _)).core_arithmetic_eq_lem_90 d)).core_arithmetic_prop_lem_12 (CombinatoricsGraphNs1064.const (c.τ₀ - IsPolynomialRingsExistsPred102 c.τ₀)⁻¹))
    exact (((((CombinatoricsGraphNs1064.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (CombinatoricsGraphNs1064.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := combinatorics_graph_eq_lem_462 g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : CombinatoricsGraphNs1064 S F := CombinatoricsGraphNs1064.matrix_linear_prop_of_mvpoly_poly_lem_16 _ (((CombinatoricsGraphNs1064.const _).mul (CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 F)).mul ((core_arithmetic_ne_zero_lem_572 F).core_arithmetic_eq_lem_90 e2))
    exact ((CombinatoricsGraphNs1064.const (IsPolynomialRingsExistsPred102 c.τ₀)).add (((CombinatoricsGraphNs1064.const _).add a).core_arithmetic_eq_lem_90
      (by rw [e1]; exact (sqrtNormIntegralDef _ (l1 _ o.1.1).1).2.2))).coreArithmeticDef_34.analyticWithinAt
  · show (coreArithmeticDef_782 L _ * B)ᴴ * _ * (coreArithmeticDef_782 L _ * B) = (coreArithmeticDef_782 L _ * B)ᴴ * _ * (coreArithmeticDef_782 L _ * B)
    rw [matrix_linear_eq_lem_4104]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (matrixLinearDef_1386 c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, matrix_linear_eq_lem_9940, rfl⟩

end MatrixLinearNs642.MatrixLinearNs1470
