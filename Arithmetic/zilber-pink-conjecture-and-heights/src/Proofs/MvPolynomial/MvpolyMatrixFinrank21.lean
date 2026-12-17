import Proofs.Polynomial.PolyMatrixDet100

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open scoped Classical

def normDef_20 : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def expLogDef_13 : Prop := auxDef_3007 fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, aux_sym_6166 D (D.aux_sym_5807 3) k₀ u₀ ∧ (∀ y ∈ D.X, aux_sym_2804 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, AuxNs5727 D Γ Y → aux_sym_10258 D B (t i) l → aux_sym_4509 D Γ l k f → (∃ C', ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (aux_sym_2804 D k f '' aux_sym_4831 D (aux_sym_1372 l)) C → ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * aux_sym_2804 D (k₀ + k) (u₀ * f) y)
def mvpolyFinrankSubmoduleDef_3 : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def auxDef_4043 : Prop := ∀ D₀ D ι N X, auxDef_194 D₀ → auxDef_194 D → aux_sym_8415 D₀ D ι N X → (∀ h_step_36316 ∈ auxDef_2239 D₀, ∃ ω ∈ auxDef_2239 D, ι * h_step_36316 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → aux_sym_5046 D.n ℝ) (P : Fin d → aux_sym_5046 D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * aux_sym_4062 ι = P v ∧ ε v * aux_sym_4062 ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * aux_sym_4062 ι)ᵀ * aux_sym_9261 D.L ℝ * aux_sym_4062 ι = (P v)ᵀ * aux_sym_9261 D₀.L ℝ
def auxDef_11780 : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ), auxDef_194 D₀ → auxDef_194 D → aux_sym_8415 D₀ D ι N X →
  (∀ i, ∀ ω ∈ auxDef_2239 D₀, ω * t₀ i = t₀ i * ω) → ∃ t, aux_sym_2678 D ι t₀ t
def submoduleDef_12 : Prop := auxDef_3007 fun c D X y t => aux_sym_6058 D ∧ AuxNs5263 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0) ∧
  ∀ i, D.AuxNs199 D (t i) ∧ t i * t i = 1 ∧ aux_sym_816 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aux_sym_816 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, aux_sym_10258 D B (t i) l → D.AuxNs199 D l ∧ l * l = 1 ∧ matrixDef_334 ((X + B + 2) ^ c) l
def auxDef_5151 : Prop := AuxNs1431 fun c D X => ∀ B α y T, D.AuxNs199 D α → matrixDef_334 B α → aux_sym_4497 D (aux_sym_1372 α) ∧ D.AuxNs199 D α⁻¹ ∧ matrixDef_334 ((X + B + 2) ^ c) α⁻¹ ∧
  (AuxNs5263 D T y → AuxNs5263 D ((X + B + T + 2) ^ c) (aux_sym_816 α y)) ∧ (aux_sym_5458 D T y → aux_sym_5458 D ((X + B + T + 2) ^ c) (aux_sym_816 α y)) ∧
    (B = 1 → matrixDef_334 1 α⁻¹ → (AuxNs5263 D T y → AuxNs5263 D T (aux_sym_816 α y)) ∧ (aux_sym_5458 D T y → aux_sym_5458 D T (aux_sym_816 α y)))
def auxDef_7921 : Prop := ∀ (D : AuxStruct54) Γ Y w (κ : Type) [Fintype κ] (z : aux_sym_3583 D.n ℝ → κ → ℂ), auxDef_194 D → AuxNs5727 D Γ Y → 0 < w →
  (∀ i, aux_sym_4509 D Γ 1 w (z · i)) → (∀ k f, D.AuxStruct153 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (aux_decl_190 D + 1) → κ, AuxNs292 D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, AuxNs5727 D Γ' Y' → aux_sym_4509 D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def matrixComplexNormDef_4 : Prop := ∀ (D : AuxStruct54) M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.AuxStruct153 M w (z · i)) →
  (∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (aux_decl_190 D + 1)) (Fin r) ℂ,
    AuxNs292 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end aux_sym_6671.aux_sym_6529
