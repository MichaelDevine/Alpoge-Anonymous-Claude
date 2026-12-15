import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

abbrev LinearRecurrenceNs94 := ℂ ≃+* ℂ
section
variable {F : AlgClosureLoc10} {σ τ ρ : LinearRecurrenceNs94} {a c : Type}
theorem matrix_eq_lem_1710 {A : Matrix a c ℂ} (h : IsMatrixMemPred6 F A) (e : CoreArithmeticNs3388 F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem matrix_linear_eq_lem_5766 : CoreArithmeticNs3388 F σ σ := fun _ _ => rfl
theorem matrix_linear_eq_lem_5786 (e : CoreArithmeticNs3388 F σ τ) : CoreArithmeticNs3388 F τ σ := fun z m => (e z m).symm
theorem matrix_linear_eq_lem_13402 (e : CoreArithmeticNs3388 F σ τ) (e' : CoreArithmeticNs3388 F τ ρ) : CoreArithmeticNs3388 F σ ρ := fun z m => (e z m).trans (e' z m)
theorem matrix_iff_lem_22 : CoreArithmeticNs3388 F (σ.trans τ.symm) (.refl ℂ) ↔ CoreArithmeticNs3388 F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem matrix_eq_lem_1686 {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : IsMatrixMemPred6 F A) (q : IsMatrixMemPred6 F B) : IsMatrixMemPred6 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem matrix_eq_lem_1418 (σ : LinearRecurrenceNs94) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem submodule_le_lem_138 (σ : LinearRecurrenceNs94) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem card_le_lem_176 (σ ρ : LinearRecurrenceNs94) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := submodule_le_lem_138 ρ (A.map σ)
theorem matrix_eq_lem_348 (σ : LinearRecurrenceNs94) (A : Matrix a c ℚ) : (polynomial_rings_eq_of_matrix_lem_166 A).map σ = polynomial_rings_eq_of_matrix_lem_166 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem artin_galois_iff_lem_156 {n : ℕ} {U : MatrixLinearNs1520 n} (σ : LinearRecurrenceNs94) {x : IsPolynomialRingsEqPred490 n ℂ} (m : x ∈ core_arithmetic_le_lem U) : σ ∘ x ∈ core_arithmetic_le_lem U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ core_arithmetic_le_lem U) ?_ (by simp [artin_galois_eq_zero_lem]) (fun x y _ _ p q => matrix_linear_eq_lem_172 σ x y ▸ add_mem p q)
    (fun t x _ p => submodule_mem_lem_406 σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]⟩
variable {l : ℕ} [Fact l.Prime] {v : CoreArithmeticNs226 l}
theorem matrix_linear_eq_lem_4502 : v.ArtinGaloisNs78 (.refl ℂ) := fun _ => rfl
theorem schemes_curves_eq_lem_1030 (h : v.ArtinGaloisNs78 ρ) : v.ArtinGaloisNs78 ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem schemes_curves_eq_lem_516 (h : v.ArtinGaloisNs78 ρ) (h' : v.ArtinGaloisNs78 τ) : v.ArtinGaloisNs78 (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem matrix_eq_lem_1950 (h : v.ArtinGaloisNs78 ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem matrix_iff_lem_174 (h : v.ArtinGaloisNs78 ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem matrix_iff_lem_136 (h : v.ArtinGaloisNs78 ρ) {r : ℝ} {y : a → ℂ} : ConvexMeasureSitesNs v.toVal r (ρ ∘ y) ↔ ConvexMeasureSitesNs v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem matrix_linear_iff_of_matrix_lem_40 (h : v.ArtinGaloisNs78 ρ) {r : ℝ} {A : Matrix a c ℂ} : MatrixLinearNs2280 v.toVal r (A.map ρ) ↔ MatrixLinearNs2280 v.toVal r A := forall_congr' fun _ => matrix_iff_lem_136 h
theorem matrix_iff_lem_16 {r : ℝ} {y : a → ℚ_[l]} : ConvexMeasureSitesNs v.toVal r (v.κ ∘ y) ↔ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem matrix_linear_iff_of_matrix_lem_42 {r : ℝ} {A : Matrix a c ℚ_[l]} : MatrixLinearNs2280 v.toVal r (A.map v.κ) ↔ MatrixLinearNs2280 (polynomialRingsDef_1212 l) r A := forall_congr' fun _ => matrix_iff_lem_16
theorem matrix_eq_lem_396 {n : ℕ} (g : MatrixLinearNs1452 n) : (convexMeasureDef_662 l g).1.map v.κ = polynomial_rings_eq_of_matrix_lem_166 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev ArtinGaloisNs2186 (v : CoreArithmeticNs226 l) (F : AlgClosureLoc10) (σ : LinearRecurrenceNs94) : Prop := ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ
theorem matrix_linear_iff_lem_28 (e : CoreArithmeticNs3388 F σ τ) : ArtinGaloisNs2186 v F σ ↔ ArtinGaloisNs2186 v F τ :=
  exists_congr fun _ => and_congr_right' ⟨matrix_linear_eq_lem_13402 (matrix_linear_eq_lem_5786 e), matrix_linear_eq_lem_13402 e⟩
theorem matrix_linear_iff_lem_1072 (h : v.ArtinGaloisNs78 ρ) : ArtinGaloisNs2186 v F (σ.trans ρ) ↔ ArtinGaloisNs2186 v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, schemes_curves_eq_lem_516 p (schemes_curves_eq_lem_1030 h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, schemes_curves_eq_lem_516 p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) {a : Type}
theorem combinatoricsGraphDef_306 (σ : LinearRecurrenceNs94) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← complexAnalyticDef_6, b.combinatoricsGraphDef_306.1]
theorem matrix_linear_eq_lem_534 (σ : LinearRecurrenceNs94) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← complexAnalyticDef_6, b.combinatoricsGraphDef_306.2.1]
theorem coreArithmeticDef_1900 (σ : LinearRecurrenceNs94) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← complexAnalyticDef_6, b.combinatoricsGraphDef_306.2.2.1]
theorem IsDerivExistsPred14 (σ : LinearRecurrenceNs94) : b.J.map σ * b.J'.map σ ∈ cen D₁.L ℂ := complexAnalyticDef_6 σ b.J b.J' ▸ polynomial_rings_eq_of_mvpoly_poly_lem_762 σ b.combinatoricsGraphDef_306.2.2.2.2.1
theorem matrix_linear_eq_zero_lem_1342 {σ τ : LinearRecurrenceNs94} (h : ¬ CoreArithmeticNs3388 F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← card_le_lem_176 τ σ, ← complexAnalyticDef_6, (b.rat.2.2.2.2.1 _).1 (mt matrix_iff_lem_22.1 h), matrix_abs_lt_lem_2]
theorem matrix_sum_mem_lem_14 : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [complexAnalyticDef_6] using b.rat.2.2.2.2.2
theorem matrix_sum_mem_lem_16 (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, matrix_sum_mem_lem_14, Matrix.one_mul]
theorem zmodZmodDef_68 (y : IsPolynomialRingsEqPred490 D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, matrix_sum_mem_lem_14, one_mulVec]
theorem matrix_linear_eq_of_matrix_lem_688 {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : LinearRecurrenceNs94, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [matrix_sum_mem_lem_16 b A, matrix_sum_mem_lem_16 b B]; simp only [h]
theorem matrix_linear_eq_lem_5444 {x y : IsPolynomialRingsEqPred490 D₁.n ℂ} (h : ∀ σ : LinearRecurrenceNs94, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [zmodZmodDef_68 b x, zmodZmodDef_68 b y]; simp only [h]
theorem matrix_linear_eq_lem_748 (σ : LinearRecurrenceNs94) (x : IsPolynomialRingsEqPred490 D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← matrix_eq_lem_1418 σ x, ← matrix_linear_eq_lem_120, ← val_eq_lem_8, ← val_eq_lem_8, ← complexAnalyticDef_6, ← complexAnalyticDef_6, b.combinatoricsGraphDef_306.2.2.2.2.2.2]
theorem val_mem_lem {A : CoreArithmeticNs1920 D₁.n ℂ} (σ : LinearRecurrenceNs94) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, combinatoricsGraphDef_306, coreArithmeticDef_1900]
theorem up {A : MatrixLinearNs1452 D₁.n} {A₀ : CoreArithmeticNs1920 D.n ℂ} (h : b.CoreArithmeticNs3786 A A₀) (σ : LinearRecurrenceNs94) : b.J'.map σ * polynomial_rings_eq_of_matrix_lem_166 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← matrix_eq_lem_348 σ, ← complexAnalyticDef_6, h.2, complexAnalyticDef_6]
section
variable (hε : ε ∈ cen D.L ℂ)
include hε
theorem hom (σ : LinearRecurrenceNs94) (y : IsPolynomialRingsEqPred490 D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (matrix_linear_eq_lem_748 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, cont_eq_lem_42 (IsDerivExistsPred14 b σ), ← Matrix.mul_assoc, combinatoricsGraphDef_306, coreArithmeticDef_1900] at this
  rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε, Matrix.mul_assoc, coreArithmeticDef_1900]
theorem hom' (σ : LinearRecurrenceNs94) (y : IsPolynomialRingsEqPred490 D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (matrix_linear_eq_lem_748 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, cont_eq_lem_42 (IsDerivExistsPred14 b σ), IsDerivExistsPred14 b σ y, Matrix.mul_assoc, combinatoricsGraphDef_306, matrix_linear_eq_lem_534] at this
  rw [this, ← polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε, ← Matrix.mul_assoc, matrix_linear_eq_lem_534]
theorem matrix_sum_mem_lem_20 : matrix_linear_mem_lem_2370 D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * b.J'.map σ := PureShimura.L.mvpoly_poly_coeff_eq_lem_76 fun x y => by
  rw [PureShimura.L.matrix_linear_eq_lem_12614, matrix_sum_mem_lem_16 b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura.L.matrix_linear_eq_lem_12614, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, combinatoricsGraphDef_306, ← polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε,
    ← cont_eq_lem_42 (polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε), mulVec_mulVec, coreArithmeticDef_1900]
theorem matrix_linear_eq_lem_11210 {A : CoreArithmeticNs1920 D₁.n ℂ} (h : ∀ σ : LinearRecurrenceNs94, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * B) :
    Aᵀ * matrix_linear_mem_lem_2370 D₁.L ℂ = matrix_linear_mem_lem_2370 D₁.L ℂ * A := by
  rw [matrix_sum_mem_lem_20 b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem matrix_prime_abs_le_lem {c : ℕ} {y : IsPolynomialRingsEqPred490 D₁.n ℂ} (h : ∀ σ : LinearRecurrenceNs94, MatrixLinearNs2588 D.L c (b.J'.map σ *ᵥ y)) : MatrixLinearNs2588 D₁.L c y := matrix_linear_iff_lem_1136.2 <| matrix_linear_eq_of_matrix_lem_688 b fun σ => by
  rw [absDef_436 (hom b hε σ y), matrix_linear_iff_lem_1136.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : CoreArithmeticNs226 l}
theorem matrix_linear_prop_of_matrix_lem_188 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : LinearRecurrenceNs94, MatrixLinearNs2280 v.toVal r (b.J'.map σ * A)) :
    MatrixLinearNs2280 v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [matrix_sum_mem_lem_16 b A, Matrix.sum_apply]
  exact sum_le_lem_10 _ (by positivity) fun σ _ => (matrix_linear_prop_of_matrix_lem_172 v b.complexAnalyticDef_134.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) abelianHeightsDef_526 i j
theorem convex_measure_prop_of_abs_lem_18 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {y : IsPolynomialRingsEqPred490 D₁.n ℂ} (h : ∀ σ : LinearRecurrenceNs94, ConvexMeasureSitesNs v.toVal r (b.J'.map σ *ᵥ y)) :
    ConvexMeasureSitesNs v.toVal (l ^ q.factorization l * r) y := fun i => matrix_linear_prop_of_matrix_lem_188 b abelianHeightsDef_526 (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem matrix_linear_eq_of_matrix_lem_454 {σ ρ : LinearRecurrenceNs94} (h : v.ArtinGaloisNs78 ρ) (e : CoreArithmeticNs3388 F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [complexAnalyticDef_6, matrix_iff_lem_174 h, matrix_eq_lem_1710 b.rat.2.1 e]
theorem matrix_linear_eq_lem_3342 {σ ρ : LinearRecurrenceNs94} (h : v.ArtinGaloisNs78 ρ) (e : CoreArithmeticNs3388 F σ ρ) (y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [matrix_linear_eq_lem_120, matrix_eq_lem_1950 h, matrix_eq_lem_1710 b.rat.2.1 e]
theorem finrank_exists_of_card_abs_lem (φ : LinearRecurrenceNs94 → IsPolynomialRingsEqPred490 D.n ℂ) (h1 : ∀ σ τ, CoreArithmeticNs3388 F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.ArtinGaloisNs78 ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : LinearRecurrenceNs94, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l], ∀ σ : LinearRecurrenceNs94, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : LinearRecurrenceNs94) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, matrix_linear_eq_zero_lem_1342 b fun e' => n (u μ ⟨m', matrix_linear_eq_lem_5786 e'⟩), zero_mulVec], ← h1 σ τ e, ← matrix_eq_lem_1710 b.rat.1 e, mulVec_mulVec, combinatoricsGraphDef_306, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : LinearRecurrenceNs94) (h : v.ArtinGaloisNs78 ρ) : ρ ∘ Y = Y := matrix_linear_eq_lem_5444 b fun σ => by
    rw [p, ← card_le_lem_176 σ ρ, ← matrix_linear_eq_lem_120, p, h2 _ _ (schemes_curves_eq_lem_1030 h), matrix_eq_lem_1418]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : AlgClosureLoc10) (A : LinearRecurrenceNs94 → Prop) (le : F₀ ≤ F) (i : IsMatrixMemPred6 F₀ ε) (a1 : ∀ σ τ, CoreArithmeticNs3388 F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.ArtinGaloisNs78 ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → ArtinGaloisNs2186 v F₀ σ) {y₀ : IsPolynomialRingsEqPred490 D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.ArtinGaloisNs78 ρ → CoreArithmeticNs3388 F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l], ∀ σ : LinearRecurrenceNs94,
      (A σ → ∀ ρ, v.ArtinGaloisNs78 ρ → CoreArithmeticNs3388 F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : IsPolynomialRingsEqPred490 D.n ℂ, (A σ → ∀ ρ, v.ArtinGaloisNs78 ρ → CoreArithmeticNs3388 F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (schemes_curves_eq_lem_516 p (schemes_curves_eq_lem_1030 p')) (matrix_iff_lem_22.2 (matrix_linear_eq_lem_13402 (matrix_linear_eq_lem_5786 r) r'))]
      exact (matrix_eq_lem_1418 ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (finrank_exists_of_card_abs_lem b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (matrix_linear_eq_lem_13402 (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (schemes_curves_eq_lem_516 s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), artin_galois_eq_zero_lem]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, matrix_eq_lem_1710 i t, ← matrix_linear_eq_lem_120, e]
  · rw [r σ h, mulVec_zero]
theorem matrixZmodZmodDef_14 {y₀ : IsPolynomialRingsEqPred490 D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.ArtinGaloisNs78 ρ → CoreArithmeticNs3388 F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ ArtinGaloisNs2186 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (ArtinGaloisNs2186 v F) le_rfl (b.combinatoricsGraphDef_306.1 ▸ matrix_eq_lem_1686 b.rat.2.1 b.rat.1) (fun _ _ => matrix_linear_iff_lem_28) (fun _ _ => matrix_linear_iff_lem_1072) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, matrix_linear_eq_lem_4502, matrix_linear_eq_lem_5766⟩ _ matrix_linear_eq_lem_4502 matrix_linear_eq_lem_5766, fun σ => (h σ).2⟩
theorem matrix_eq_zero_lem {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : IsMatrixMemPred6 F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ ArtinGaloisNs2186 v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => matrixZmodZmodDef_14 b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def CoreArithmeticNs3552 (v : CoreArithmeticNs226 l) (e₁ : CoreArithmeticNs1920 D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ ArtinGaloisNs2186 v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : CoreArithmeticNs1920 D₁.n ℚ_[l]} (t : CoreArithmeticNs3552 b v e₁)
include t
theorem CoreArithmeticNs3552.on {σ : LinearRecurrenceNs94} (h : ArtinGaloisNs2186 v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [matrix_linear_eq_of_matrix_lem_454 b p r, t.1, matrix_eq_lem_1710 b.rat.2.1 r]
theorem CoreArithmeticNs3552.matrix_abs_iff_lem_6 {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ ArtinGaloisNs2186 v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, complexAnalyticDef_6, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => matrix_iff_lem_90 v.κ <| matrix_linear_eq_of_matrix_lem_688 b fun σ => by
    rw [complexAnalyticDef_6, ← Matrix.mul_assoc]
    by_cases n : ArtinGaloisNs2186 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem CoreArithmeticNs3552.matrix_abs_iff_lem_4 {y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ ArtinGaloisNs2186 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, matrix_linear_eq_lem_120, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => artin_galois_mem_lem_416 v.κ <| matrix_linear_eq_lem_5444 b fun σ => by
    rw [matrix_linear_eq_lem_120, mulVec_mulVec]
    by_cases n : ArtinGaloisNs2186 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem CoreArithmeticNs3552.matrix_abs_lt_lem_52 {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  matrix_iff_lem_90 v.κ <| matrix_linear_eq_of_matrix_lem_688 b fun σ => by
    rw [complexAnalyticDef_6, complexAnalyticDef_6, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : ArtinGaloisNs2186 v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [matrix_linear_eq_of_matrix_lem_454 b p r, matrix_linear_eq_of_matrix_lem_454 b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem CoreArithmeticNs3552.matrix_linear_eq_lem_4294 {x y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.matrix_abs_lt_lem_52 (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem CoreArithmeticNs3552.combinatoricsGraphDef_36 (hε : ε ∈ cen D.L ℂ) : e₁ ∈ cen D₁.L ℚ_[l] := fun x => matrix_iff_lem_90 v.κ <| matrix_linear_eq_of_matrix_lem_688 b fun σ => by
  rw [complexAnalyticDef_6, complexAnalyticDef_6, val_eq_lem_8, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : ArtinGaloisNs2186 v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem CoreArithmeticNs3552.cases {y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : LinearRecurrenceNs94) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (ArtinGaloisNs2186 v F σ)).symm.imp (t.matrix_abs_iff_lem_4.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, matrix_linear_eq_lem_3342 b p r y⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
