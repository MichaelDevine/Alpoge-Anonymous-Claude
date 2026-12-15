import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.PolynomialRings.MatrixLinearNs796CoreArithmeticMem
import Proofs.ArtinGalois.MatrixLinearNs796ProdEqSum
import Proofs.WittSubspace.KPolynomialRings620
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.H
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval pderiv X rename)
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs1702 MatrixLinearNs1586 IsCoreArithmeticMemPred42 WittSubspaceNs24 MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open OptimalSubvarieties.MatrixLinearNs1842.K (polynomialRingsDef_620 artin_galois_lt_of_sum_lem matrix_linear_eq_lem_128 matrixLinearDef_580)

def PolynomialRingsNs1400 {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ CurveReduction.MatrixLinearNs1270 P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def PolynomialRingsNs756 (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | PolynomialRingsNs1400 N f ∧ aeval x f = 0}
def val_iff_lem_160 (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def IsMatrixLinearEqPred1230 (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, val_iff_lem_160 y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [val_iff_lem_160, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [val_iff_lem_160]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [val_iff_lem_160, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev MatrixLinearNs310 (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := IsMatrixLinearEqPred1230 (PolynomialRingsNs756 N x) c x
structure MatrixLinearNs1644 (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : CurveReduction.Indep (fun i : I => x i) Z
  sz : ∀ j, CurveReduction.MatrixLinearNs1270 (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : AlgClosureLoc10}
def mvpoly_poly_eq_lem_10 (x : ι → k) : ι → ℂ := fun i => x i
def IsHasDerivEventuallyPred (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = mvpoly_poly_eq_lem_10 x ∧
  HasDerivAt y (mvpoly_poly_eq_lem_10 v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ PolynomialRingsNs756 N x, aeval (y s) f = 0
def IsMvpolyPolyDerivExistsPred12 (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ MatrixLinearNs310 N x c, IsHasDerivEventuallyPred N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (mvpoly_poly_eq_lem_10 x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (mvpoly_poly_eq_lem_10 x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ PolynomialRingsNs756 N x, aeval y f = 0) ∧
    Module.finrank k (MatrixLinearNs310 N x c) ≤ Module.finrank ℂ (IsMatrixLinearEqPred1230 (PolynomialRingsNs756 N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ IsMatrixLinearEqPred1230 (PolynomialRingsNs756 N x) c y, val_iff_lem_160 y v f = 0
variable [NumberField k]
def mvpoly_poly_lin_indep_le_lem (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, absSumDef_22 (x i)
def IsSubmodulePropPred2 (N : ℕ) (x : ι → k) (c : Finset ι) (schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (matrixLinearDef_900 : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (MatrixLinearNs310 N x c) → (∀ i, d i ∈ MatrixLinearNs310 N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, matrixLinearDef_900 j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ schemes_curves_prop_lem_1272 O → v (x (m j)) = 1) ∧ ∀ E R, ArtinGaloisLocNs v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        MatrixLinearNs2886 v (core_arithmetic_iff_lem_702 matrixLinearDef_900 (x ∘ m) fun i j => d i (m j)) (IsArtinGaloisLtPred98 v matrixLinearDef_900 (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      absSumDef_22 (y / y') ≤ a * Y + n * (ht t + 1)
structure ArtinGaloisNs636 (N : ℕ) (x : ι → k) (c : Finset ι) (schemes_curves_prop_lem_1272 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  has_deriv_deriv_eq_lem_10 : IsMvpolyPolyDerivExistsPred12 N x c
  fr : IsSubmodulePropPred2 N x c schemes_curves_prop_lem_1272 Y
  zero : MatrixLinearNs310 N x c = ⊥ → ht x ≤ absDef_436 5 N * Y
end
structure MatrixLinearNs1380 (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  absDef_436 : ∀ X, absDef_436 9 X ≤ G X
def MvpolyPolyInfPlaceStruct4 (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), ContainsSpecialLinear Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, CurveReduction.MatrixLinearNs1270 (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), polynomialRingsDef_620 ρ x v → CurveReduction.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, matrix_linear_eq_lem_128 x v (a w) ≠ 0) → (∀ w, matrix_linear_eq_lem_128 x v (b w) ≠ 0) →
      artin_galois_lt_of_sum_lem (matrix_linear_eq_lem_128 x v) (fun I s => matrixLinearDef_580 (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def IsConvexMeasureExistsPred120 : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (PolynomialRingsNs1400 a f → a ≤ b → PolynomialRingsNs1400 b f) ∧
  (PolynomialRingsNs1400 a f → PolynomialRingsNs1400 b f' → PolynomialRingsNs1400 (a + b) (f * f')) ∧ (PolynomialRingsNs1400 a f → PolynomialRingsNs1400 a f' → PolynomialRingsNs1400 (a + 1) (f + f') ∧ PolynomialRingsNs1400 (a + 1) (f - f')) ∧
  (∀ i, PolynomialRingsNs1400 1 (X i : MvPolynomial σ ℚ) ∧ (PolynomialRingsNs1400 a f → PolynomialRingsNs1400 (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → PolynomialRingsNs1400 a (n : MvPolynomial σ ℚ)) ∧ PolynomialRingsNs1400 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), PolynomialRingsNs1400 a f → PolynomialRingsNs1400 a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, PolynomialRingsNs1400 a (F i)) → PolynomialRingsNs1400 (a + t.card) (∑ i ∈ t, F i) ∧
    PolynomialRingsNs1400 (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, CurveReduction.MatrixLinearNs1270 P a (2 ^ a) → PolynomialRingsNs1400 a (MvPolynomial.map (Int.castRingHom ℚ) P)
def SumProdStruct6 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : AlgClosureLoc10) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, IsHasDerivEventuallyPred N x c v → v ∈ MatrixLinearNs310 N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ MatrixLinearNs310 N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ MatrixLinearNs310 N' x' c', v ∘ e ∈ MatrixLinearNs310 N x c) ∧
    (∀ v, IsHasDerivEventuallyPred N' x' c' v → IsHasDerivEventuallyPred N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ MatrixLinearNs310 N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ MatrixLinearNs310 N' x' c', v ∘ e = 0 → v ∘ e' ∈ MatrixLinearNs310 N x c
def IsIdealTotDegLtPred : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  ContainsSpecialLinear s → c ⊆ b → (∀ n, absDef_436 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, MatrixLinearNs1644 x c b (absDef_436 1 (f^[i] s)) (f^[i + 1] s) I p
def IsArtinGaloisExistsPred130 : Prop := ∀ (ι : Type) [Fintype ι] (k : AlgClosureLoc10) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear σ → Fintype.card ι ≤ σ →
  absDef_436 6 σ ≤ Z → MatrixLinearNs1644 x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = mvpoly_poly_eq_lem_10 x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ PolynomialRingsNs756 σ x, aeval (η t) f = 0
def IsPolynomialRingsEqPred730 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : AlgClosureLoc10) (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear σ →
  Fintype.card ι ≤ σ → absDef_436 6 σ ≤ Z → MatrixLinearNs1644 x c b σ Z I p → IsMvpolyPolyDerivExistsPred12 σ x c ∧ Module.finrank k (MatrixLinearNs310 σ x c) = (I \ c).card ∧
    (∀ v ∈ MatrixLinearNs310 σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ MatrixLinearNs310 σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def CardStruct66 : Prop := ∀ (ι : Type) [Fintype ι] (k : AlgClosureLoc10) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, ContainsSpecialLinear σ →
  Fintype.card ι ≤ σ → MatrixLinearNs1644 x c b σ Z I p → ht x ≤ absDef_436 4 σ * (mvpoly_poly_lin_indep_le_lem x I + 1)
def IsLogHeightDiscrFinrankExistsPred36 : Prop := ∀ G, MatrixLinearNs1380 G → MvpolyPolyInfPlaceStruct4 G → ∀ (ι : Type) [Fintype ι] (k : AlgClosureLoc10) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p schemes_curves_prop_lem_1272
  (t : ℝ), ContainsSpecialLinear σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → MatrixLinearNs1644 x c b σ (G Z) I p → ConvexMeasureNs1494 k schemes_curves_prop_lem_1272 t →
    IsSubmodulePropPred2 σ x c schemes_curves_prop_lem_1272 (2 * ht x / Z + G Z * (discrFinrankLogDef_6 k + Module.finrank ℚ k) + t + 2 * mvpoly_poly_lin_indep_le_lem x c + σ)
def IsMvpolyPolyNeZeroPred44 : Prop := ∀ G, MatrixLinearNs1380 G → MvpolyPolyInfPlaceStruct4 G → ∀ (ι : Type) [Fintype ι] (k : AlgClosureLoc10) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) schemes_curves_prop_lem_1272 (t h : ℝ), ContainsSpecialLinear s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → ConvexMeasureNs1494 k schemes_curves_prop_lem_1272 t → mvpoly_poly_lin_indep_le_lem x b ≤ h + mvpoly_poly_lin_indep_le_lem x c →
  (∀ v ∈ MatrixLinearNs310 s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → mvpoly_poly_lin_indep_le_lem x c + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k) ≤ Y → ArtinGaloisNs636 σ x c schemes_curves_prop_lem_1272 Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (mvpoly_poly_lin_indep_le_lem x c + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k))
def IsPolyDiscrFinrankExistsPred2 : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : AlgClosureLoc10) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), IsMvpolyPolyDerivExistsPred12 N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ MatrixLinearNs310 N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ MatrixLinearNs310 N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (MatrixLinearNs310 N x c) ≤ Module.finrank k (MatrixLinearNs310 N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ PolynomialRingsNs1400 N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = mvpoly_poly_eq_lem_10 (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ PolynomialRingsNs756 N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def CardStruct120 : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  ContainsSpecialLinear N → Fintype.card σ ≤ N → PolynomialRingsNs1400 N f → ArtinGaloisLocNs v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ absDef_436 3 N
def MvpolyPolyStruct196 : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def IsAbsExistsPred182 : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinear R → g ≤ R → M ≤ R → ∀ (Z : Set (MatrixLinearNs1568 g M)) (c₀ : MatrixLinearNs1568 g M),
  ∃ (𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M) (W : MatrixLinearNs1568 g M → ArtinGaloisNs2522 g M), (∀ c, PolynomialRingsNs1400 (absDef_436 5 R) (W c) ∧ ∀ a b, PolynomialRingsNs1400 (absDef_436 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z → ArtinGaloisNs2104 τ c₀ 𝒟 W
def IsSumExistsPred114 : Prop := ∀ g M R, 4 ∣ M → 0 < M → ContainsSpecialLinear R → g ≤ R → M ≤ R → ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) (c₀ c₁ : MatrixLinearNs1568 g M)
  (z : Fin g → ℂ) (u x : MatrixLinearNs1568 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), MatrixLinearNs1842.hasDerivDef_8 M ∈ k → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → MatrixLinearSizeNs M τ c₁ z ≠ 0 →
  ArtinGaloisLocNs v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c ∧ (x c : ℂ) = MatrixLinearSizeNs M τ c z / MatrixLinearSizeNs M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k, (∀ b c, v (A b c) ≤ E ^ absDef_436 5 R) ∧
      ∀ w b, derivDef_10 M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * derivDef_10 M τ c₁ z w c
def IsSubmoduleNeZeroPred : Prop := ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ T ∈ absDef_574 g r, ∀ (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (k : AlgClosureLoc10)
  (x v : Option (tensorLiouvilleDef_74 g r M) → k) (c : Finset (Option (tensorLiouvilleDef_74 g r M))), (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = MatrixLinearNs1842.hasDerivDef_8 M →
  (∀ p, (x (some p) : ℂ) = OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  IsHasDerivEventuallyPred (E 10 R) x c v → ∃ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm ∧ tau_2 Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = derivDef_10 M (tau_2 T) (c₀ p.1) (coeff_exists_lem_24 T p.1) (coeff_exists_lem_24 Δ p.1) p.2
def IsBijExistsPred4 : Prop := ∀ r R (𝔲 : OptimalSubvarieties.Sub r) (s : Finset (MatrixLinearNs1842.CombinatoricsGraphNs978 r)), ContainsSpecialLinear R → r ≤ R → MatrixLinearNs1724 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => MatrixLinearNs1842.injDef_100 S.1 m.1) → ∃ (n : ℤ) (e : MatrixLinearNs1842.CombinatoricsGraphNs978 r → complexAnalyticDef_96 r → ℤ), n ≠ 0 ∧ n.natAbs ≤ absDef_436 5 R ∧
    (∀ μ, MatrixLinearNs2128 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ absDef_436 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, MatrixLinearNs2128 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def IsMvpolyPolyExistsPred92 : Prop := ∀ g r M (𝔲 : OptimalSubvarieties.Sub r) (D : TensorLiouvilleNs16 g r M 𝔲) R, ContainsSpecialLinear R → ArtinGaloisNs1154 D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M), CoreArithmeticNs1386 R 𝒢 → ∃ e : Fin D.n → complexAnalyticDef_96 r → ℤ, (∀ i, MatrixLinearNs2128 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : ArtinGaloisNs1088 (g + r)) (S : ArtinGaloisNs1088 r),
      Δ.IsSymm → tau_2 Δ = 0 → S.IsSymm → IsCoreArithmeticMemPred42 𝔲 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) T →
      (∀ f ∈ PolynomialRingsNs756 (absDef_436 2 R) (Sum.elim a (mvpolyPolySuppDef_90 c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (mvpolyPolySuppDef_90 c₀ e (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → complexAnalyticDef_96 r → ℤ), (∀ χ, MatrixLinearNs2128 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), mvpolyPolySuppDef_90 c₀ e' (abs_ne_zero_of_mvpoly_poly_lem_22 T Δ S s) j = mvpolyPolySuppDef_90 c₀ e' T j
def IsFinrankLePred28 : Prop := ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ R, CombinatoricsGraphNs938 g 0 M R → ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k),
  MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ c, (y c : ℂ) = IsMvpolyPolyCoeffNeZeroPred (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) c) → ht y ≤ E 20 R * (discrFinrankLogDef_6 k + Module.finrank ℚ k)
def IsMatrixLinearExistsPred482 : Prop := IsWittSubspaceEqPred1076 7 fun g r M 𝔲 D _ => ∀ T ∈ absDef_574 g r, ∀ (k : AlgClosureLoc10) (e : tensorLiouvilleDef_74 g r M → ℤ), MatrixLinearNs1842.hasDerivDef_8 M ∈ k →
  (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (MatrixLinearNs1842.injDef_100 S) = 0) → ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k

end ArtinGaloisNs298.H
