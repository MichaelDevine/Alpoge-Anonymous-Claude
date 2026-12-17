import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Finrank.FinrankSubringComplex
import Proofs.MvPolynomial.MvpolyMatrixFinrank44
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 Filter Topology
open aux_sym_7836 (AuxNs5604 AuxNs34)
open W (aux_sym_1830)
def complexDef_45 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 16)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ (P : aux_sym_3628 e) b γ η j (t : aux_sym_3583 D.n ℤ), AuxStruct50 P b γ → aux_sym_8204 P γ η j → aux_sym_2902.aux_sym_8701 D P.y (aux_sym_7755 t) →
  η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def matrixAlgHomComplexDef_2 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 15)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ C p _} e _ => ∀ (P : aux_sym_3628 e) h, aux_sym_10258 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    AuxNs11 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → aux_sym_8586 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, aux_sym_9078.F.aux_sym_138 (C.θ 3) i y a = (ev (G a)).1
def submoduleDef_78 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 17)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => ∀ U t Λ (P : aux_sym_3628 e) b γ η j, AuxStruct27 D U t P.y → matrixDef_269 U t Λ P → AuxStruct50 P b γ → aux_sym_8204 P γ η j →
  η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) → (∀ a ∈ U, η *ᵥ aux_sym_10311 p a ∈ Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ aux_sym_8722 e.toAuxStruct242 Λ → aux_sym_6854 e.toAuxStruct242 Λ a
def auxDef_11601 : Prop := coprimeDef_27 → auxDef_14024 → auxDef_715 → idealDef_23 → complexAnalyticNhdsDef_3 → eventuallyNhdsDef_12 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_4198 → powerSeriesAlgHomDef → matrixAlgHomComplexDef_2 → mvpolyTendstoNhdsDef_3 → mvpolyComplexEvalDef_30 → submoduleDef_78
def auxDef_3854 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) → e.AuxNs104 ⊤ ϱ →
  e.AuxNs742 ϱ b → e.AuxNs742 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ aux_sym_8722 e.toAuxStruct242 Λ → a ∈ aux_sym_8722 e.toAuxStruct242 Λ) →
  (∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) ∧ ∃ h_step_25787, e.AuxNs104 Λ h_step_25787 ∧ ∀ g, e.AuxNs742 ϱ g → e.AuxNs742 h_step_25787 g
def auxDef_3944 : Prop := aux_sym_5566.subringDef_24 → auxDef_4198 → complexDef_303 → complexDef_45 → submoduleDef_78 → auxDef_3854 → submoduleDef_62
def mvpolyComplexCoeffDef_2 : Prop := ∀ d J : ℕ, aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 d).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 J)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, aux_sym_1830 X (P.coeff μ)) → (∀ i, aux_sym_7169 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → aux_sym_7169 (X ^ c) (φ.coeff ν)
def ringHomComplexCoeffDef_2 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 C).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 s).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 d).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 J))))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → aux_sym_7387 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 (X ^ c) ((W i).coeff ν)
def matrixComplexCoeffDef : Prop := ∀ s : AuxStruct242, (∀ a : aux_sym_3583 s.s.N ℂ, (∀ Z, AuxNs1402 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 s) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (X : ℝ) Λ (q : aux_sym_5046 s.s.N ℂ) (W Z : aux_sym_3583 s.s.N (MvPowerSeries (Fin (aux_decl_102 s Λ)) ℂ)), 2 ≤ X → Lie.AuxNs120 s.H.L q → AuxNs1402 s.H s.μ ⊤ W →
    AuxNs1402 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    AuxNs6441 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((W i).coeff ν)) →
    (∃ L : aux_sym_5046 s.s.N ℂ, (∀ i j, aux_sym_7169 (X ^ c) (L i j)) ∧ ∀ a, aux_sym_6854 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((Z i).coeff ν)) → ∀ i j, aux_sym_7169 (X ^ c) (q i j))
def matrixFinrankComplexDef (S : aux_sym_10109) : Prop := ∀ D (g : AuxStruct292 D (S.C D)), Top.auxDef_13952 D → aux_sym_10278.AuxNs363 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 g))) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.aux_sym_7508 x y E →
  (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxStruct27 D U t y → D.AuxNs313 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → aux_sym_5046 g.s.N ℂ,
    (∀ l i j, aux_sym_7169 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' aux_sym_4045 D U t y ↔ ∀ l, L l *ᵥ z = 0
def auxDef_8404 : Prop := ∀ S, aux_sym_2639.mvpolyFinrankComplexDef_2 S → aux_sym_2639.auxDef_11109 → auxDef_5409 → complexAnalyticNhdsDef_3 → eventuallyNhdsDef_12 → auxDef_2341 → complexDef_303 → mvpolyComplexCoeffDef_2 → mvpolyMatrixComplexDef_30 → ringHomComplexCoeffDef_2 → matrixComplexCoeffDef → matrixFinrankComplexDef S
def finrankRingHomSubringDef : Prop := ∀ s : AuxStruct242, aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 s) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 s) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (r : ℕ) => ∀ (k : H.AuxStruct297) (X : ℝ) (L : Fin 2 → aux_sym_5046 s.s.N ℂ) Λ, ∀ q ∈ aux_sym_5566.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, aux_sym_7169 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  AuxNs6441 s.H s.μ q → (∀ z, q *ᵥ z ∈ aux_sym_8722 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.AuxStruct297) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ aux_sym_7169 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ aux_sym_5566.G s.H ⊤ (Subring.closure (Set.range b)), AuxNs6441 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ aux_sym_8722 s Λ ↔ ∀ l, L l *ᵥ z = 0
def intermediateFieldNumberFieldFinrankDef_55 : Prop := ∀ n : ℕ, aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 n) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∀ (k : H.AuxStruct297) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ aux_sym_7169 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def auxDef_1883 : Prop := ∀ S, aux_sym_4729.AuxNs5718.finrankSubringComplexDef → aux_sym_5566.subringDef_24 → auxDef_6781 → ringHomDef_30 → derivationIdealRingHomDef → aux_sym_4504.auxDef_6625 → auxDef_715 → ringHomDef_84 → auxDef_3520 → auxDef_2341 → matrixRingHomComplexDef_13 S → matrixFinrankComplexDef S → finrankRingHomSubringDef → intermediateFieldNumberFieldFinrankDef_55 → intermediateFieldNumberFieldFinrankDef_11 S
end aux_sym_6671.aux_sym_5162
