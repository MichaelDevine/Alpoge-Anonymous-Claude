import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.MvPolynomial.MvpolyPolyMatrix230

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 Filter Topology
open aux_sym_7836 (AuxNs5604 AuxNs34)
open W (aux_sym_1830)

def aux_sym_6854 (s : AuxStruct242) (Λ : aux_sym_5566.AuxStruct24 s.l) (a : aux_sym_3583 s.s.N ℂ) : Prop := ∀ Z, AuxNs1402 s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def auxDef_2341 : Prop := auxDef_2306 fun D s E y => ∀ U t, AuxStruct27 D U t y → ∃ q ∈ aux_sym_5566.G s.H ⊤ ⊤, AuxNs6441 s.H s.μ q ∧ ∃ Λ, matrixDef_109 s U t y Λ (q * E)
def complexDef_303 : Prop := ∀ (D : AuxStruct54) s U t y Λ (E : aux_sym_2504 s D), matrixDef_109 s U t y Λ E → ∀ a, a ∈ aux_sym_8722 s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ aux_sym_6854 s Λ a
def mvpolyComplexEvalDef_30 : Prop := ∀ (s : AuxStruct242) Λ q (T : Set (aux_sym_3583 s.s.N ℂ)), Lie.AuxNs120 s.H.L q → (∀ Z ∈ T, AuxNs1402 s.H s.μ Λ Z ∧ ∃ Z', AuxNs1402 s.H s.μ Λ Z' ∧
    AuxNs6441 s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, AuxNs1402 s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ aux_sym_8722 s Λ → aux_sym_6854 s Λ a

def primeCoprimeDef_6 : Prop := ∀ (D : AuxStruct54) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : aux_sym_3583 D.n ℤ, aux_sym_2902.aux_sym_8701 D y (aux_sym_7755 t) → ∃ θ N, Nat.Coprime N p ∧ AuxNs6498.aux_sym_10430 D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0
def complexDef_124 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ (P : aux_sym_3628 e) b γ η j (t : aux_sym_3583 D.n ℤ), AuxStruct50 P b γ → aux_sym_8204 P γ η j → aux_sym_2902.aux_sym_8701 D P.y (aux_sym_7755 t) →
  η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def mvpolyTendstoNhdsDef_3 : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def auxDef_4466 : Prop := primeDef_117 fun {_ C p _} e _ => ∀ (P : aux_sym_3628 e) h, aux_sym_10258 P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    AuxNs11 P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → aux_sym_8586 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, aux_sym_9078.F.aux_sym_138 (C.θ 3) i y a = (ev (G a)).1
def aux_sym_9673 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ U t Λ (P : aux_sym_3628 e) b γ η j, AuxStruct27 D U t P.y → matrixDef_269 U t Λ P → AuxStruct50 P b γ → aux_sym_8204 P γ η j →
  η *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) → (∀ a ∈ U, η *ᵥ aux_sym_10311 p a ∈ Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ aux_sym_8722 e.toAuxStruct242 Λ → aux_sym_6854 e.toAuxStruct242 Λ a
def auxDef_5583 : Prop := auxDef_14198 → auxDef_4220 → auxDef_996 → AuxNs2885 → complexAnalyticNhdsDef_3 → eventuallyNhdsDef_12 → auxDef_3111 → ringHomAlgHomDef_9 → auxDef_2938 → auxDef_3078 → auxDef_4466 → mvpolyTendstoNhdsDef_3 → mvpolyComplexEvalDef_30 → aux_sym_9673
def auxDef_146 : Prop := auxDef_3532 fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) → e.AuxNs104 ⊤ ϱ →
  e.AuxNs742 ϱ b → e.AuxNs742 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ aux_sym_8722 e.toAuxStruct242 Λ → a ∈ aux_sym_8722 e.toAuxStruct242 Λ) →
  (∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) ∧ ∃ h_step_25787, e.AuxNs104 Λ h_step_25787 ∧ ∀ g, e.AuxNs742 ϱ g → e.AuxNs742 h_step_25787 g
def auxDef_6082 : Prop := aux_sym_5566.auxDef_3761 → auxDef_2938 → complexDef_303 → complexDef_124 → aux_sym_9673 → auxDef_146 → submoduleDef_141

def aux_sym_7169 (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ aux_sym_1830 B d ∧ aux_sym_1830 B (d * x)
def auxDef_3520 : Prop := ∀ D, Top.auxDef_13952 D → Lie.AuxNs46 D.L → aux_sym_10278.AuxNs363 D
def ringHomComplexEventuallyDef : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.auxDef_13952 D → 0 < M →
  3 ∣ M → g.aux_sym_7508 x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.AuxNs1714 σ y y u → aux_sym_2902.aux_sym_995 D M S →
  aux_sym_5109 s E Z w → aux_sym_5109 s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ aux_sym_9078.F.aux_sym_4418 (C.aux_sym_2561 σ u M) S
def matrixRingHomComplexDef_13 (S : aux_sym_10109) : Prop := ∀ D (g : AuxStruct292 D (S.C D)), Top.auxDef_13952 D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.aux_sym_7508 x y E → AuxStruct27 D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' aux_sym_4045 D U t y, σ ∘ z ∈ E.mulVec '' aux_sym_4045 D U t y
def auxDef_12685 : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, aux_sym_1830 X (P.coeff μ)) → (∀ i, aux_sym_7169 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → aux_sym_7169 (X ^ c) (φ.coeff ν)
structure aux_sym_7387 {D : AuxStruct54} {C : D.AuxNs171} (s : AuxStruct242) {K N} (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : AuxNs1402 s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  aux_sym_1089 : ∃ Y : aux_sym_5046 s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ AuxNs6441 s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def mvpolyMatrixComplexDef_30 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) x y E Λ (q c : aux_sym_5046 s.s.N ℂ) n δ, g.aux_sym_7508 x y E → Lie.AuxNs120 s.H.L q →
  AuxNs6441 s.H s.μ q → AuxNs6498.aux_sym_10430 D D n δ → AuxNs6498.aux_sym_79 δ y = y → E * AuxNs6498.aux_decl_38 δ = c * E → ∃ (I : Fin (aux_decl_102 s Λ) → _) (ψ ψ' : _)
    (W W' Z : aux_sym_3583 s.s.N (MvPowerSeries (Fin (aux_decl_102 s Λ)) ℂ)),
    aux_sym_7387 s g x ψ W ∧ aux_sym_7387 s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ AuxNs1402 s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    AuxNs6441 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ AuxNs6441 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, aux_sym_1905 s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (aux_sym_9078.F.aux_sym_138 (C.θ 3) g.i z)
      (aux_sym_9078.F.aux_sym_138 (C.θ 3) g.i (AuxNs6498.aux_sym_79 δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def ringHomComplexCoeffDef : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (s : AuxStruct242) K N (g : AuxNs6498.DerivationMatrixDetStruct C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → aux_sym_7387 (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → aux_sym_7169 (X ^ c) ((W i).coeff ν)
def matrixComplexCoeffDef_3 : Prop := ∀ s : AuxStruct242, (∀ a : aux_sym_3583 s.s.N ℂ, (∀ Z, AuxNs1402 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : aux_sym_5046 s.s.N ℂ) (W Z : aux_sym_3583 s.s.N (MvPowerSeries (Fin (aux_decl_102 s Λ)) ℂ)), 2 ≤ X → Lie.AuxNs120 s.H.L q → AuxNs1402 s.H s.μ ⊤ W →
    AuxNs1402 s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    AuxNs6441 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((W i).coeff ν)) →
    (∃ L : aux_sym_5046 s.s.N ℂ, (∀ i j, aux_sym_7169 (X ^ c) (L i j)) ∧ ∀ a, aux_sym_6854 s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((Z i).coeff ν)) → ∀ i j, aux_sym_7169 (X ^ c) (q i j))
def finrankDef_7 (S : aux_sym_10109) : Prop := ∀ D (g : AuxStruct292 D (S.C D)), Top.auxDef_13952 D → aux_sym_10278.AuxNs363 D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.aux_sym_7508 x y E →
  (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxStruct27 D U t y → D.AuxNs313 U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → aux_sym_5046 g.s.N ℂ,
    (∀ l i j, aux_sym_7169 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' aux_sym_4045 D U t y ↔ ∀ l, L l *ᵥ z = 0
def auxDef_14234 : Prop := ∀ S, aux_sym_2639.auxDef_13383 S → aux_sym_2639.auxDef_3701 → auxDef_9208 → complexAnalyticNhdsDef_3 → eventuallyNhdsDef_12 → auxDef_2341 → complexDef_303 → auxDef_12685 → mvpolyMatrixComplexDef_30 → ringHomComplexCoeffDef → matrixComplexCoeffDef_3 → finrankDef_7 S
def finrankDef_27 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.AuxStruct297) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ aux_sym_7169 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.AuxStruct297), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ aux_sym_7169 ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def complexDef_83 : Prop := ∀ s : AuxStruct242, ∃ c r : ℕ, ∀ (k : H.AuxStruct297) (X : ℝ) (L : Fin 2 → aux_sym_5046 s.s.N ℂ) Λ, ∀ q ∈ aux_sym_5566.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, aux_sym_7169 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  AuxNs6441 s.H s.μ q → (∀ z, q *ᵥ z ∈ aux_sym_8722 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.AuxStruct297) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ aux_sym_7169 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ aux_sym_5566.G s.H ⊤ (Subring.closure (Set.range b)), AuxNs6441 s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ aux_sym_8722 s Λ ↔ ∀ l, L l *ᵥ z = 0
def intermediateFieldNumberFieldFinrankDef_30 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.AuxStruct297) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ aux_sym_7169 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def auxDef_319 : Prop := ∀ S, Top.auxDef_11671 → aux_sym_5566.auxDef_3761 → auxDef_6781 → ringHomDef_31 → aux_sym_10213 → aux_sym_4504.auxDef_12687 → auxDef_996 → ringHomDef_156 → auxDef_3520 → auxDef_2341 → matrixRingHomComplexDef_13 S → finrankDef_7 S → complexDef_83 → intermediateFieldNumberFieldFinrankDef_30 → auxDef_6805 S
def auxDef_13624 : Prop := ∀ S, aux_sym_10278.complexLogFinsetDef_2 S → H.AuxNs6120 → auxDef_5492 → auxDef_3520 → auxDef_3111 → aux_sym_2880 S

end aux_sym_6671.aux_sym_5162
