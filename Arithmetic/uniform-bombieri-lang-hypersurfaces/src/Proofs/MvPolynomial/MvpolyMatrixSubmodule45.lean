module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField12
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114
open MvPowerSeries IsLocalRing Module

abbrev AuxNs4335 (R : Type) : Type := MvPowerSeries (Fin 2) R

def aux_sym_6637 (v : Fin 2 → ℂ) (F : AuxNs4335 ℂ) : AuxNs4335 ℂ := ∑ i, v i • pderiv i F

def mvpolyComplexDef_22 (μ : Fin 2 →₀ ℕ) (F : AuxNs4335 ℂ) : AuxNs4335 ℂ := (pderiv 0)^[μ 0] ((pderiv 1)^[μ 1] F)

def shift (F : AuxNs4335 ℂ) : AuxNs4335 (AuxNs4335 ℂ) := fun μ => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • mvpolyComplexDef_22 μ F

def AuxNs6555 : Prop := ∀ (F : AuxNs4335 ℂ) (T : ℕ), ((T : ℕ∞) ≤ F.order ↔ ∀ v, ∀ k < T, constantCoeff ((aux_sym_6637 v)^[k] F) = 0) ∧
  ((T : ℕ∞) ≤ F.order ↔ F ∈ maximalIdeal (AuxNs4335 ℂ) ^ T)

def idealComplexSumDef : Prop := ∀ (Γ κ : Type) [Fintype κ] (F : AuxNs4335 ℂ) (T : ℕ) (U : Γ → AuxNs4335 (AuxNs4335 ℂ)) (g : κ → AuxNs4335 ℂ)
  (f : Γ → κ → AuxNs4335 ℂ), F ≠ 0 → ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order → (∀ γ, IsUnit (U γ)) →
  (∀ γ, shift F * U γ = ∑ i, C (g i) * map C (f γ i)) →
    (∃ v ≠ 0, ∀ (μ : Fin 2 →₀ ℕ) (k : ℕ), μ 0 + μ 1 ≤ T → constantCoeff ((aux_sym_6637 v)^[k] (mvpolyComplexDef_22 μ F)) = 0) ∨
    ∀ γ, ∃ M : ℕ, maximalIdeal (AuxNs4335 ℂ) ^ M ≤
      Ideal.span {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}

def submoduleComplexDef_8 : Prop := ∀ (B Γ : Type) [CommRing B] [Algebra ℂ B] [Fintype Γ] (ι : Γ → B →ₐ[ℂ] AuxNs4335 ℂ) (R : ℕ → Submodule ℂ B)
  (m T : ℕ), (∀ a b, R a * R b ≤ R (a + b)) → (∀ n, Module.rank ℂ (R n) ≤ ((2 * n + 1) ^ 2 : ℕ)) →
  (∃ u ∈ R m, ∀ γ, IsUnit (ι γ u)) → (∀ M : ℕ, ∃ n, ∀ y : Γ → AuxNs4335 ℂ, ∃ h ∈ R n, ∀ γ, (M : ℕ∞) ≤ (ι γ h - y γ).order) →
  (∀ γ, ∃ M : ℕ, maximalIdeal (AuxNs4335 ℂ) ^ M ≤ Ideal.span (ι γ '' {h | h ∈ R m ∧ ∀ γ', (T : ℕ∞) ≤ (ι γ' h).order})) →
    Fintype.card Γ * T ^ 2 ≤ 16 * m ^ 2

def aux_sym_1562 : Subalgebra ℂ ((Fin 2 → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ}
  mul_mem' := AnalyticOnNhd.mul
  add_mem' := AnalyticOnNhd.add
  algebraMap_mem' _ := analyticOnNhd_const

def auxDef_10045 (i : Fin 2) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ := fderiv ℂ f z (Pi.single i 1)

def aux_sym_3864 (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : AuxNs4335 ℂ := fun μ =>
  (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ * (auxDef_10045 0)^[μ 0] ((auxDef_10045 1)^[μ 1] f) x

def AuxNs6366 : Prop := ∀ x : Fin 2 → ℂ, (∃ ι : aux_sym_1562 →ₐ[ℂ] AuxNs4335 ℂ, Function.Injective ι ∧ ∀ f, ι f = aux_sym_3864 x f) ∧
  ∀ f ∈ aux_sym_1562, (∀ i, auxDef_10045 i f ∈ aux_sym_1562 ∧ aux_sym_3864 x (auxDef_10045 i f) = pderiv i (aux_sym_3864 x f)) ∧
    (∀ y, aux_sym_3864 x (fun z => f (z + y)) = aux_sym_3864 (x + y) f) ∧
    ∀ v k, iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((aux_sym_6637 v)^[k] (aux_sym_3864 x f))

def complexSumDef_37 : Prop := ∀ (κ : Type) [Fintype κ] (f : (Fin 2 → ℂ) → ℂ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
  (g h : κ → (Fin 2 → ℂ) → ℂ) (x₀ x : Fin 2 → ℂ), f ∈ aux_sym_1562 → AnalyticOnNhd ℂ U Set.univ → U 0 ≠ 0 →
  (∀ i, g i ∈ aux_sym_1562 ∧ h i ∈ aux_sym_1562) → (∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) →
    ∃ U' : AuxNs4335 (AuxNs4335 ℂ), IsUnit U' ∧ shift (aux_sym_3864 x₀ f) * U' = ∑ i, C (aux_sym_3864 0 (g i)) * map C (aux_sym_3864 x (h i))

structure AuxNs431 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ θ
  zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice
  simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0
  period : ∀ ω ∈ Λ.lattice, ∃ s : ℤˣ, ∀ z, θ (z + ω) = (s : ℤ) * Complex.exp (η ω * (z + ω / 2)) * θ z

def AuxNs6166 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ u ∧ ∀ ω ∈ Λ.lattice, ∀ z, u (z + ω) = Complex.exp (N * η ω * (2 * z + ω)) * u z

def aux_decl_58 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (N : ℕ) : Submodule ℂ ((Fin 2 → ℂ) → ℂ) :=
  Submodule.span ℂ {f | ∃ u v, AuxNs6166 Λ η N u ∧ AuxNs6166 Λ η N v ∧ f = fun z => u (z 0) * v (z 1)}

def auxDef_11973 : Prop := ∀ Λ : PeriodPair, ∃ η θ, AuxNs431 Λ η θ

def complexDerivCardDef : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ (N T : ℕ) (u : ℂ → ℂ) (Γ : Type) [Fintype Γ] (x : Γ → ℂ),
  AuxNs6166 Λ η N u → (∀ γ γ', x γ - x γ' ∈ Λ.lattice → γ = γ') → (∀ γ, ∀ k < T, iteratedDeriv k u (x γ) = 0) →
    u = 0 ∨ Fintype.card Γ * T ≤ 2 * N

def auxDef_11446 : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ N : ℕ, (∀ f ∈ aux_decl_58 Λ η N, f ∈ aux_sym_1562 ∧
    ∀ z i, AuxNs6166 Λ η N fun t => f (Function.update z i t)) ∧
  (∀ N', aux_decl_58 Λ η N * aux_decl_58 Λ η N' ≤ aux_decl_58 Λ η (N + N')) ∧ Module.rank ℂ (aux_decl_58 Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ)

def auxDef_13974 : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ (N : ℕ) (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  ∀ f ∈ aux_decl_58 Λ η N, ∃ (n : ℕ) (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (g h : Fin n → (Fin 2 → ℂ) → ℂ),
    AnalyticOnNhd ℂ U Set.univ ∧ (∀ γ, U (0, x γ) ≠ 0) ∧ (∀ i, g i ∈ aux_sym_1562 ∧ h i ∈ aux_decl_58 Λ η (N + 1)) ∧
      ∀ a z, f (z + a) * U (a, z) = ∑ i, g i a * h i z

def AuxNs2421 : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ),
  (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') → (∀ N, ∃ u ∈ aux_decl_58 Λ η N, ∀ γ, u (x γ) ≠ 0) ∧
    ∀ M : ℕ, ∃ n, ∀ y : Γ → AuxNs4335 ℂ, ∃ h ∈ aux_decl_58 Λ η n, ∀ γ, (M : ℕ∞) ≤ (aux_sym_3864 (x γ) h - y γ).order

def complexDef_88 (P : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ γ ∈ P, ∃ e ∈ aux_sym_1562, ∀ z, e z ≠ 0 ∧ f (z + γ) = e z * f z

def complexCardDef_4 (Λ : PeriodPair) (P : Set (Fin 2 → ℂ)) (T n : ℕ) : Prop := ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ∀ i, ℓ i ≠ 0 →
  ∀ (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), (∀ γ, x γ ∈ P) →
    (∀ γ γ', ℓ ⬝ᵥ (x γ - x γ') / ℓ i ∈ Λ.lattice → γ = γ') → Fintype.card Γ * T ≤ n

def complexCardDef_11 : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ (N T : ℕ) (P : Set (Fin 2 → ℂ)) (x₀ : Fin 2 → ℂ)
  (Γ : Type) [Fintype Γ] (x : Γ → Fin 2 → ℂ), ∀ f ∈ aux_decl_58 Λ η N, f ≠ 0 → complexDef_88 P f →
  ((2 * T + 1 : ℕ) : ℕ∞) ≤ (aux_sym_3864 x₀ f).order → (∀ γ, x γ ∈ P) → (∀ γ γ', (∀ i, x γ i - x γ' i ∈ Λ.lattice) → γ = γ') →
    Fintype.card Γ * T ^ 2 ≤ 16 * (N + 1) ^ 2 ∨ complexCardDef_4 Λ P T (2 * N)

def auxDef_170 {p : ℕ} (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) : Set (Fin 2 → ℂ) :=
  {γ | ∃ a ∈ A, ∀ i, γ i - aux_sym_728 Λ (a i) ∈ Λ.lattice}

def AuxNs3062 : Prop := ∀ (Λ : PeriodPair) η θ, AuxNs431 Λ η θ → ∀ (p : ℕ) [Fact p.Prime]
  (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → c ≠ 0 →
  (∀ a ∈ A, ∀ m, c (m + a) = c m) → (∀ v, ∀ k < T, matrixZmodComplexDef_19 Λ c v k = 0) →
    ∃ f ∈ aux_decl_58 Λ η (p ^ 2), f ≠ 0 ∧ complexDef_88 (auxDef_170 Λ A) f ∧
      ∀ (v : Fin 2 → ℂ), ∀ k < T, iteratedDeriv k (fun t : ℂ => f (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0

def AuxNs3203 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))) (T n : ℕ),
  complexDef_535 Λ → 1 ≤ T → complexCardDef_4 Λ (auxDef_170 Λ A) T n → ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
    max (ν 0).natAbs (ν 1).natAbs ^ 2 * {v | ∃ a ∈ A, v = Matrix.vecMul (fun i => (ν i : ZMod p)) a}.ncard * T ≤ n

def zmodPrimeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a b : Fin 2 → ZMod p),
  aux_sym_728 Λ a - aux_sym_728 Λ b ∈ Λ.lattice → a = b

def auxDef_1316 : Prop := AuxNs6555 → idealComplexSumDef
def auxDef_5235 : Prop := AuxNs6555 → submoduleComplexDef_8
def AuxNs6752 : Prop := AuxNs6366 → complexSumDef_37
def AuxNs544 : Prop := complexDerivCardDef → auxDef_11446
def AuxNs3688 : Prop := auxDef_11446 → auxDef_13974
def AuxNs511 : Prop := AuxNs6555 → AuxNs6366 → auxDef_11446 → AuxNs2421
def auxDef_13369 : Prop := AuxNs6555 → AuxNs6366 → complexSumDef_37 → idealComplexSumDef → submoduleComplexDef_8 → complexDerivCardDef → auxDef_11446 →
  auxDef_13974 → AuxNs2421 → complexCardDef_11

structure AuxStruct193 : Prop where
  order : AuxNs6555
  aux_sym_9847 : auxDef_1316
  count : auxDef_5235
  aux_sym_5969 : AuxNs6366
  fld_818 : AuxNs6752
  theta : auxDef_11973
  zeros : complexDerivCardDef
  aux_sym_8186 : AuxNs544
  translation : AuxNs3688
  aux_sym_9637 : AuxNs511
  aux_sym_7691 : auxDef_13369
  aux_sym_9912 : AuxNs3062
  line : AuxNs3203
  distinct : zmodPrimeDef_5

theorem aux_lem_16386 (s : AuxStruct193) : auxDef_6928 := by
  intro p _ Λ A c T hp hΛ hc hA hT h_step_31635
  obtain ⟨η, θ, hθ⟩ := s.theta Λ
  obtain ⟨f, hf, aux_sym_1305, hper, h_step_26621⟩ := s.aux_sym_9912 Λ η θ hθ p A c _ hp hc hA h_step_31635
  have aux_sym_8186 := s.aux_sym_8186 s.zeros
  have := Fintype.ofFinite A
  have p1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (s.aux_sym_7691 s.order s.aux_sym_5969 (s.fld_818 s.aux_sym_5969) (s.aux_sym_9847 s.order) (s.count s.order) s.zeros aux_sym_8186
    (s.translation aux_sym_8186) (s.aux_sym_9637 s.order s.aux_sym_5969 aux_sym_8186) Λ η θ hθ _ T _ ![Λ.ω₁ / 2, Λ.ω₂ / 2] A
    (fun a i => aux_sym_728 Λ (a.1 i)) f hf aux_sym_1305 hper ((s.order _ _).1.2 fun v k hk => ?_)
    (fun a => ⟨a.1, a.2, fun i => by simp⟩) fun a b h => Subtype.ext (funext fun i => s.distinct p Λ _ _ (h i))).imp
    (fun h => ?_) fun h => ?_
  · exact (((s.aux_sym_5969 _).2 f ((aux_sym_8186 Λ η θ hθ _).1 f hf).1).2.2 v k).symm.trans (h_step_26621 v k (by omega))
  · rw [Nat.card_eq_fintype_card]
    exact h.trans (by nlinarith)
  · obtain ⟨ν, h₁, h₂⟩ := s.line p Λ A T _ hΛ hT h
    exact ⟨ν, h₁, h₂.trans (by omega)⟩

end AuxNs3019.AuxNs6114
