import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22
import Proofs.Matrix.MatrixDetTrace6

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev AuxStruct297 := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := aux_sym_3628 g × (aux_sym_6975 g → ℝ) × (Fin n → ℂ)
abbrev AuxStruct245 (g M n : ℕ) := (aux_sym_6119 g M × aux_sym_6119 g M) ⊕ (aux_sym_6119 g M × aux_sym_6119 g M) ⊕ Fin n
def complexSumDef_17 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def aux_sym_10735 (M : ℕ) (τ : aux_sym_3628 g) (p : aux_sym_6975 g → ℝ) (c : aux_sym_6119 g M) : ℂ := complexSumDef_17 τ (fun i => ((c i : ℕ) : ℚ) / M) (aux_sym_5201 τ p)
def co (M : ℕ) (x : Y g n) : AuxStruct245 g M n → ℂ
  | .inl c => aux_sym_9136 M x.1 c.1 / aux_sym_9136 M x.1 c.2
  | .inr (.inl c) => aux_sym_10735 M x.1 x.2.1 c.1 / aux_sym_10735 M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def aux_sym_9820 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev aux_sym_8656 (g M n : ℕ) := aux_sym_6119 g M ⊕ aux_sym_6119 g M ⊕ Fin n
def mvpolyComplexCoeffDef_12 {M : ℕ} (K : AuxStruct297) (F : MvPolynomial (aux_sym_8656 g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def aux_sym_1908 {M : ℕ} (𝒢 : Set (MvPolynomial (aux_sym_8656 g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ aux_sym_5808 g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (aux_sym_9136 M x.1) (Sum.elim (aux_sym_10735 M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def complexDef_504 (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', aux_sym_5201 x.1 p' = aux_sym_5201 x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure aux_sym_9049 (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (aux_sym_6975 g → ℚ)
  v₀ : aux_sym_6975 g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev aux_sym_9049.aux_sym_5368 (D : aux_sym_9049 g n) : Submodule ℝ (aux_sym_6975 g → ℝ) := submoduleDef_84 ℝ (D.B : Set (aux_sym_6975 g → ℚ))
abbrev aux_sym_9049.aux_sym_2594 (D : aux_sym_9049 g n) : Submodule ℂ (Fin n → ℂ) := submoduleDef_84 ℂ (D.L : Set (Fin n → ℚ))
def aux_sym_9049.AuxNs149 (D : aux_sym_9049 g n) : Prop := auxDef_7669 D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def aux_sym_9049.aux_sym_94 (D : aux_sym_9049 g n) : Set (Y g n) := {x | x.1 ∈ aux_sym_108 D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.aux_sym_5368 ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.aux_sym_2594}
def aux_sym_218 (x : Y g n) : Set (Y g n) := {x' | ∀ D : aux_sym_9049 g n, D.AuxNs149 → x ∈ D.aux_sym_94 → x' ∈ D.aux_sym_94}
def aux_sym_9049.AuxStruct232 (D : aux_sym_9049 g n) (N : ℕ) : Prop := AuxNs313 (D.𝔥 : Set (AuxNs196 g ℚ)) N ∧
  (∃ P : AuxNs196 g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, aux_sym_345 P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, aux_sym_345 P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def aux_sym_270 (x : Y g n) (X : ℝ) : Prop := ∃ (D : aux_sym_9049 g n) (N : ℕ), D.AuxNs149 ∧ D.aux_sym_94 = aux_sym_218 x ∧ D.AuxStruct232 N ∧ (N : ℝ) ≤ X
def aux_sym_9049.aux_sym_7106 (D : aux_sym_9049 g n) (x : Y g n) : Prop := D.AuxNs149 ∧ aux_sym_5787 D.𝔥 x.1 ∧ (∀ b ∈ D.aux_sym_5368, aux_sym_822 x.1 *ᵥ b ∈ D.aux_sym_5368) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.aux_sym_5368
def aux_sym_9049.auxDef_12981 (D : aux_sym_9049 g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ aux_sym_179 D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.aux_sym_5368 ∧ x'.2.2 - x.2.2 ∈ D.aux_sym_2594}
def aux_sym_352 (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : AuxStruct245 g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ aux_sym_5808 g ∧ co M x = ξ
def aux_sym_4453 (M : ℕ) (X : ℝ) (ξ aux_sym_444 : AuxStruct245 g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M aux_sym_444 x' ∧
  ∃ (D : aux_sym_9049 (g + g) (n + n)) (N : ℕ), D.AuxNs149 ∧ D.AuxStruct232 N ∧ (N : ℝ) ≤ X ∧ aux_sym_352 x x' ∈ D.aux_sym_94 ∧
    ∀ x'', aux_sym_352 x x'' ∈ D.aux_sym_94 → x'' ∈ aux_sym_218 x'
def aux_sym_7984 (M : ℕ) (𝒩 : Set (aux_sym_9049 g n)) (ξ : AuxStruct245 g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.aux_sym_7106 x ∧
  D.auxDef_12981 x ⊆ aux_sym_218 x ∧ ∃ x' ∈ D.auxDef_12981 x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def aux_sym_8668 (K : AuxStruct297) (ξ : κ → ℂ) : Set (κ → ℂ) := {aux_sym_444 | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ aux_sym_444 = fun i => σ (ξ i)}
def ht {k : AuxStruct297} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def finrankLogDef_3 (k : AuxStruct297) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def AuxNs3849 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def aux_sym_7418 (k : AuxStruct297) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def complexDef_221 (ξ aux_sym_444 : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, AuxNs3849 O σ ∧ aux_sym_444 = fun i => σ (ξ i)
end
def aux_sym_9380 {M : ℕ} (ξ : AuxStruct245 g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def finrankComplexDef_4 : Prop := ∀ g n, AuxNs1460 fun M => ∀ (K : AuxStruct297) [NumberField K] (𝒢 : Set (MvPolynomial (aux_sym_8656 g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, mvpolyComplexCoeffDef_12 K F) → ∃ (c κ : ℕ) (𝒩 : Set (aux_sym_9049 g n)), 𝒩.Finite ∧ ∀ x ∈ aux_sym_1908 𝒢, ∀ (k : AuxStruct297) [NumberField k],
    (∀ i, co M x i ∈ k) → complexDef_504 (aux_sym_1908 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({aux_sym_444 ∈ aux_sym_8668 K (co M x) | aux_sym_4453 M X (co M x) aux_sym_444}.ncard : ℝ) ≤ C ε * X ^ ε) →
      aux_sym_270 x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ aux_sym_444 ∈ aux_sym_8668 K (co M x), aux_sym_7984 M 𝒩 aux_sym_444

def auxDef_11107 : Prop := ∀ (K : AuxStruct297) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : AuxStruct297) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = aux_sym_8668 K ξ \ {ξ} →
  (∀ aux_sym_444 ∈ T, ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → (∀ i, aux_sym_444 i ∈ k') → aux_sym_7418 k' (complexDef_221 ξ aux_sym_444) (lam aux_sym_444)) →
    finrankLogDef_3 k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ aux_sym_444 ∈ T, lam aux_sym_444
def aux_sym_2880 : Prop := ∀ g n, AuxNs1460 fun M => ∀ (K : AuxStruct297) [NumberField K] (𝒢 : Set (MvPolynomial (aux_sym_8656 g M n) ℂ)),
  (∀ F ∈ 𝒢, mvpolyComplexCoeffDef_12 K F) → ∃ C : ℝ, ∀ x ∈ aux_sym_1908 𝒢, ∀ (k : AuxStruct297) [NumberField k] (y : AuxStruct245 g M n → k) (t : ℝ), K ≤ k → aux_sym_9820 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → complexDef_504 (aux_sym_1908 𝒢) x → aux_sym_7418 k (aux_sym_9380 (co M x)) t → ht y ≤ C * (finrankLogDef_3 k + t + Module.finrank ℚ k)
def numberFieldComplexDef_8 : Prop := ∀ g n, AuxNs1460 fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (aux_sym_9049 g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (aux_sym_444 : AuxStruct245 g M n → ℂ) (k : AuxStruct297) [NumberField k] (y : AuxStruct245 g M n → k), x.1 ∈ aux_sym_5808 g → aux_sym_9820 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, aux_sym_444 i ∈ k) →
    aux_sym_7418 k (fun O => complexDef_221 (co M x) aux_sym_444 O ∧ (aux_sym_444 ≠ co M x ∨ aux_sym_9380 aux_sym_444 O)) (ht y / A + A ^ c) ∨
      aux_sym_7984 M 𝒩 aux_sym_444 ∧ aux_sym_4453 M (A ^ c) (co M x) aux_sym_444
def aux_sym_2594 : Prop := ∀ g n, AuxNs1460 fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : AuxStruct297) [NumberField k] (y : AuxStruct245 g M n → k),
  x.1 ∈ aux_sym_5808 g → (∀ i, (y i : ℂ) = co M x i) → aux_sym_270 x ((Module.finrank ℚ k + ht y + 2) ^ c)
def auxDef_13326 : Prop := auxDef_11107 → aux_sym_2880 → numberFieldComplexDef_8 → aux_sym_2594 → finrankComplexDef_4

def numberFieldFinrankComplexDef : Prop := ∀ g, AuxNs1460 fun M => ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g, ∀ (k : AuxStruct297) [NumberField k] (y : aux_sym_6119 g M × aux_sym_6119 g M → k),
  aux_sym_9820 M ∈ k → (∀ c, (y c : ℂ) = aux_sym_9136 M τ c.1 / aux_sym_9136 M τ c.2) → ht y ≤ C * (finrankLogDef_3 k + Module.finrank ℚ k)
def ringHomComplexDef_34 (σ : ℂ ≃+* ℂ) (τ τ' : aux_sym_3628 g) (u : ℕ → AuxNs196 g ℤ) (p p' : aux_sym_6975 g → ℝ) (c : ℕ → aux_sym_6975 g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : aux_sym_6975 g → ℤ,
    σ (complexSumDef_17 τ (fun i => (a i : ℚ) / N) (aux_sym_5201 τ fun i => j * p i / N)) =
      s * complexSumDef_17 τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (aux_sym_5201 τ' fun i => j * (p' i + c N' i) / N)
def auxDef_1639 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → (∀ p, ∃ p' c, ringHomComplexDef_34 σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, ringHomComplexDef_34 σ τ τ' u p p' c → ringHomComplexDef_34 σ τ τ' u q q' e → ringHomComplexDef_34 σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : AuxNs196 g ℤ) p p' c, aux_sym_822 τ * toR (aux_sym_345 φ) = toR (aux_sym_345 φ) * aux_sym_822 τ → aux_sym_5838 u u (aux_sym_345 φ) (aux_sym_345 φ') →
    ringHomComplexDef_34 σ τ τ' u p p' c → ringHomComplexDef_34 σ τ τ' u (toR (aux_sym_345 φ) *ᵥ p) (toR (aux_sym_345 φ') *ᵥ p') fun N => φ' *ᵥ c N
def auxDef_3079 (M : ℕ) (k : AuxStruct297) (τ : aux_sym_3628 g) (p : aux_sym_6975 g → ℝ) : Prop := ∀ c c', aux_sym_10735 M τ p c / aux_sym_10735 M τ p c' ∈ k
def auxDef_146 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ (k : AuxStruct297) [NumberField k] (y : aux_sym_6119 g M × aux_sym_6119 g M → k),
  aux_sym_9820 M ∈ k → (∀ c, (y c : ℂ) = aux_sym_9136 M τ c.1 / aux_sym_9136 M τ c.2) → ∃ (G : AddSubgroup (aux_sym_6975 g → ℝ)) (q : (aux_sym_6975 g → ℝ) → ℝ),
    (∀ p, auxDef_3079 M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : aux_sym_6119 g M × aux_sym_6119 g M → k), (∀ c, (z c : ℂ) = aux_sym_10735 M τ p c.1 / aux_sym_10735 M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : AuxNs196 g ℤ, aux_sym_822 τ * toR (aux_sym_345 φ) = toR (aux_sym_345 φ) * aux_sym_822 τ → ∀ p ∈ G, toR (aux_sym_345 φ) *ᵥ p ∈ G ∧
      q (toR (aux_sym_345 φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : aux_sym_6975 g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end aux_sym_2832.aux_sym_7288
