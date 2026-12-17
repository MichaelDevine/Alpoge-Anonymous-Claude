import Proofs.MvPolynomial.MvpolyPolyPowerSeries22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure AuxNs2746 where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [aux_sym_2578 : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [aux_sym_8744 : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] AuxNs2746.r AuxNs2746.al AuxNs2746.aux_sym_2578 AuxNs2746.on AuxNs2746.aux_sym_8744
variable {p} (S : AuxNs2746 p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def AuxStruct196 {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace AuxNs2746
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def aux_sym_4831 (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def aux_sym_9729 (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, AuxStruct196 ε (ρ g - 1)
def aux_sym_2916 (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def AuxNs3605 (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.aux_sym_4831 N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    AuxStruct196 (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure aux_sym_6951 (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  aux_sym_9307 : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  aux_sym_4076 : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  aux_sym_10448 : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.aux_sym_4831 N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.aux_sym_4831 (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  aux_sym_638 : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.aux_sym_4831 S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.aux_sym_4831 ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end AuxNs2746
def auxDef_2306 (Q : ∀ {p : ℕ} [Fact p.Prime], AuxNs2746 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : AuxNs2746 p) ζ A,
  CompleteSpace S.Λ → S.aux_sym_6951 ζ A → Q S
def auxDef_6063 (Q : ∀ {p : ℕ} [Fact p.Prime] (S : AuxNs2746 p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := auxDef_2306 fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def normDef_9 : Prop := auxDef_2306 fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.aux_sym_4831 (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.aux_sym_4831 (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def auxDef_8501 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : AuxNs2746 p) ζ A, S.aux_sym_6951 ζ A → ∀ x, S.aux_sym_4831 ⊤ x → x ∈ closure {y | y ∈ A ∧ S.aux_sym_4831 ⊤ y}
def AuxNs474 : Prop := auxDef_6063 fun {p _} S κ _ _ ρ => S.aux_sym_9729 ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.aux_sym_2916 N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, AuxStruct196 r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, AuxStruct196 (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def auxDef_650 : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), AuxStruct196 r (U - 1) → ∃ B U' : Matrix κ κ A, AuxStruct196 (r * c) (B - 1) ∧ AuxStruct196 (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def matrixPrimeNormDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : AuxNs2746 p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → AuxStruct196 (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, AuxStruct196 ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    AuxStruct196 (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def auxDef_10863 : Prop := auxDef_2306 fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.aux_sym_9729 ρ → S.aux_sym_2916 N ρ → (∀ g ∈ N, AuxStruct196 ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.AuxNs3605 ρ Θ ∧ AuxStruct196 C Θ
def auxDef_9725 : Prop := auxDef_6063 fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ aux_sym_2771,
  S.AuxNs3605 ρ Θ → S.AuxNs3605 ρ' aux_sym_2771 → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = aux_sym_2771 * S.up T
def auxDef_12705 : Prop := auxDef_6063 fun S _ _ _ ρ => ∀ Θ g, S.aux_sym_2916 ⊤ ρ → S.AuxNs3605 ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def auxDef_7877 : Prop := auxDef_6063 fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.aux_sym_9729 ρ → S.aux_sym_2916 N ρ → S.AuxNs3605 ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' aux_sym_2771, S.aux_sym_9729 ρ' → S.aux_sym_2916 N ρ' → S.AuxNs3605 ρ' aux_sym_2771 → (∀ g ∈ N, AuxStruct196 δ (ρ' g - ρ g)) → AuxStruct196 ε (aux_sym_2771 - Θ)
def aux_sym_8415 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : AuxNs2746 p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.AuxNs3605 ρ Θ → S'.AuxNs3605 ρ' (Θ.map f)
def auxDef_4272 : Prop := auxDef_6063 fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.AuxNs3605 ρ (diagonal fun i => (w i : S.Λ))
def aux_sym_672 : Prop := auxDef_6063 fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.aux_sym_9729 ρ → S.aux_sym_2916 N ρ → S.AuxNs3605 ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def auxDef_13510 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : AuxNs2746 p) ζ, S.aux_sym_6951 ζ ⊤ → ∃ (S' : AuxNs2746 p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.aux_sym_6951 (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : AuxNs2746 p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open AuxNs2111 (aux_sym_5908 aux_sym_10408 complexDef_562 auxDef_12272 aux_sym_6963 AuxNs789 aux_sym_8586 aux_decl_331)
def auxDef_11659 : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : aux_sym_5908, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : aux_sym_5908, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure aux_sym_6412 (u : aux_sym_10408 p) (S : AuxNs2746 p) (ι : ℂ ≃+* S.Λ) (k : S.G →* aux_sym_5908) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  aux_sym_7594 : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, complexDef_562 (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  aux_sym_10587 : (∀ N ∈ S.𝒪, ∃ b, u.aux_sym_1701 b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.aux_sym_1701 b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def AuxNs6879 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p), (∀ σ : aux_sym_5908, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, complexDef_562 σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def auxDef_9620 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p), 2 < p → ∃ S ι k ζ A, aux_sym_6412 u S ι k ∧ S.aux_sym_6951 ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def auxDef_595 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : aux_sym_10408 p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def aux_sym_9152 : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def aux_sym_5986 : Set aux_sym_5908 := {σ | σ ∈ aux_sym_6963 e ∧ ∀ j, σ (t j) = t j}
def auxDef_2781 (Q : ∀ {p : ℕ} [Fact p.Prime] (u : aux_sym_10408 p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : aux_sym_10408 p) e t O, 2 < p → AuxNs2111.AuxNs4853 u e O → aux_sym_9152 u e t → Q u e t O
def auxDef_7142 : Prop := auxDef_2781 fun u e t _ => ∃ u' s, AuxNs789 u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def aux_sym_5720 : Prop := auxDef_2781 fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def AuxNs6120 : Prop := auxDef_2781 fun {p _} u e t O => ∀ u' s x (m : ℕ), AuxNs789 u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ aux_sym_5986 u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def AuxNs3713 : Prop := auxDef_2781 fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ aux_sym_5986 u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ aux_sym_5986 u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def auxDef_13919 : Prop := auxDef_2781 fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), AuxNs789 u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ aux_sym_5986 u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ aux_sym_5986 u e t, complexDef_562 (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ aux_sym_5986 u e t, complexDef_562 (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def AuxNs4222 {n : ℕ} (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) : Prop := aux_sym_8586 (aux_sym_6963 e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ aux_sym_6963 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def auxDef_12649 : Prop := auxDef_2781 fun {p _} u e _ O => ∀ n (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) (ε : ℝ), AuxNs4222 u e ρ → 0 < ε → ∀ h ∈ aux_sym_6963 e, ¬ AuxStruct196 ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ aux_sym_6963 e, AuxStruct196 ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def ringHomAlgHomComplexDef_2 : Prop := auxDef_2781 fun {p _} u e t O => ∀ n (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]) u' s, AuxNs4222 u e ρ → AuxNs789 u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : AuxNs2746 p) (k : S.G →* aux_sym_5908), (∃ ζ A, S.aux_sym_6951 ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = aux_sym_5986 u e t ∧ (S.aux_sym_9729 fun g => aux_decl_331 (ρ (k g))) ∧
    ∀ (u₀ : aux_sym_10408 p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), aux_sym_6412 u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def auxDef_4703 : Prop := matrixPrimeNormDef → normDef_9
def auxDef_10478 : Prop := normDef_9 → AuxNs474 → auxDef_650 → matrixPrimeNormDef → auxDef_10863
def auxDef_1716 : Prop := normDef_9 → auxDef_9725
def auxDef_814 : Prop := auxDef_9725 → auxDef_12705
def auxDef_2835 : Prop := auxDef_10863 → auxDef_9725 → auxDef_7877
def auxDef_2392 : Prop := auxDef_10863 → auxDef_9725 → aux_sym_672
def auxDef_3620 : Prop := auxDef_11659 → AuxNs6879 → auxDef_9620
def auxDef_5053 : Prop := AuxNs6879 → aux_sym_5720
def aux_decl_621 : Prop := aux_sym_5720 → auxDef_595 → AuxNs6120
def auxDef_4076 : Prop := auxDef_11659 → AuxNs6879 → aux_sym_5720 → auxDef_13919
def auxDef_10813 : Prop := auxDef_13510 → AuxNs6879 → auxDef_595 → aux_sym_5720 → AuxNs6120 → AuxNs3713 → auxDef_13919 → auxDef_12649 → ringHomAlgHomComplexDef_2
def auxDef_13302 : Prop := auxDef_10863 → auxDef_9725 → auxDef_12705 → auxDef_7877 → aux_sym_8415 → auxDef_4272 → aux_sym_672 → AuxNs6879 → auxDef_9620 → auxDef_7142 → ringHomAlgHomComplexDef_2 → AuxNs2111.primeDef_57
def auxDef_5550 : Prop := auxDef_8501 → AuxNs6879 → auxDef_9620 → AuxNs2111.primeComplexDef_7
end aux_sym_6671.AuxNs3605
