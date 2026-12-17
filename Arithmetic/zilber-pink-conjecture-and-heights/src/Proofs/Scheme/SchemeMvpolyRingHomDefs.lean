import Proofs.Scheme.SchemeDerivationMvpoly

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open MvPolynomial Filter aux_sym_9078.F
open aux_sym_2832 (aux_sym_332 aux_sym_4696 subfieldComplexDef_11)

structure AuxNs576 : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  aux_sym_1043 : Set A → Prop
  sp : A → Set A
  AuxStruct232 : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : AuxNs400 X θ 𝒯
  spec : Spec X θ aux_sym_1043 sp AuxStruct232 ζ
  alg : IsAlgebraic ℚ ζ
  orbit : AuxNs139 X θ sp AuxStruct232
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    AuxNs823 K d (θ p) → ¬ AuxNs156 X θ sp V p → AuxStruct232 (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ AuxNs39 X θ σ p p' ∧ Id c p'
attribute [instance] AuxNs576.fin
namespace AuxNs576
variable (S S' : AuxNs576)
abbrev aux_sym_3558 (W : Set S.A) : ℕ := dim S.X (aux_sym_4243 S.θ) W
def sd (p : S.A) : ℕ := S.aux_sym_3558 (S.sp p)
def aux_sym_7125 (p : S.A) : ℕ := aux_sym_332 aux_sym_4014 (S.θ p)
def AuxNs6770 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ mvpolyComplexCoeffDef_14 S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure AuxNs297 where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ subfieldComplexDef_11 aux_sym_4014 (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + aux_sym_332 (aux_sym_4696 aux_sym_4014 (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, aux_sym_2832.Over aux_sym_4014 f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.AuxNs6770 aux_sym_4014 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.aux_sym_7125 (p m) ≤ S.sd (p m) + S.aux_sym_7125 q
end AuxNs576
variable {ι : Type} (S : ι → AuxNs576) (a : ι)
def auxDef_2668 : Prop := ∀ V, aux_sym_223 (S a).X (mvpolyComplexCoeffDef_14 (S a).θ aux_sym_4014) V → auxDef_14139 (S a).X (aux_sym_4243 (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).AuxNs297 (S (b i))), ∀ p ∈ V, 0 < (S a).aux_sym_7125 p → ∃ i p' W,
    auxDef_14139 (S a).X (aux_sym_4243 (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).aux_sym_7125 p' = 0 ∧ 0 < (S a).aux_sym_3558 W ∧
      (S (b i)).sd p' + (R i).lam + (S a).aux_sym_7125 p ≤ (S a).sd p + (S a).aux_sym_3558 W
def aux_sym_7288 : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).AuxNs297 (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → AuxNs39 (S a).X (S a).θ σ p p₁ →
      AuxNs39 (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def aux_sym_5237 : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).aux_sym_7125 (e k p) = aux_sym_332 K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).AuxNs6770 K 𝒰 p q ∧ ∀ k, (S b).AuxNs6770 aux_sym_4014 𝒰 (fun m => e k (p m)) (e k q)
def auxDef_11668 : Prop := ∀ (ι : Type) (S : ι → AuxNs576), (∀ a, auxDef_2668 S a ∧ aux_sym_7288 S a) → ∀ a, (S a).Core
def auxDef_2580 : Prop := ∀ (ι : Type) (S : ι → AuxNs576) a, (∀ a, (S a).Core) → aux_sym_5237 S a → auxDef_7149 (S a).X (aux_sym_4243 (S a).θ) (S a).aux_sym_1043
end AuxNs1671
