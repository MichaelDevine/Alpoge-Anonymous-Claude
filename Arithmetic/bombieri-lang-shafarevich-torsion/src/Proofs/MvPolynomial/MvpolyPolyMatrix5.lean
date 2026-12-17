import Proofs.General.Subgroup
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolySubfieldComplexDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U
open aux_sym_9078 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def aux_sym_120 (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def aux_sym_3452 (τ : Fin j → aux_sym_3628 g) : aux_sym_3628 (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def aux_sym_3382 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (aux_sym_3628 g)) : Prop := auxDef_14139 (complexDef_327 M) W
abbrev aux_sym_3558 (M : ℕ) (W : Set (aux_sym_3628 g)) : ℕ := dim (complexDef_327 M) W
abbrev aux_sym_3724 (M : ℕ) (W : Set (aux_sym_3628 g)) : ℤ := aux_sym_3781 (complexDef_327 M) (aux_sym_472 g M) W
abbrev aux_sym_4123 (M : ℕ) (V W : Set (aux_sym_3628 g)) : Prop := auxDef_1201 (complexDef_327 M) (aux_sym_472 g M) V W
def AuxNs34 (g M : ℕ) : Prop := AuxNs5727 g M (aux_sym_1465 g M) ∧ ringHomComplexDef_52 g M
def complexDef_662 (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (aux_sym_3628 g), complexDef_231 K M δ V →
  {W | aux_sym_4123 M V W}.Finite ∧ {W | aux_sym_4123 M V W}.ncard ≤ ω ∧ ∀ W, aux_sym_4123 M V W → mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M W) ω W
def AuxNs4005 (M D : ℕ) (V : Set (aux_sym_3628 g)) : Prop := ∃ Θ : MvPolynomial (aux_sym_6119 g M) ℂ, AuxNs781 Set.univ D Θ ∧
  (∃ τ ∈ V, eval (aux_sym_9136 M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → aux_sym_3724 M W < aux_sym_3724 M V → ∀ τ ∈ W, eval (aux_sym_9136 M τ) Θ = 0
def AuxStruct114 (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def AuxNs4059 : Prop := ∀ g j, (∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ aux_sym_5808 g) → aux_sym_3452 τ ∈ aux_sym_5808 (j * g) ∧
    ∀ M c, aux_sym_9136 M (aux_sym_3452 τ) c = ∏ i, aux_sym_9136 M (τ i) (c ∘ Sum.map (aux_sym_120 i) (aux_sym_120 i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → AuxNs196 g R) →ₐ[R] AuxNs196 (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, aux_sym_2941 (φ R A) ↔ ∀ i, aux_sym_2941 (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ aux_sym_5808 g) → aux_sym_822 (aux_sym_3452 τ) = φ ℝ fun i => aux_sym_822 (τ i)) ∧
  ∀ γ : Fin j → aux_sym_5458 g, ∃ γ' : aux_sym_5458 (j * g), ∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ aux_sym_5808 g) →
    aux_sym_47 γ'.1 (aux_sym_3452 τ) = aux_sym_3452 fun i => aux_sym_47 (γ i).1 (τ i)
def AuxStruct134 : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → aux_sym_3628 g), aux_sym_5787 𝔩 τ₀ → (∀ i, p i ∈ aux_sym_179 𝔩 τ₀) →
  sd (aux_sym_3452 p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (aux_decl_364 (p i)) (p i))
def auxDef_9967 : Prop := ∀ g j M (V : Set (aux_sym_3628 g)) (p : Fin j → aux_sym_3628 g) (k : ℕ), AuxNs34 g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, aux_sym_5787 𝔩 τ → V ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ) → k ≤ aux_sym_5355 𝔩 τ) →
  (∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ V) → aux_sym_3452 τ ∈ aux_sym_3023 M (aux_sym_3452 p)) → j * k ≤ sd (aux_sym_3452 p)
def aux_sym_8992 : Prop := ∀ g j M (W : Fin j → Set (aux_sym_3628 g)) (K : Subfield ℂ), AuxNs34 g M → AuxNs34 (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → aux_sym_3628 g, (∀ i, p i ∈ W i ∧ W i ⊆ F.aux_decl_367 (aux_sym_5808 g) (aux_sym_9136 M) K (p i)) ∧
    (∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ W i) → aux_sym_3452 τ ∈ F.aux_decl_367 (aux_sym_5808 (j * g)) (aux_sym_9136 M) K (aux_sym_3452 p)) ∧
    ∑ i, aux_sym_3558 M (W i) ≤ aux_sym_3558 M (F.aux_decl_367 (aux_sym_5808 (j * g)) (aux_sym_9136 M) K (aux_sym_3452 p))
def AuxNs4361 : Prop := ∀ g M ω R (W : Set (aux_sym_3628 g)), AuxNs34 g M → aux_sym_6058 R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M W) ω W → complexDef_231 Set.univ M (E 1 R) W
def aux_sym_4376 : Prop := ∀ g j M μ δ ω R (V : Set (aux_sym_3628 g)), AuxNs34 g M → AuxNs34 (j * g) M → aux_sym_6058 R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → complexDef_662 aux_sym_3382 (j * g) M δ ω →
  mvpolyComplexDef_10 aux_sym_3382 M (μ + j * aux_sym_3558 M V) δ (aux_sym_3452 '' {τ : Fin j → aux_sym_3628 g | ∀ i, τ i ∈ V}) → AuxNs4005 M (E 2 R) V
def auxDef_10667 : Prop := AuxNs4059 → AuxStruct134 → auxDef_9967 → aux_sym_8992 → AuxNs4361 → aux_sym_4376
def aux_sym_5566 : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → AuxStruct114 K T 1 r) ∧ (AuxStruct114 K S c r →
  (∀ S' ⊆ S, AuxStruct114 K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → AuxStruct114 K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    AuxStruct114 K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def AuxNs2474 : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : aux_sym_6119 g M, ∃ c' : aux_sym_6119 g M', ∀ τ, aux_sym_9136 M τ c = aux_sym_9136 M' τ c') ∧
  ∀ x : aux_sym_6119 g M', ∃ (k : (aux_sym_6975 g → Fin 2) → ℕ) (a : (aux_sym_6975 g → Fin 2) → aux_sym_6119 g M') (b : (aux_sym_6975 g → Fin 2) → aux_sym_6119 g M), ∀ τ ∈ aux_sym_5808 g,
    2 ^ g * aux_sym_9136 M' τ x ^ 4 = ∑ m, aux_sym_9820 M' ^ k m * (aux_sym_9136 M' τ (a m) * aux_sym_9136 M τ (b m) ^ 3)
def AuxNs4880 : Prop := ∀ g M M' (V : Set (aux_sym_3628 g)), AuxNs34 g M → AuxNs34 g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  aux_sym_1032 (aux_sym_472 g M) V' = V ∧ aux_sym_3558 M' V' = aux_sym_3558 M V ∧ aux_sym_3724 M' V' = aux_sym_3724 M V
def aux_decl_899 : Prop := AuxNs2474 → AuxNs4880
def auxDef_3026 : Prop := AuxNs4059 → auxDef_9967
def auxDef_7695 : Prop := AuxNs4059 → AuxStruct134
def aux_decl_589 : Prop := AuxNs4059 → aux_sym_8992
def aux_sym_255 (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def AuxNs3165 : Prop := ∀ g j M M' e R (V V' : Set (aux_sym_3628 g)), AuxNs34 g M → AuxNs34 g M' → AuxNs34 (j * g) M' → M ∣ M' → aux_sym_6058 R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → aux_sym_255 g M e ≤ R → Sub M V → Sub M' V' → aux_sym_1032 (aux_sym_472 g M) V' = V → mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M V) e V →
  mvpolyComplexDef_10 aux_sym_3382 M' (aux_sym_255 g M e + j * aux_sym_3558 M V) (E 1 R) (aux_sym_3452 '' {τ : Fin j → aux_sym_3628 g | ∀ i, τ i ∈ V'})
def auxDef_13047 : Prop := AuxNs4059 → aux_sym_8992 → aux_sym_5566 → AuxNs2474 → AuxNs3165
def AuxNs5791 : Prop := ∀ g M M' e R (V V' : Set (aux_sym_3628 g)), AuxNs34 g M → AuxNs34 g M' → M ∣ M' → aux_sym_6058 R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → aux_sym_1032 (aux_sym_472 g M) V' = V → aux_sym_3724 M' V' = aux_sym_3724 M V → mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M V) e V → AuxNs4005 M' R V' →
  AuxNs4005 M (E 1 R) V
def auxDef_2292 : Prop := aux_sym_5566 → AuxNs2474 → AuxNs4880 → AuxNs5791
def AuxNs6788 : Prop := ∀ g M b (f : ℕ → ℕ), AuxNs34 g M → AuxNs2930 g M b → aux_sym_6058 b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (aux_sym_3628 g)), Sub M V → mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M V) (e : ℕ) V → AuxNs4005 M (f e) V) →
  ∀ δ, complexDef_662 Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def auxDef_13030 : Prop := (∀ g M δ, 0 < M → aux_sym_5807 g ∣ M → AuxNs34 g M ∧ AuxNs2930 g M (aux_sym_10288 M) ∧ complexDef_662 aux_sym_3382 g M δ (aux_sym_1797 g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), AuxNs34 g M → (∀ δ, complexDef_662 Set.univ g M δ (C δ)) → AuxNs6479 g M fun δ => C δ ^ 2
def auxDef_6280 : Prop := aux_sym_4376 → AuxNs4880 → AuxNs3165 → AuxNs5791 → AuxNs6788 → auxDef_13030 → auxDef_3690

end aux_sym_3620.U
