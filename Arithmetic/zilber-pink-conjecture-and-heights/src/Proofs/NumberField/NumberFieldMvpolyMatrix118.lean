import Proofs.MvPolynomial.MvpolyMatrixDet46
import Proofs.NumberField.NumberFieldMvpolyMatrix131

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 complexExpDef_3 aux_sym_907 aux_sym_81 aux_sym_68 AuxStruct302 AuxNs457 auxDef_9977 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def submonoidPrimeDef_2 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → aux_sym_9078.aux_sym_6091.auxDef_8998 y → 2 ≤ B → (∀ k γ, AuxNs457 A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, aux_sym_907 K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure ComplexSumStruct {G : Type} [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) (π : Bool → G →* aux_sym_5458 g) (𝒯 : Set (Bool → aux_sym_3628 (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ aux_sym_10858 g r
  aux_sym_5410 : ∀ j γ, AuxNs3229 (ρ j γ) ∧ (π j γ).1 = aux_sym_8626 (ρ j γ).1
  aux_sym_472 : ∀ γ, ∀ T ∈ 𝒯, (fun j => aux_sym_47 (ρ j γ).1 (T j)) ∈ 𝒯
  pure : AuxStruct302 π ((fun T j => aux_sym_358 (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : AuxNs196 (aux_sym_4202 g r) ℚ, auxDef_2505 Y →
    let D := aux_sym_8744 (aux_sym_2836 (T false) (T true)) - aux_sym_8744 (aux_sym_2836 (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (aux_sym_345 (aux_sym_5776 (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      aux_sym_345 (aux_sym_5776 (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def auxDef_10840 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (𝔲 : Sub r), ComplexSumStruct ρ π 𝒯 → aux_sym_9860 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, aux_sym_345 (ρ true γ).1 * A * aux_sym_345 (ρ true γ)⁻¹.1 ∈ aux_sym_10014 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_5787 𝔞 (T true)) ∧ aux_sym_2832.aux_sym_179 𝔞 (s true) ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 (s true)) (s true) ∧
    ∀ A, auxDef_2505 A → A ∈ (aux_sym_10014 𝔲 (s true)).normalizer → A ∈ aux_sym_10014 𝔲 (s true)
def auxDef_11659 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (𝔲 : Sub r) b, ComplexSumStruct ρ π 𝒯 → aux_sym_9860 𝔲 →
  b ∈ aux_sym_10858 g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (s true)) (aux_sym_10014 𝔲 (s true))) →
    ∀ T ∈ 𝒯, aux_sym_8744 (T true) - aux_sym_8744 (T false) ∈ aux_sym_13 (aux_sym_10014 𝔲 (s true))
def auxDef_5074 : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : aux_sym_5458 (g + r)) (N : ℕ) t, ComplexSumStruct ρ π 𝒯 → aux_sym_9860 𝔲 → AuxNs3229 κ → aux_sym_5701 Y κ.1 → b ∈ aux_sym_10858 g r →
  (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) N →
  AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, aux_sym_9078.aux_sym_8668 (aux_sym_345 (ρ true γ * κ * (ρ false γ)⁻¹).1) (aux_sym_10014 𝔲 (s false)) (aux_sym_10014 𝔲 (s true))) →
    ∀ α : Bool → aux_sym_5458 (g + r), (∀ j, AuxNs3229 (α j)) → (α true)⁻¹ * κ * α false ∈ aux_sym_5353 g r M →
      AuxStruct21 (M := M) 𝔲 N B (aux_sym_47 (α false)⁻¹.1 (s false)) (aux_sym_47 (α true)⁻¹.1 (s true)) (.inl t)
def auxDef_12274 : Prop := ∀ g (𝔥 : Lie g) (τ : aux_sym_3628 g) (ν : AuxNs196 g ℚ), aux_sym_9078.aux_sym_7570 𝔥 τ → ν ∈ 𝔥.normalizer → aux_sym_2941 ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : AuxNs196 g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → aux_sym_9078.aux_decl_364 τ ≤ 𝔞.normalizer → aux_sym_9078.aux_sym_5355 𝔥 τ = aux_sym_9078.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (AuxNs196 g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (aux_sym_6975 g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', aux_sym_9078.aux_sym_7570 𝔥 τ' → 0 < aux_sym_9078.aux_sym_5355 𝔰 τ' ∧ ∀ Y ∈ aux_sym_4713 𝔥 ⊓ aux_sym_19 τ', toR ε * Y ∈ aux_sym_4713 𝔰
def auxDef_8396 : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (R : G) (N : ℕ), ComplexSumStruct ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → aux_sym_2941 ((ρ true R).1 - 1) → aux_sym_8626 (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) N → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, aux_sym_345 ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (aux_sym_10014 (submoduleDef_146 r) (s true)).normalizer) → auxDef_13032 ((N + 2) ^ c) (s true)
def aux_sym_9431 {d e : Type} (S : Set (aux_sym_953 (aux_sym_4202 g r) d e)) : Set (Bool → aux_sym_3628 (g + r)) := (fun p j => aux_sym_2646 j p.2.1) '' S
def mvpolySubmonoidOptionDef : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (aux_sym_4202 g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  aux_sym_8690 c₀ X h S Γ ρ → ∃ s y n β aux_sym_5201 T π, ∃ (A : Set Γ) (α : Bool → aux_sym_5458 (g + r)), aux_sym_4373 (mvpolyComplexDef_27 h) S Γ ρ X s y n β aux_sym_5201 T ∧
    ComplexSumStruct ρ π (aux_sym_9431 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, AuxNs3229 (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      aux_sym_5701 (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ aux_sym_5701 (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : aux_sym_5458 (g + r)) b, AuxNs3229 κ → complexTendstoNhdsDef (fun u => aux_sym_2646 false (β i u).1) b → complexTendstoNhdsDef (fun u => aux_sym_2646 true (β i u).1) (aux_sym_47 κ.1 b) →
      aux_sym_5701 (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ aux_sym_9431 S, aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (X ^ c) ∧
      AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_2836 (aux_sym_47 (α false).1 (a false)) (aux_sym_47 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ aux_sym_9431 S, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_2836 (a false) (a true))) (aux_sym_2836 (P false) (P true))
def auxDef_4785 : Prop := aux_sym_9078.aux_sym_6091.auxDef_10135 → aux_sym_9078.aux_sym_6091.auxDef_12405 → auxDef_8349 → auxDef_5463 → submonoidPrimeDef_2 → auxDef_5074 → auxDef_8396 → mvpolySubmonoidOptionDef → mvpolyFinrankPrimeDef_2

def aux_sym_10314 : Prop := ∀ (k : AuxStruct297) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, aux_sym_7418 k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      aux_sym_7418 k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → aux_sym_7418 k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → aux_sym_7418 k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : AuxStruct297) [NumberField k'] P t (e : ℕ), k ≤ k' → (aux_sym_7418 k P t → aux_sym_7418 k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → aux_sym_7418 k' P t → aux_sym_7418 k P (e * t))
def numberFieldRingHomAlgHomDef_14 : Prop := ∀ (k : AuxStruct297) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  aux_sym_7418 k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def complexDef_564 : Prop := ∀ g M, Lw g M → ∀ r (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : aux_sym_6554 r → aux_sym_6119 g M) (κ : AuxNs4330 r ℚ) (a : aux_sym_9930 r → ℤ), aux_sym_7939 M T k y → O.valuation (M : ℂ) = 1 → complexDef_463 M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (aux_sym_2832.co M T (o, c')) ≤ O.valuation (aux_sym_2832.co M T (o, c o))) →
  (∀ o, aux_sym_7848 κ o = a o ∧ O.valuation (aux_sym_2832.co M T (some o, c (some o)) / aux_sym_2832.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    aux_sym_241 0 0 0 κ ∈ aux_sym_2832.aux_decl_364 T
def auxDef_14249 : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), aux_sym_9860 𝔲 → ∀ T ∈ aux_sym_10858 g r, auxDef_13032 X T → auxDef_12950 𝔲 (⌊(X + 2) ^ c⌋₊) T
def numberFieldFinrankRingHomDef_39 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, 2 ≤ X →
  aux_sym_7939 M T k y → auxDef_13032 X T → ∃ g₀ < g, ∃ (T₀ : aux_sym_3628 (g₀ + r)) (aux_sym_2540 : Sub r) (k₀ : AuxStruct297) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ aux_sym_7939 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ aux_sym_9860 aux_sym_2540 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_step_15948 𝔲 (Y : ℝ), aux_sym_9860 𝔲 → σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' →
      F.AuxNs39 (aux_sym_10858 g₀ r) (aux_sym_2832.co M) σ T₀ h_step_15948 → auxDef_11161 (𝔲 ⊔ aux_sym_2540) Y h_step_15948 T₀ → auxDef_11161 𝔲 ((X + Y) ^ c) T' T
def aux_sym_4504 : Prop := ∀ g, AuxNs1460 (Lw g)
def auxDef_10554 : Prop := aux_sym_4504 → aux_sym_10314 → complexDef_564 → aux_sym_10729 → aux_sym_7922 → auxDef_13014 → finrankComplexIInfDef → finrankComplexDef_5 → auxDef_5463 → submoduleSumDef_6 → auxDef_13753 → auxDef_11590
def auxDef_3027 : Prop := aux_sym_4504 → aux_sym_10314 → aux_sym_5553 → auxDef_1748 → auxDef_14249 → numberFieldFinrankRingHomDef_39 → auxDef_11590 → numberFieldDef_75 → auxDef_3423
end aux_sym_2832.aux_sym_7288
