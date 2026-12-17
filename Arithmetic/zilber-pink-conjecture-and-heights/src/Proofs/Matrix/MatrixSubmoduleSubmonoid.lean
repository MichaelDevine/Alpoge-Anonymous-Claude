import Proofs.MvPolynomial.MvpolyMatrixSubmonoid
import Proofs.NumberField.NumberFieldMvpolyMatrix118
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_decl_967 (lam : ℝ) (w : complexDef_360 (g + r)) : aux_sym_3628 (g + r) := sym w + aux_sym_161 g (-((lam : ℂ) * I) • (1 : aux_sym_3628 r))
structure SubmoduleSubmonoidComplexStruct {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* aux_sym_5458 (g + r)) (π : Γ →* aux_sym_5458 g) (𝒯 : Set (aux_sym_3628 (g + r))) (A : Set Γ)
    (a : aux_sym_10005 (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ aux_sym_10858 g r
  aux_sym_5410 : ∀ γ, AuxNs3229 (ρ γ) ∧ (π γ).1 = aux_sym_8626 (ρ γ).1
  aux_sym_472 : ∀ γ, ∀ T ∈ 𝒯, aux_sym_47 (ρ γ).1 T ∈ 𝒯
  pure : AuxStruct302 (fun _ => π) ((fun T _ => aux_sym_358 T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (AuxNs196 (g + r) ℚ), (∀ x ∈ U, auxDef_2505 x ∧ ∀ γ, aux_sym_345 (ρ γ).1 * x * aux_sym_345 (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (aux_sym_8744 T - aux_sym_8744 T') * toC x - toC x * (aux_sym_8744 T - aux_sym_8744 T') ∈ aux_sym_9204 ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (ρ γ)))
  aux_sym_6827 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → aux_decl_967 lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ (aux_decl_967 lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def auxDef_993 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : aux_sym_5458 (g + r)),
  SubmoduleSubmonoidComplexStruct c₀ ρ π 𝒯 A a lam Y → AuxNs3229 δ → aux_sym_5701 (Real.exp Y) (aux_sym_10930 (auxDef_2809 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_47 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ T) P

def auxDef_8500 : Prop := ∀ g r, ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ T) T ∧ aux_sym_2832.aux_sym_179 (aux_sym_10014 ⊥ T) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 ⊥ T) T ∧
  (∀ A, auxDef_2505 A → A ∈ (aux_sym_10014 ⊥ T).normalizer → A ∈ aux_sym_10014 ⊥ T) ∧
  ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) (aux_sym_10014 ⊥ T) (aux_sym_10014 ⊥ (aux_sym_47 γ.1 T))
def aux_sym_1455 (B : ℝ) (T : aux_sym_3628 (g + r)) : Prop := aux_sym_5701 B (aux_sym_822 (aux_sym_358 T)) ∧ aux_sym_5701 B (aux_sym_4028 T) ∧ aux_sym_5701 B (aux_sym_9323 T)
def auxDef_9806 : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ aux_sym_7103 (g + r), aux_decl_967 lam w ∈ aux_sym_10858 g r ∧
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → aux_decl_967 lam (auxDef_2809 γ w) = aux_sym_47 γ.1 (aux_decl_967 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → aux_sym_5701 B (aux_sym_10930 w) → aux_sym_5701 (B ^ c) (aux_decl_967 lam w) ∧ aux_sym_1455 (B ^ c) (aux_decl_967 lam w)
def aux_sym_5883 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ aux_sym_10858 g r, ∀ (γ : aux_sym_5458 (g + r)) (B : ℝ), 2 ≤ B → aux_sym_1455 B T → AuxNs3229 γ →
  auxDef_12497 c (aux_sym_47 γ.1 T) → aux_sym_5701 (B ^ e) γ.1 ∧ aux_sym_5701 (B ^ e) γ⁻¹.1
def aux_sym_8277 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def AuxNs3239 (N q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ AuxNs2322 𝔥 B L ∧
  aux_sym_9078.aux_sym_8668 (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)) (mk true 𝔥 B L) 𝔮 ∧ AuxNs4273 𝔥.toSubmodule N ∧ AuxNs4273 B N ∧ AuxNs4273 L N
def auxDef_8289 : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), AuxNs3239 N q v₀ s₀ 𝔥 B L 𝔮 →
    AuxNs4273 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : aux_sym_5458 (g + r)) (𝔮 h_step_15204 : Lie (g + r)), aux_sym_5701 N γ.1 → aux_sym_5701 N γ⁻¹.1 →
    aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔮 h_step_15204 → AuxNs4273 h_step_15204.toSubmodule N → AuxNs4273 𝔮.toSubmodule ((N + 2) ^ e)
def aux_sym_297 {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def AuxNs539 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, AuxNs4273 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, AuxNs4273 U N → x ∉ U → ∃ l : Matrix m n ℤ, aux_sym_5701 ((N + 2) ^ e) l ∧ aux_sym_297 l x ≠ 0 ∧
    ∀ y ∈ U, aux_sym_297 l y = 0
def AuxNs283 {R : Type} [CommRing R] (P : Fin r → Fin r → AuxNs196 g R) (x : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_2832.aux_sym_8656 g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def submoduleDef_124 : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) τ (X : ℝ), 2 ≤ X → aux_sym_9078.aux_sym_7570 𝔥 τ →
  aux_sym_5701 X (aux_sym_822 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → AuxNs196 g ℚ, (∀ x, AuxNs283 P x ∈ B) ∧ (∀ x ∈ B, AuxNs283 P x = x) ∧
    ∀ j k, aux_sym_5701 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def auxDef_10392 : Prop := ∀ g (𝒯 : Set (aux_sym_3628 g)) (γ : aux_sym_5458 g) (x : AuxNs196 g ℚ), 𝒯.Nonempty → 𝒯 ⊆ aux_sym_5808 g → AuxNs1940 4 γ.1 1 →
  (∀ τ ∈ 𝒯, aux_sym_47 γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, aux_sym_822 τ * toR x = toR x * aux_sym_822 τ) → aux_sym_345 γ.1 * x = x * aux_sym_345 γ.1

def aux_sym_6115 (B : ℝ) (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ aux_sym_5701 B T ∧ aux_sym_1455 B T
def aux_sym_10343 (F : aux_sym_3628 (g + r) → ℂ) : Prop := ∀ T : complexDef_360 (g + r) → aux_sym_3628 (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def AuxNs6466 (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : aux_sym_3628 (g + r)) : Prop := aux_sym_6115 B T₁ ∧ ∀ (F : aux_sym_3628 (g + r) → ℂ) (M : ℝ), aux_sym_10343 F →
  (∀ T, aux_sym_6115 B T → ‖F T‖ ≤ M) → (∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def complexDef_560 : Prop := ∀ g r (b : aux_sym_2832.aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) 𝔥 B L 𝔮, c.IsSymm → AuxNs2322 𝔥 B L → aux_sym_9078.aux_sym_8668 (aux_sym_175 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔮 T ↔ aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T - aux_sym_4062 b ∈ aux_sym_9204 ℝ B ∧
    aux_sym_9323 T - aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T)) ∈ aux_sym_9204 ℂ L
def AuxNs335 : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) (π : Γ →* aux_sym_5458 g) (𝒯 : Set (Bool → aux_sym_3628 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, AuxStruct302 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  aux_sym_9078.aux_sym_6091.AuxStruct242 π A B → AuxNs4273 𝔥.toSubmodule N → (∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T)) → aux_sym_2832.aux_sym_7570 𝔮 T₀ → (fun _ => aux_sym_358 T₀) ∈ 𝒯 →
  aux_sym_6115 B T₀ → (∀ γ, aux_sym_358 (aux_sym_47 (ρ γ).1 T₀) = aux_sym_47 (π γ).1 (aux_sym_358 T₀)) → (∀ γ, AuxNs457 A c γ → AuxNs6466 𝔮 B ε (aux_sym_47 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, aux_sym_9078.aux_sym_7570 𝔥 (τ false)
def aux_sym_2246 : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : aux_sym_5458 (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  AuxNs3239 N q v₀ s₀ 𝔥 U L 𝔮 → aux_sym_2832.aux_sym_7570 𝔮 T₀ → AuxNs3229 γ → AuxNs6466 𝔮 B ε (aux_sym_47 γ.1 T₀) → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 (aux_sym_47 γ.1 T₀)) →
  (∀ x : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → aux_sym_345 (aux_sym_8626 γ.1) * x = x * aux_sym_345 (aux_sym_8626 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 γ.1 T₀)
def complexDef_283 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : aux_sym_5458 (g + r)),
  SubmoduleSubmonoidComplexStruct c₀ ρ π 𝒯 A a lam Y → AuxNs3229 δ → aux_sym_5701 (Real.exp Y) (aux_sym_10930 (auxDef_2809 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ aux_decl_967 lam (a.β t) ∈ 𝒯 ∧
      aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : aux_sym_5458 (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        aux_sym_1601 (aux_sym_10014 ⊥ (aux_decl_967 lam (a.β t))) N ∧ AuxNs4273 𝔮.toSubmodule N' ∧ AuxNs3229 γ ∧ aux_sym_5701 N' γ.1 ∧ aux_sym_5701 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 N' q v₀ s₀ 𝔥 U L (aux_sym_10014 ⊥ (aux_sym_47 γ.1 (aux_sym_47 δ.1 (aux_decl_967 lam (a.β t)))))
def auxDef_11606 : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) π 𝒯 A a (lam Y : ℝ), SubmoduleSubmonoidComplexStruct c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ T) (aux_sym_47 (ρ γ).1 T)) → ∀ P ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ T) P
end aux_sym_2832.aux_sym_7288.aux_sym_7279
