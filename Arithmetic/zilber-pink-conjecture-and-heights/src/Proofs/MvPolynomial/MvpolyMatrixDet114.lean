import Proofs.Convex.ConvexMatrixDet2
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev aux_sym_6554 (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def auxDef_4665 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def aux_sym_117 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * auxDef_4665 τ (x + y)
def aux_sym_347 (M : ℕ) (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) (c : aux_sym_6119 g M) : ℂ := aux_sym_117 τ (fun i => ((c i : ℕ) : ℝ) / M) y
def aux_sym_4696 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def subfieldComplexDef_11 {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (aux_sym_4696 K x) (y c / y c₀)
def aux_sym_332 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def aux_sym_10349 {M : ℕ} (𝒯 : Finset (Finset (aux_sym_6119 g M))) (x : aux_sym_3063 g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def normExpDef_7 (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c τ → ∀ y,
  Real.exp (-(C * (1 + sumDef_219 τ))) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ C
structure aux_sym_8606 (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) : Prop where
  aux_sym_5190 : AuxNs5727 g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)
  base : Base g M c 𝒯
  low : normExpDef_7 g M c
  aux_sym_7594 : ringHomComplexDef_52 g M
structure DetComplexDerivStruct (g r M : ℕ) (𝒯 : Finset (Finset (aux_sym_6119 g M))) : Prop where
  off : ∀ T ∈ aux_sym_10858 g r, aux_sym_10349 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∃ (π : aux_sym_6554 r → aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_3063 g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ aux_sym_10858 g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (aux_sym_47 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ aux_sym_5353 g r M ↔ AuxNs3229 γ ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (co M T) (co M (aux_sym_47 γ.1 T))
  fin : ∃ G : Finset (aux_sym_5458 (g + r)), ∀ γ, AuxNs3229 γ → (∀ δ ∈ aux_sym_5353 g r M, γ * δ * γ⁻¹ ∈ aux_sym_5353 g r M) ∧
    ∃ γ' ∈ G, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_5353 g r M
  aux_sym_6874 : ∀ γ ∈ aux_sym_5353 g r M, (AuxNs1940 (2 * M) (aux_sym_8626 γ.1) 1 ∨ r = 0 ∧ AuxNs1940 (2 * M) (aux_sym_8626 γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, aux_sym_5591 (co M T) (co M T') → ∃ γ ∈ aux_sym_5353 g r M, T' = aux_sym_47 γ.1 T
  aux_sym_8220 : ∀ T ∈ aux_sym_10858 g r, ∀ (Δ : aux_sym_3628 (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  aux_sym_6938 : ∃ C : ℝ, ∀ T ∈ aux_sym_10858 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(aux_sym_9323 T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (aux_sym_3063 g r M → ℂ), IsCompact K → (∀ x ∈ K, aux_sym_10349 𝒯 x) → ∃ K' ⊆ aux_sym_10858 g r, IsCompact K' ∧
    ∀ T ∈ aux_sym_10858 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ aux_sym_1032 (aux_sym_5353 g r M) K'
structure aux_sym_4509 (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → aux_sym_3063 g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → aux_sym_3063 g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, sumDef_207 (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def aux_sym_4509.AuxStruct4 {M : ℕ} {𝔲 : Sub r} (Z : aux_sym_4509 g r M 𝔲) : Set (aux_sym_3628 (g + r)) :=
  {T ∈ aux_sym_10858 g r | ∀ i, aux_sym_176 Z.β (co M T) i ≠ 0 ∧ aux_sym_176 Z.β' (co M T) i ≠ 0}
def aux_sym_4509.Z {M : ℕ} {𝔲 : Sub r} (Z : aux_sym_4509 g r M 𝔲) : Set (aux_sym_3628 (g + r)) :=
  {T ∈ aux_sym_10858 g r | aux_sym_176 Z.β (co M T) = aux_sym_176 Z.β' (co M T)}

def auxDef_11671 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ aux_sym_5808 g, (∀ y, aux_sym_347 M τ y ≠ 0) ∧
  (∀ y y', aux_sym_5591 (aux_sym_347 M τ y) (aux_sym_347 M τ y') → ∃ l : aux_sym_6975 g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : aux_sym_6975 g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => aux_sym_347 M τ (y + t • η) c) (s * aux_sym_347 M τ y c) 0) → η = 0) ∧
  ∀ x : aux_sym_6119 g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (aux_sym_347 M τ y) P = 0) → eval x P = 0) → ∃ y, aux_sym_5591 (aux_sym_347 M τ y) x
def aux_sym_10729 : Prop := ∀ g r, (∀ T ∈ aux_sym_10858 g r, (∀ (x : aux_sym_6975 g → ℚ) (b m : Fin r → ℚ),
    aux_sym_376 T (Sum.elim x (Sum.elim b (-m)) ∘ (aux_sym_7858 g r).symm) = aux_sym_117 (aux_sym_358 T) (fun i => x i) (aux_sym_4028 T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (aux_sym_9323 T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → aux_sym_376 (complexDef_601 (aux_sym_175 1 b c) T) (aux_sym_175 1 b c *ᵥ y) = aux_sym_376 T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_376 (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ fun j => aux_sym_317 k.1 j) k.2 *
      ex ((fun j => (aux_sym_317 k.1 j : ℂ)) ⬝ᵥ aux_sym_9323 T *ᵥ (fun j => (aux_sym_317 k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = aux_sym_9136 M (aux_sym_358 T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : aux_sym_3063 (g₁ + g) (r₁ + r) M → aux_sym_3063 g₁ r₁ M) (π₂ : aux_sym_3063 (g₁ + g) (r₁ + r) M → aux_sym_3063 g r M),
    (∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r, ∀ k, co M (aux_sym_2836 s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def auxDef_9967 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => normExpDef_7 g M c
def auxDef_1748 : Prop := ∀ g, AuxNs1460 fun M => ∃ c 𝒯, aux_sym_8606 g M c 𝒯
def complexDef_571 : Prop := ∀ g (γ : aux_sym_5458 g), ∃ e : aux_sym_6975 g → ℤ, (AuxNs1940 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, auxDef_4665 (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ y) = s * aux_sym_117 τ (fun i => (e i : ℝ) / 2) y
def aux_sym_7922 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → DetComplexDerivStruct g r M 𝒯

def auxDef_7251 : Prop := ∀ g r σ (T T' T'' : aux_sym_3628 (g + r)) u u'' α, aux_decl_405 α → RingHomComplexStruct2 σ T T' u → RingHomComplexStruct2 σ (complexDef_601 α T) T'' u'' →
  ∃ β, aux_decl_405 β ∧ aux_sym_5838 u u'' α β ∧ T'' = complexDef_601 β T'
def matrixRingHomComplexDef_8 : Prop := ∀ g r, (∀ σ (T T' : aux_sym_3628 (g + r)) u, RingHomComplexStruct2 σ T T' u →
    (∃ u', RingHomComplexStruct2 σ.symm T' T u' ∧ ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1) ∧
    (∀ σ' T'' u', RingHomComplexStruct2 σ' T' T'' u' → RingHomComplexStruct2 (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : aux_sym_3628 (g₁ + r₁)) u₁, RingHomComplexStruct2 σ s s' u₁ → RingHomComplexStruct2 σ (aux_sym_2836 s T) (aux_sym_2836 s' T') fun N => aux_sym_5776 (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', RingHomComplexStruct2 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, aux_sym_8626 (u' N) = aux_sym_8626 (u N) ∧ (u' N).submatrix (aux_sym_7858 g r' ∘ .inl) (aux_sym_7858 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (aux_sym_7858 g r ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → AuxNs1940 4 (aux_sym_8626 γ.1) 1 → ∀ T ∈ aux_sym_10858 g r, RingHomComplexStruct2 (RingEquiv.refl ℂ) T (aux_sym_47 γ.1 T) fun _ => γ.1
def aux_sym_5553 : Prop := ∀ g r M, 0 < M → ringHomComplexDef_52 g M → ∀ σ : ℂ ≃+* ℂ, σ (aux_sym_9820 M) = aux_sym_9820 M → ∀ T ∈ aux_sym_10858 g r,
  ∃ T' u, RingHomComplexStruct2 σ T T' u ∧ F.AuxNs39 (aux_sym_10858 g r) (co M) σ T T'

def auxDef_8819 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def subfieldComplexIUnionDef : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def aux_sym_8642 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ aux_sym_332 K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  aux_sym_332 K x + aux_sym_332 (aux_sym_4696 K x) y = aux_sym_332 K y + aux_sym_332 (aux_sym_4696 K y) x ∧ (subfieldComplexDef_11 K x y ↔ aux_sym_332 (aux_sym_4696 K x) y = 0) ∧
  ∀ K', K ≤ K' → aux_sym_332 K' x ≤ aux_sym_332 K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → aux_sym_332 K' x = aux_sym_332 K x)
def aux_sym_2685 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ T ∈ aux_sym_10858 g r,
  aux_sym_332 (aux_sym_4696 F.aux_sym_4014 (aux_sym_9136 M (aux_sym_358 T))) (co M T) + sd (aux_sym_358 T) ≤ aux_sym_5355 (aux_decl_364 T) T
def auxDef_11148 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, aux_sym_7570 𝔥 T →
  T ∈ closure {T' ∈ aux_sym_179 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.aux_sym_4014}
def aux_sym_5538 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, aux_sym_7570 𝔥 T →
  (∀ T' ∈ aux_sym_179 𝔥 T, aux_sym_332 F.aux_sym_4014 (co M T') ≤ aux_sym_5355 𝔥 T) ∧ (∃ T' ∈ aux_sym_179 𝔥 T, aux_sym_332 F.aux_sym_4014 (co M T') = aux_sym_5355 𝔥 T ∧
    aux_sym_179 𝔥 T ⊆ F.aux_decl_367 (aux_sym_10858 g r) (co M) F.aux_sym_4014 T') ∧ F.mvpolyComplexCoeffDef_7 (co M) F.aux_sym_4014 (aux_sym_179 𝔥 T) ∧
  ∀ x, aux_sym_10349 𝒯 x → (∀ k (P : MvPolynomial (aux_sym_3063 g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ aux_sym_179 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ aux_sym_179 𝔥 T, aux_sym_5591 (co M T') x
def auxDef_229 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → (∃ h_step_53088, F.AuxNs400 (aux_sym_10858 g r) (co M) h_step_53088) ∧ F.mvpolyComplexCoeffDef_7 (co M) F.aux_sym_4014 (aux_sym_10858 g r)
def auxDef_4329 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : AuxNs462 g r M 𝔲),
  (∃ 𝒮 : Set (aux_sym_4509 g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ aux_sym_10858 g r, ∃ Z ∈ 𝒮, T ∈ Z.AuxStruct4) ∧ ∀ Z : aux_sym_4509 g r M 𝔲, ∀ T ∈ Z.AuxStruct4,
    aux_sym_179 (aux_decl_215 g 𝔲) T ⊆ Z.AuxStruct4 ∧ (aux_sym_179 (aux_decl_215 g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → subfieldComplexDef_11 ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : aux_sym_3628 (g + r) in 𝓝[aux_sym_10858 g r] T, Matrix.of (S T') ∈ aux_sym_9204 ℂ 𝔲 ∧ T' + aux_sym_161 g (Matrix.of (S T')) ∈ Z.Z
def auxDef_9635 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : AuxNs462 g r M 𝔲), F.mvpolyComplexCoeffDef_7 D.θ F.aux_sym_4014 (aux_sym_10858 g r) ∧
  (∀ (K : Subfield ℂ), F.mvpolyComplexCoeffDef_14 D.θ K ⊆ F.mvpolyComplexCoeffDef_14 (co M) K ∧ (∀ W, F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ K) W ↔
    F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) K) W ∧ ∀ T ∈ W, aux_sym_179 (aux_decl_215 g 𝔲) T ⊆ W) ∧
    ∀ T ∈ aux_sym_10858 g r, aux_sym_332 K (D.θ T) ≤ aux_sym_332 K (co M T) ∧ aux_sym_332 K (co M T) ≤ aux_sym_332 K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_decl_367 K T) = aux_sym_332 K (D.θ T)) ∧
      (aux_sym_179 (aux_decl_215 g 𝔲) T ⊆ F.aux_decl_367 (aux_sym_10858 g r) (co M) K T → aux_sym_332 K (co M T) = aux_sym_332 K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, AuxNs3229 γ → F.AuxNs504 (aux_sym_10858 g r) D.aux_sym_4243 fun T T' => T ∈ aux_sym_10858 g r ∧ T' = aux_sym_47 γ.1 T
def auxDef_3002 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (𝔮 𝔟 h_step_15204 : Lie (g + r)) aux_sym_2540 (a a' : aux_sym_3628 (g + r)), AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 → aux_sym_7570 𝔮 a →
  a' ∈ aux_sym_179 𝔟 a → aux_sym_7570 h_step_15204 a' →
    (∀ 𝔲 (D : AuxNs462 g r M 𝔲) (D₁ : AuxNs462 g r M aux_sym_2540), aux_decl_215 g 𝔲 ≤ 𝔟 → subfieldComplexDef_11 F.aux_sym_4014 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (aux_sym_3063 g r M × aux_sym_3063 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.aux_sym_4014) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ aux_sym_5353 g r M, ∃ γ' ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧ aux_sym_7570 h_step_15204 (aux_sym_47 γ'.1 p') ∧ aux_sym_47 γ'.1 p' ∈ aux_sym_179 𝔟 (aux_sym_47 γ.1 p)
end aux_sym_2832
