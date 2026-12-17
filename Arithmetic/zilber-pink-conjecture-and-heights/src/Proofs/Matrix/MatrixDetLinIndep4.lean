import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6
import Proofs.Convex.ConvexMvpolyMatrix3
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def auxDef_2845 (τ : aux_sym_3628 g) (y : aux_sym_8611 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def auxDef_12410 (τ : aux_sym_3628 g) (y : aux_sym_8611 g → ℂ) : ℂ := ∑' n, auxDef_2845 τ y n
def aux_sym_10000 (τ : aux_sym_3628 g) (y : aux_sym_8611 g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * auxDef_2845 τ y n
def aux_sym_1601 (v : complexDef_360 g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def AuxNs4783 (F : complexDef_360 g → ℂ) : Prop := AnalyticOnNhd ℂ F (aux_sym_7103 g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ aux_sym_7103 g, ∀ X : ℝ, 1 ≤ X → aux_sym_1601 v X → ‖F v‖ ≤ C * X ^ n
def aux_sym_1797 (M : ℕ) (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) : Set (complexDef_360 g) :=
  {v ∈ aux_sym_7103 g | aux_sym_9136 M (sym v) c₀ ≠ 0 ∧ aux_sym_4076 M T (sym v) ≠ 0}
def complexFinsetOptionDef (M : ℕ) (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) (v : complexDef_360 g) (j : Option (aux_sym_6119 g M)) : ℂ :=
  j.elim (aux_sym_9136 M (sym v) c₀ ^ 4 ^ g / aux_sym_4076 M T (sym v)) (aux_sym_177 M c₀ (sym v))
def finsetOptionDef_16 {M : ℕ} (U : AuxNs2909 g (Option (aux_sym_6119 g M))) (c₀ : aux_sym_6119 g M) (T : Finset (aux_sym_6119 g M)) : Prop :=
  U.Γ = aux_sym_472 g M ∧ U.Ω = aux_sym_1797 M c₀ T ∧ U.x = complexFinsetOptionDef M c₀ T
variable {m : Type} [Fintype m]
structure AuxNs5851 (U : AuxNs2909 g m) (f : aux_sym_6959 g → m) (𝓜 : Subalgebra ℂ (complexDef_360 g → ℂ)) : Prop where
  aux_sym_5420 : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  aux_sym_1508 : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v) → AuxNs1017 U.Ω (fun v p => U.x v (f p)) φ
  aux_sym_9447 : ∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure AuxStruct297 (U : AuxNs2909 g m) (𝓜 : Subalgebra ℂ (complexDef_360 g → ℂ)) (v1 : complexDef_360 g) (X : aux_sym_6959 g → complexDef_360 g → complexDef_360 g)
    (G : complexDef_360 g → AuxNs196 g ℂ) : Prop where
  aux_sym_9606 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  aux_sym_6167 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  complex_deriv_fld : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (auxDef_2809 γ) v (X p v) = X p (auxDef_2809 γ v)
  aux_sym_2144 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (auxDef_2809 γ v) = ε • (aux_sym_2041 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def complexAnalyticDerivDef_4 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def matrixComplexAnalyticDef_3 : Prop := ∀ g : ℕ, (∀ (τ : aux_sym_3628 g) (y : aux_sym_8611 g → ℚ), aux_sym_5344 τ y = auxDef_12410 τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ aux_sym_7103 g, ∀ y : aux_sym_8611 g → ℂ, AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => auxDef_12410 (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : complexDef_360 g × (aux_sym_8611 g → ℂ) => aux_sym_10000 (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (auxDef_12410 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ aux_sym_10000 (sym v) y + (auxDef_12410 (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      aux_sym_10000 (sym v) (y + fromRows (sym v) (1 : aux_sym_3628 g) *ᵥ t) = κ • (aux_sym_10000 (sym v) y - auxDef_12410 (sym v) y • t)
def auxDef_7577 : Prop := complexAnalyticDerivDef_4 → matrixComplexAnalyticDef_3
def complexDef_634 : Prop := ∀ (g : ℕ) (y : aux_sym_8611 g → ℚ), AuxNs4783 (fun v : complexDef_360 g => aux_sym_5344 (sym v) y) ∧
  ∀ j, AuxNs4783 fun v : complexDef_360 g => aux_sym_10000 (sym v) (fun i => (y i : ℂ)) j
def auxDef_7709 : Prop := matrixComplexAnalyticDef_3 → complexDef_634
def complexDef_287 : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def subalgebraComplexDerivDef_5 : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (complexDef_360 g → ℂ), (∀ F, F ∈ 𝓗 ↔ AuxNs4783 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def auxDef_14223 : Prop := aux_sym_8014 → subalgebraComplexDerivDef_5
def auxDef_4081 : Prop := ∀ g : ℕ, (∀ γ : aux_sym_5458 g, ∃ C : ℝ, ∀ v ∈ aux_sym_7103 g, ∀ X : ℝ, 1 ≤ X → aux_sym_1601 v X → aux_sym_1601 (auxDef_2809 γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : aux_sym_3628 g, AuxNs143 c τ → aux_sym_1601 (aux_sym_1184 τ) (C * (1 + sumDef_219 τ))
def auxDef_7402 : Prop := aux_sym_2033 → aux_sym_8014 → auxDef_4081
def auxDef_8528 : Prop := ∀ (g L : ℕ) (τ : aux_sym_3628 g) (y k : aux_sym_8611 g → ℤ), 0 < L →
  auxDef_12410 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = auxDef_12410 τ (fun i => (y i : ℂ) / L) ∧
  aux_sym_10000 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = aux_sym_10000 τ fun i => (y i : ℂ) / L
def auxDef_6462 : Prop := ∀ (g : ℕ) (γ : aux_sym_5458 g), AuxNs1940 4 γ.1 1 → ∀ v ∈ aux_sym_7103 g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : aux_sym_8611 g → ℂ,
  auxDef_12410 (sym v) y = κ * auxDef_12410 (sym (auxDef_2809 γ v)) (aux_sym_2041 ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ aux_sym_10000 (sym v) y = κ • aux_sym_10000 (sym (auxDef_2809 γ v)) (aux_sym_2041 ℂ γ *ᵥ y)
def auxDef_12871 : Prop := ringHomComplexDef_24 → aux_sym_2033 → complexAnalyticDef_5 → matrixComplexAnalyticDef_3 → complexDef_287 → auxDef_6462
def auxDef_5120 : Prop := ∀ g : ℕ, ∀ v ∈ aux_sym_7103 g, (∃ y, aux_sym_5344 (sym v) y ≠ 0) →
  ∃ y : Fin g → aux_sym_8611 g → ℚ, (of fun j a => aux_sym_10000 (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def auxDef_7358 : Prop := matrixComplexAnalyticDef_3 → complexDef_287 → auxDef_5120
def detDef_12 : Prop := ∀ (g : ℕ) (y₀ : aux_sym_8611 g → ℚ), ∀ v1 ∈ aux_sym_7103 g, aux_sym_5344 (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : complexDef_360 g → aux_sym_3628 g), 0 < L₁ ∧
  (∀ i j, AuxNs4783 fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : aux_sym_5458 g, AuxNs1940 (2 * L₁) γ.1 1 ∨ AuxNs1940 (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ aux_sym_7103 g,
      aux_sym_5344 (sym v) y₀ • W (auxDef_2809 γ v) = (ε * aux_sym_5344 (sym (auxDef_2809 γ v)) y₀) • (den γ.1 (sym v) * W v)
def auxDef_4351 : Prop := matrixComplexAnalyticDef_3 → complexDef_634 → auxDef_8528 → auxDef_6462 → auxDef_5120 → detDef_12
def detDef_4 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ aux_sym_472 g M, ∀ τ ∈ aux_sym_5808 g, ∀ c,
  aux_sym_9136 M (aux_sym_47 γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * aux_sym_9136 M τ c ^ (2 * n)
def auxDef_9490 : Prop := aux_sym_9078.aux_sym_10 → detDef_4
def aux_sym_7414 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ c₀, ∀ v ∈ aux_sym_7103 g, aux_sym_9136 M (sym v) c₀ ≠ 0 → ∃ f : aux_sym_6959 g → aux_sym_6119 g M,
  Function.Injective (fderiv ℂ (fun y p => aux_sym_177 M c₀ (sym y) (f p)) v)
def auxDef_13894 : Prop := aux_sym_2033 → complexDef_634 → aux_sym_7414
def AuxNs358 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : AuxNs2909 g (Option (aux_sym_6119 g M)), finsetOptionDef_16 U c₀ T
def aux_decl_723 : Prop := aux_sym_9078.aux_sym_10 → aux_sym_672 → aux_sym_2033 → complexAnalyticDef_5 → aux_sym_8014 → complexDef_634 → aux_sym_7414 → AuxNs358
def auxDef_5875 : Prop := ∀ g, ∀ τ ∈ aux_sym_5808 g, ∃ 𝔩 : Lie g, aux_sym_5787 𝔩 τ ∧ aux_sym_179 𝔩 τ = aux_sym_5808 g ∧ aux_sym_5355 𝔩 τ ≤ Fintype.card (aux_sym_6959 g)
def auxDef_7624 : Prop := aux_sym_6704 → aux_sym_2033 → auxDef_7933 → auxDef_5172 → finrankSubmoduleComplexDef_4 → auxDef_5875
def aux_sym_9823 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (b : ℕ) (u : aux_sym_3628 g → ℂ) (c₀ : aux_sym_6119 g M) (f : aux_sym_6959 g → aux_sym_6119 g M), ComplexNormStruct2 M b u →
  AuxNs1017 {v ∈ aux_sym_7103 g | aux_sym_9136 M (sym v) c₀ ≠ 0} (fun v p => aux_sym_177 M c₀ (sym v) (f p)) fun v => u (sym v) / aux_sym_9136 M (sym v) c₀ ^ b
def auxDef_9747 : Prop := aux_sym_9078.aux_sym_10 → aux_sym_10471 → auxDef_5875 → aux_sym_9823
def AuxNs693 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : complexDef_360 g → ℂ), AuxNs4783 F →
  (∀ γ ∈ aux_sym_472 g M, ∀ v ∈ aux_sym_7103 g, ∀ s : ℂ, aux_sym_9136 M (sym (auxDef_2809 γ v)) = s • aux_sym_9136 M (sym v) → aux_sym_4076 M T (sym v) ≠ 0 →
    F (auxDef_2809 γ v) = s ^ k * F v) → ComplexNormStruct2 M (k + 4 ^ g) fun τ => aux_sym_4076 M T τ * F (aux_sym_1184 τ)
def auxDef_11004 : Prop := aux_sym_9078.aux_sym_10 → aux_sym_2033 → complexAnalyticDef_5 → auxDef_4081 → AuxNs693
def AuxNs6376 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : AuxNs2909 g (Option (aux_sym_6119 g M)), finsetOptionDef_16 U c₀ T →
  ∀ f : aux_sym_6959 g → aux_sym_6119 g M, ∃ 𝓜, AuxNs5851 U (fun p => some (f p)) 𝓜 ∧ (∀ F, AuxNs4783 F → F ∈ 𝓜) ∧
    (fun v => (aux_sym_9136 M (sym v) c₀)⁻¹) ∈ 𝓜
def auxDef_1366 : Prop := aux_sym_9078.aux_sym_10 → aux_sym_2033 → aux_sym_3759 → complexDef_634 → subalgebraComplexDerivDef_5 → aux_sym_9823 → AuxNs693 → AuxNs6376
def detComplexDerivDef_6 : Prop := ∀ (g : ℕ) (γ : aux_sym_5458 g) (v z : complexDef_360 g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (auxDef_2809 γ) v z) * den γ.1 (sym v) = sym z
def auxDef_1831 : Prop := aux_sym_4540 → complexAnalyticDef_5 → detComplexDerivDef_6
def detComplexDef_2 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (f : aux_sym_6959 g → m) 𝓜, AuxNs5851 U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : complexDef_360 g → aux_sym_3628 g) (ι : complexDef_360 g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (auxDef_2809 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (auxDef_2809 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, AuxStruct297 U 𝓜 v1 X G
def auxDef_3128 : Prop := aux_sym_4540 → aux_sym_2033 → complexAnalyticDef_5 → detComplexDerivDef_6 → detComplexDef_2
def complexDerivDef_39 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (f : aux_sym_6959 g → m) 𝓜, AuxNs5851 U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, AuxStruct297 U 𝓜 v1 X G →
    ∃ C : AuxNs4271 U v1, C.f = f ∧ C.aux_sym_5986 = G ∧ C.μ = 1
def auxDef_13939 : Prop := aux_sym_4540 → complexAnalyticDef_5 → aux_sym_3759 → complexDerivDef_39
def auxDef_13077 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ c₀, ∀ v1 ∈ aux_sym_7103 g, aux_sym_9136 M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : AuxNs2909 g (Option (aux_sym_6119 g L))) (C : AuxNs4271 U v1) (f : aux_sym_6959 g → aux_sym_6119 g M), U.Ω ⊆ aux_sym_7103 g ∧
    ∀ v p, U.x v (C.f p) = aux_sym_177 M c₀ (sym v) (f p)
def auxDef_6891 : Prop := auxDef_1590 → aux_sym_2033 → complexAnalyticDef_5 → detDef_12 → detDef_4 → AuxNs358 → aux_sym_7414 → AuxNs6376 → detComplexDef_2 → complexDerivDef_39 → auxDef_13077
def auxDef_12013 : Prop := auxDef_1590 → aux_sym_2033 → auxDef_10251 → aux_sym_6445 → auxDef_13077 → complexAnalyticEventuallyDef_22 → aux_sym_9078.aux_sym_5475

theorem aux_lem_10589 (aux_sym_7594 : ringHomComplexDef_24) (aux_sym_5190 : auxDef_1590) (a2 : aux_sym_9078.aux_sym_10) (a7 : aux_sym_10471) (loc : aux_sym_672) (u1 : aux_sym_4540) (aux_sym_7167 : aux_sym_6704) (aux_sym_4350 : aux_sym_2033)
    (aux_sym_4079 : complexAnalyticDef_5) (aux_sym_725 : aux_sym_8014) (aux_sym_9344 : auxDef_7933) (aux_sym_5580 : auxDef_5172) (aux_sym_9149 : finrankSubmoduleComplexDef_4) (n0 : aux_sym_3759) (aux_sym_581 : complexAnalyticDerivDef_4) (aux_sym_5755 : auxDef_7577) (aux_sym_5948 : auxDef_7709)
    (aux_sym_4388 : complexDef_287) (aux_sym_520 : auxDef_14223) (aux_sym_1753 : auxDef_7402) (aux_sym_5306 : auxDef_8528) (aux_sym_9997 : auxDef_12871) (aux_sym_3045 : auxDef_7358) (aux_sym_4520 : auxDef_4351)
    (aux_sym_7474 : auxDef_9490) (aux_sym_9946 : auxDef_13894) (aux_sym_1112 : aux_decl_723) (full : auxDef_7624) (aux_sym_3185 : auxDef_9747) (aux_sym_8362 : auxDef_11004) (aux_sym_6905 : auxDef_1366)
    (h_step_54892 : auxDef_1831) (h_step_38288 : auxDef_3128) (h_step_15486 : auxDef_13939) (conn : auxDef_6891) : auxDef_13077 ∧ AuxNs358 ∧ complexDef_634 :=
  have b := aux_sym_5755 aux_sym_581
  have c := aux_sym_5948 b
  have h_step_52644 := aux_sym_1112 a2 loc aux_sym_4350 aux_sym_4079 aux_sym_725 c (aux_sym_9946 aux_sym_4350 c)
  ⟨conn aux_sym_5190 aux_sym_4350 aux_sym_4079 (aux_sym_4520 b c aux_sym_5306 (aux_sym_9997 aux_sym_7594 aux_sym_4350 aux_sym_4079 b aux_sym_4388) (aux_sym_3045 b aux_sym_4388)) (aux_sym_7474 a2) h_step_52644 (aux_sym_9946 aux_sym_4350 c)
    (aux_sym_6905 a2 aux_sym_4350 n0 c (aux_sym_520 aux_sym_725) (aux_sym_3185 a2 a7 (full aux_sym_7167 aux_sym_4350 aux_sym_9344 aux_sym_5580 aux_sym_9149)) (aux_sym_8362 a2 aux_sym_4350 aux_sym_4079 (aux_sym_1753 aux_sym_4350 aux_sym_725)))
    (h_step_38288 u1 aux_sym_4350 aux_sym_4079 (h_step_54892 u1 aux_sym_4079)) (h_step_15486 u1 aux_sym_4079 n0), h_step_52644, c⟩
end aux_sym_9078.aux_sym_5475
