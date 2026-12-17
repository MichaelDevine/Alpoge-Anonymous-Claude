import Proofs.MvPolynomial.MvpolyMatrixDet46
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_8464 : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def auxDef_12005 : Prop := ∀ (g k n : ℕ) (a b : aux_sym_10005 g) (f : complexDef_360 g → ℂ) (M : ℝ) (Z : Finset ℂ), a.aux_decl_7 → Differentiable ℂ f →
  AuxNs1675 AuxStruct17 k a b → (∀ w ∈ aux_sym_7103 g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def auxDef_321 : Prop := distNormDef → aux_sym_2883 → aux_sym_8136 → aux_sym_8464 → auxDef_12005
def complexDef_143 {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def complexDef_395 : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → complexDef_143 a = complexDef_143 a * (r₀ • 1 + r₁ • b) * complexDef_143 b
def aux_sym_4364 : Prop := ∀ g, ∃ c : ℕ, ∀ y : aux_decl_822 g ℝ, ∃ F : complexDef_360 g → aux_decl_822 g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ aux_sym_7103 g, (aux_sym_4596 (aux_sym_10930 w) (aux_sym_10930 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → aux_sym_5701 B (aux_sym_10930 w) →
    (aux_sym_5701 μ y → aux_sym_5701 (B ^ c * μ) (F w)) ∧ (aux_sym_5701 μ (F w) → aux_sym_5701 (B ^ c * μ) ((aux_sym_4596 (aux_sym_10930 w) (aux_sym_10930 w) ^ 2) y))
def auxDef_6871 : Prop := AuxNs382 → aux_sym_2883 → auxDef_10135 → complexDef_395 → aux_sym_4364
def complexDistExpDef_2 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y Z : ℝ),
  AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → Y ≤ Z → ∃ (v : aux_decl_822 g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ aux_sym_5701 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, auxDef_4041 𝔥 (τ false) ∧ AuxNs244 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def auxDef_4565 : Prop := aux_sym_3740 → AuxNs5361 → distNormDef → aux_sym_2883 → auxDef_6249 → complexDistExpDef_2
def auxDef_11669 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B η : ℝ) (v : aux_decl_822 g ℤ),
  AuxStruct302 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → AuxStruct242 (ρ false) A B → aux_sym_5701 B v → ∀ τ ∈ 𝒯, aux_sym_5701 B (aux_sym_822 (τ false)) →
  aux_sym_4596 (aux_sym_822 (τ false)) (aux_sym_822 (τ false)) (aux_sym_7674 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, AuxNs457 A c γ →
    aux_sym_5701 η ((aux_sym_4596 (aux_sym_822 (aux_sym_47 (ρ false γ).1 (τ false))) (aux_sym_822 (aux_sym_47 (ρ false γ).1 (τ false))) ^ 2) (aux_sym_7674 v))) →
  ∀ τ' ∈ 𝒯, aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false)) (aux_sym_7674 v) = 0
def auxDef_2963 : Prop := AuxNs382 → AuxNs459 → submoduleLinIndepSumDef → auxDef_10135 → auxDef_12405 → auxDef_9844 → auxDef_11669
def aux_sym_7279 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ),
  AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), auxDef_4041 𝔥 (τ false) ∧
    AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, aux_sym_5787 𝔥 (τ' false)
def auxDef_10841 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_1764 → AuxNs5361 → aux_sym_2883 → aux_sym_8136 → auxDef_6249 → auxDef_12005 → aux_sym_4364 → complexDistExpDef_2 → auxDef_11669 → aux_sym_7279
def aux_sym_192 (α : Bool → aux_sym_5458 g) (τ : Bool → aux_sym_3628 g) : Bool → aux_sym_3628 g := fun j => aux_sym_47 (α j).1 (τ j)
def auxDef_1497 : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → aux_sym_5458 g),
    AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → AuxStruct77 c₀ (fun j => auxDef_6215 (α j) (ρ j)) (aux_sym_192 α '' 𝒯) A (a.map (auxDef_2809 (α false))) (aux_sym_192 α τ₀) (Y + 1)) ∧
  ∀ (α : aux_sym_5458 g), ∀ τ ∈ aux_sym_5808 g, (∀ Y, aux_sym_270 (aux_sym_47 α.1 τ) Y → aux_sym_270 τ Y) ∧
    ∀ 𝔥, auxDef_4041 𝔥 τ → ∃ h_step_36266, aux_sym_8668 (aux_sym_345 α.1) 𝔥 h_step_36266 ∧ auxDef_4041 h_step_36266 (aux_sym_47 α.1 τ)
def auxDef_2115 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → AuxNs459 → aux_sym_11004 → aux_sym_9833 → aux_sym_2883 → aux_sym_8136 → auxDef_10135 → auxDef_1497
def primeExpDef_2 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ) (α κ : aux_sym_5458 g) b 𝔥 N v
  (K : ℕ), AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, auxDef_4041 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ aux_sym_5808 g → (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (aux_sym_47 κ.1 b) → s true ≠ aux_sym_47 κ.1 (s false) →
  aux_sym_270 (s false) (Y ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 →
    ∀ v' : aux_decl_822 g ℤ, aux_sym_907 K c fun γ =>
      aux_sym_4569 l (auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹))
def auxDef_2742 : Prop := AuxNs459 → AuxNs5361 → aux_sym_2883 → auxDef_10135 → auxDef_12405 → auxDef_6249 → auxDef_144 → auxDef_9844 → aux_sym_6736 → auxDef_11421 → aux_sym_7279 → auxDef_1497 → primeExpDef_2
def auxDef_1048 : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ) (α : aux_sym_5458 g) (T : G) 𝔥 N v
  (K : ℕ), AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, auxDef_4041 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (aux_sym_47 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → aux_sym_2941 ((ρ false T).1 - 1) →
  aux_sym_270 (s false) (Y ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 →
    aux_sym_907 K c fun γ => aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1))
def auxDef_5433 : Prop := AuxNs459 → AuxNs5361 → aux_sym_2883 → auxDef_10135 → auxDef_12405 → auxDef_6249 → auxDef_144 → aux_sym_7689 → auxDef_11421 → aux_sym_7279 → auxDef_1497 → auxDef_1048
def auxDef_11621 : Prop := aux_sym_5475.aux_sym_2033 → complexDef_123 → mvpolySubgroupExpDef → primeExpDef_2 → auxDef_1048 → auxDef_11478

theorem aux_lem_11385 (aux_sym_7167 : aux_sym_5475.aux_sym_6704) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_7365 : aux_sym_5475.mvpolyComplexEvalDef_10) (aux_sym_3181 : aux_sym_5475.auxDef_1825) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14)
    (h_step_39952 : complexDef_123) (aux_sym_425 : auxDef_4949) (aux_sym_4865 : aux_sym_9833) (aux_sym_2090 : distNormDef) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136)
    (uniq : mvpolySubgroupComplexDef_8) (lift : auxDef_1857) (hl : aux_sym_3383) (push : auxDef_11580) (move : auxDef_4207) (aux_sym_8326 : auxDef_11107) (root : auxDef_692)
    (h_step_25615 : auxDef_6284) (h_step_23970 : mvpolyComplexDistDef_7) (h_step_14660 : auxDef_11880) (aux_sym_10578 : auxDef_2287) (aux_sym_2838 : complexDef_334) (two : auxDef_2594) (aux_sym_10448 : auxDef_8482) (aux_sym_6794 : auxDef_6849)
    (short : auxDef_12590) (aux_sym_8664 : auxDef_6129) (aux_sym_3790 : auxDef_6783) (aux_sym_5201 : auxDef_13021) (aux_sym_10044 : auxDef_5406) (aux_sym_1028 : auxDef_2790) (aux_sym_3679 : auxDef_1195)
    (sep : auxDef_13919) (res : AuxNs3175) (aux_sym_7229 : mvpolyComplexDistDef_3) (ind : auxDef_3543) (bp : auxDef_4811) (aux_sym_6178 : auxDef_1341) : mvpolySubgroupExpDef :=
  have _ := aux_sym_7167
  have aux_sym_1403 := move hl push
  aux_sym_6178 aux_sym_4350 aux_sym_725 aux_sym_3181 aux_sym_4865 (aux_sym_10578 aux_sym_725 aux_sym_10084 (h_step_25615 aux_sym_7365 aux_sym_8326 root aux_sym_1403) h_step_23970 (h_step_14660 hl aux_sym_8326))
    (short aux_sym_4350 aux_sym_10084 aux_sym_4865 aux_sym_1403 (two aux_sym_4865 aux_sym_2838) (aux_sym_10448 aux_sym_4865) (aux_sym_6794 aux_sym_4350 aux_sym_725 uniq (lift aux_sym_7749))) aux_sym_2347 ch
    (aux_sym_10044 aux_sym_4350 aux_sym_725 aux_sym_2347 (aux_sym_8664 aux_sym_2090 aux_sym_2347) aux_sym_3790 (aux_sym_5201 aux_sym_2090 aux_sym_2347)) (aux_sym_1028 aux_sym_4350 aux_sym_725 aux_sym_7749 uniq) (aux_sym_3679 aux_sym_4350 aux_sym_725 aux_sym_2090 aux_sym_2347) ind
    (bp aux_sym_8326 sep res aux_sym_7229) h_step_39952 aux_sym_425

theorem aux_lem_28472 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (aux_sym_407 : auxDef_9569)
    (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (h_step_39952 : complexDef_123) (aux_sym_6178 : mvpolySubgroupExpDef) (aux_sym_4865 : aux_sym_9833) (aux_sym_2090 : distNormDef) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136)
    (aux_sym_6435 : mvpolyEvalDef_42) (aux_sym_4779 : auxDef_10521) (pos : auxDef_3436) (gram : submoduleLinIndepSumDef) (gp : auxDef_12371) (t1 : auxDef_10135) (aux_sym_4680 : auxDef_4595) (aux_sym_6874 : matrixDetTraceDef_10)
    (t2 : auxDef_12735) (aux_sym_9222 : auxDef_5988) (aux_sym_7030 : auxDef_10063) (aux_sym_7454 : auxDef_6630) (r1 : auxDef_5272) (r2 : auxDef_11971) (en : auxDef_1234) (aux_sym_6077 : aux_sym_8464)
    (prop : auxDef_321) (ops : complexDef_395) (aux_sym_10434 : auxDef_6871) (aux_sym_863 : auxDef_4565) (aux_sym_5145 : auxDef_2963) (aux_sym_10007 : auxDef_10841) (aux_sym_3577 : auxDef_2115)
    (aux_sym_3211 : auxDef_2742) (aux_sym_7970 : auxDef_5433) (aux_sym_3431 : auxDef_11621) : auxDef_11478 :=
  have s := aux_sym_4680 t1
  have h_step_41731 := t2 l1 t1
  have h_step_37955 := aux_sym_9222 l1 aux_sym_2187 aux_sym_3490 aux_sym_10256 t1 h_step_41731
  have cg := aux_sym_7030 aux_sym_6874 h_step_41731 h_step_37955
  have aux_sym_3081 := aux_sym_7454 l1 aux_sym_1247 t1
  have aux_sym_3426 := gp (pos aux_sym_6435 aux_sym_4779) gram
  have e := en l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 aux_sym_407
  have n := aux_sym_10007 aux_sym_4350 aux_sym_3490 aux_sym_9088 aux_sym_2347 ch h_step_37955 (prop aux_sym_2090 aux_sym_2347 ch aux_sym_6077) (aux_sym_10434 l1 aux_sym_2347 t1 ops) (aux_sym_863 aux_sym_10256 aux_sym_9088 aux_sym_2090 aux_sym_2347 h_step_37955)
    (aux_sym_5145 l1 aux_sym_1247 gram t1 s aux_sym_3081)
  have m := aux_sym_3577 aux_sym_4350 aux_sym_725 aux_sym_1247 aux_sym_6849 aux_sym_4865 aux_sym_2347 ch t1
  aux_sym_3431 aux_sym_4350 h_step_39952 aux_sym_6178 (aux_sym_3211 aux_sym_1247 aux_sym_9088 aux_sym_2347 t1 s h_step_37955 aux_sym_3426 aux_sym_3081 (r1 l1 t1 s h_step_37955 cg aux_sym_3081) e n m)
    (aux_sym_7970 aux_sym_1247 aux_sym_9088 aux_sym_2347 t1 s h_step_37955 aux_sym_3426 (r2 l1 t1 s h_step_37955 cg) e n m)
end aux_sym_9078.aux_sym_6091
