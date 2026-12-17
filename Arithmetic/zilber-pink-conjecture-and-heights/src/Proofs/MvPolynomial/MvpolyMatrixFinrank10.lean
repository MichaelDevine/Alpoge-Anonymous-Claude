import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41
import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq27

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial
open aux_sym_3620 (AuxNs6792 AuxNs781)
open AuxNs893 (AuxNs6861)

def aux_sym_2788 (D : AuxStruct54) (R : ℕ) : Prop := aux_sym_6058 R ∧ aux_sym_270 D.L R ∧ auxDef_6426 ℝ R D.y₀
def AuxNs4330 {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, aux_sym_1701 R (α i j)
def aux_sym_4990 {n : ℕ} (R : ℕ) (γ : aux_sym_5527 n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def AuxNs34 (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure aux_sym_3340 (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : aux_sym_3583 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  aux_sym_5619 : ad D'.L ℝ z * aux_sym_4062 α = 0 ∧ D'.aux_sym_1508 (D'.aux_decl_364 z) = ⊥
  mem : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ D'.X
def complexDef_366 {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : AuxStruct54} (C : D.AuxNs171)
structure AuxStruct196 (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, aux_sym_2962.AuxStruct50 M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : aux_sym_1701 b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def AuxNs6837 (c : ℕ) : Prop := ∀ y k η, C.AuxStruct101 k y → C.AuxNs211 k y η → ∃ N, D.AuxStruct232 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def AuxNs4246 (c : ℕ) : Prop := ∀ y k N, C.AuxStruct101 k y → D.AuxStruct232 y N →
  C.AuxNs211 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : aux_sym_5898 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.AuxNs313 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def AuxNs1367 (c : ℕ) : Prop := ∀ y k U X, C.AuxStruct101 k y → D.AuxNs458 U y → U ≤ D.aux_decl_364 y → U ≠ ⊥ →
  D.AuxNs313 U X → ∃ y₁ k₁, C.AuxStruct101 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.aux_decl_364 y₁) < Module.finrank ℚ (D.aux_decl_364 y) ∧ ∀ N₁, D.AuxStruct232 y₁ N₁ → ∃ N, D.AuxStruct232 y N ∧ N ≤ (X + N₁ + 2) ^ c
def auxDef_4024 (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, aux_sym_9078.F.AuxNs823 ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.auxDef_2384 (D.aux_sym_3023 p) N
variable (D)
def aux_sym_6687 (b : ℕ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ P, aux_sym_4990 b P ∧ D.aux_sym_22 P (1 / b) y
def auxDef_12768 (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, aux_sym_6687 D b (aux_sym_47 γ y)
def subgroupDef_26 (M b : ℕ) : Prop := D.aux_sym_5807 M ≤ Subgroup.closure {γ ∈ D.aux_sym_5807 M | aux_sym_4990 b γ} ∧
  ∀ γ ∈ D.aux_sym_5807 1, ∃ t, aux_sym_4990 b t ∧ t ∈ D.aux_sym_5807 1 ∧ t⁻¹ * γ ∈ D.aux_sym_5807 M
def AuxNs3778 (a b : ℕ) : Prop := ∀ U y N v, aux_sym_6687 D a y → D.aux_sym_5787 U y → D.AuxNs244 U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def complexDistFinsetDef_2 {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (𝔉 : aux_sym_3583 D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  AuxNs6792 D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (aux_sym_3583 D.n ℝ)) (v : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → aux_sym_3583 D.n ℝ) (w : ℂ → aux_sym_5046 D.n ℂ),
      D.AuxNs4853 y ∧ aux_sym_9078.aux_sym_8435 (aux_sym_9078.aux_sym_6188 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ aux_sym_9078.mvpolyComplexDistDef_12 1 (aux_sym_9078.aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.AuxNs5301 (w t) (y t)
def AuxNs5826 {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, 𝔉 (aux_sym_47 γ y)) ∧
  (∀ U y N v, 𝔉 y → D.aux_sym_5787 U y → D.AuxNs244 U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ complexDistFinsetDef_2 D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : aux_sym_10109)
structure AuxNs3439 : Prop where
  nm : ∀ D M R, aux_sym_2788 D R → AuxNs34 M R → AuxStruct196 (S.C D) M (F R)
  aux_sym_8744 : ∀ D D' α z M M' R, aux_sym_2788 D R → aux_sym_2788 D' R → AuxNs34 M R → AuxNs34 M' R → AuxNs4330 R α → auxDef_6426 ℝ R z → aux_sym_3340 D D' α z →
    aux_sym_7604 (F R) (complexDef_366 D.X ((S.C D).θ M) fun y => (S.C D').θ M' (aux_sym_4062 α *ᵥ y + z))
def auxDef_11663 : Prop := ∃ S, AuxNs3439 F S
def aux_sym_3415 : Prop := ∀ n (L : MatrixSumStruct n) R, aux_sym_6058 R → aux_sym_270 L R → ∀ J ∈ aux_sym_8060 L, ∃ J' ∈ aux_sym_94 L J, auxDef_6426 ℝ (F R) J'
def auxDef_12687 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_12768 D (F R) ∧ AuxNs3778 D R (F R) ∧ ∀ M, 0 < M → M ≤ R → subgroupDef_26 D M (F R)
def auxDef_37 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs6837 (S.C D) (F R)
def aux_sym_6091 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs4246 (S.C D) (F R)
def auxDef_13293 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs1367 (S.C D) (F R)
def aux_sym_7375 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b, aux_sym_6058 b → D.n ≤ b → aux_sym_1701 b (C.ζ 3) → AuxNs6837 C b → AuxNs4246 C b → AuxNs1367 C b → auxDef_4024 C (A 1 b)
def aux_decl_357 (n b δ e : ℕ) : ℕ := aux_sym_8248 (n ^ 2 + 60) (δ + e + b)
def AuxNs539 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs5826 D ((S.C D).θ 3) (F R) (aux_decl_357 D.n (F R))
def auxDef_8018 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ b, AuxNs5826 D (C.θ 3) b (aux_decl_357 D.n b)
def auxDef_14114 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ b c, (∀ e, Monotone (c · e)) ∧ AuxNs5826 D (C.θ 3) b c

def mvpolyComplexEvalDef_39 (D : AuxStruct54) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (aux_sym_3583 D.n ℝ)) : Prop :=
  {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 θ) D.aux_sym_1043 V W}.Finite ∧ ({W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 θ) D.aux_sym_1043 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 θ) D.aux_sym_1043 V W → ∀ c : Fin (aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ AuxNs781 K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def auxDef_2795 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b c, aux_sym_6058 b → D.n ≤ b → C.r 3 ≤ b → aux_sym_1701 b (C.ζ 3) → auxDef_4024 C b → AuxNs5826 D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → AuxNs317 d K → AuxNs6792 D.X (C.θ 3) K δ V →
    mvpolyComplexEvalDef_39 D (C.θ 3) K ((aux_sym_8248 3 b * (c (δ + 1) (aux_sym_8248 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, aux_sym_9078.F.auxDef_1201 D.X (aux_sym_9078.F.aux_sym_4243 (C.θ 3)) D.aux_sym_1043 V W → ∃ U y, D.aux_sym_7570 U y ∧ IsLeast {S | D.aux_sym_1043 S ∧ W ⊆ S} (aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)) ∧
      aux_sym_2902.AuxNs4273 U ((aux_sym_8248 3 b * (c (δ + 1) (aux_sym_8248 2 b) + 1) * d) ^ aux_sym_8248 2 b)
structure aux_sym_3755 {D : AuxStruct54} (C : D.AuxNs171) (M b : ℕ) : Prop where
  aux_sym_7269 : aux_sym_6058 b ∧ D.n ≤ b ∧ AuxNs34 M b
  nm : AuxStruct196 C 3 b ∧ AuxStruct196 C M b
  aux_sym_8744 : ∀ γ ∈ D.aux_sym_5807 1, aux_sym_7604 b (complexDef_366 D.X (C.θ M) fun y => C.θ M (aux_sym_47 γ y)) ∧ aux_sym_7604 b (complexDef_366 D.X (C.θ M) (C.θ 3))
  gen : subgroupDef_26 D M b
  aux_sym_822 : auxDef_4024 C b
def auxDef_9234 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M b c, aux_sym_3755 C M b → (∀ e, Monotone (c · e)) → AuxNs5826 D (C.θ 3) b c → ∀ J ∈ aux_sym_8060 D.L, D.y₀ ∈ aux_sym_94 D.L J →
  ∃ (r : ℕ) (θ : Fin r → aux_sym_2504 D.L J → ℂ), ∃ ζ, AuxNs400 D.L J θ M (A 30 b) ζ ∧
    AuxNs203 D.L J θ M ζ (fun δ e => aux_sym_8248 9 (c (aux_sym_8248 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def auxDef_8034 : Prop := ∀ (D : AuxStruct54) M, 0 < M → 3 ∣ M → ∃ (C : D.AuxNs171) (b : ℕ), aux_sym_3755 C M b
def auxDef_8296 : Prop := auxDef_8034 → auxDef_9234 → (auxDef_14114 → auxDef_122) ∧ (auxDef_8018 → AuxNs2861)
structure AuxNs149 : Prop where
  aux_sym_8744 : AuxStruct114 F ∧ ∀ R, aux_sym_6058 R → F R ≤ ack 10 R
  nm : AuxNs3439 F S
  aux_sym_3129 : aux_sym_3415 F
  red : auxDef_12687 F
  ar : auxDef_37 F S ∧ aux_sym_6091 F S ∧ auxDef_13293 F S
  aux_sym_4293 : AuxNs539 F S
def auxDef_6280 : Prop := aux_sym_7375 → auxDef_9234 → ∀ F S, AuxNs149 F S → AuxNs2938

end aux_sym_4729
