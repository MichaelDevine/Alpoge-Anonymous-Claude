import Proofs.NumberField.NumberFieldPlaceDerivation2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial NumberField Module Matrix Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303
open Fintype (card)

def cardDef_142 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def AuxNs5600 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.aux_sym_6674 (𝒢.D ∘ e) y).row

def derivationDef_78 : Prop := derivationMvpolyLogDef → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.AuxNs447 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.AuxNs74 X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def AuxNs1087 : Prop := derivationMvpolyLogDef → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.AuxNs447 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.AuxNs1374 a X L 2 →
  (∀ l, 𝒢.aux_sym_8954 X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.aux_sym_6674 (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.aux_sym_6674 𝒢.D g).map (algebraMap F₀ F)

def mvpolyRingHomAevalDef_10 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def AuxNs1887 : Prop := AuxNs5201 → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, aux_sym_388 g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def AuxNs2917 : Prop := derivationMvpolyLogDef → logDef_148 → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.aux_decl_607 (auxDef_6511 a β) X L (depth a β * L) J →
    𝒢.AuxNs1374 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) 6 ∧ 𝒢.AuxNs1374 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) 2

def numberFieldDerivationMvpolyDef_5 : Prop := auxDef_12666 → AuxNs4631 → derivationMvpolyLogDef → auxDef_10347 → AuxNs5600 → derivationDef_78 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.AuxNs447 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.AuxNs1374 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.aux_sym_8954 X L (c k)) → Function.Surjective ε.e →
  𝒢'.AuxNs220 (aux_sym_3113 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) ξ →
  auxDef_11208 (aux_sym_3113 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, aux_sym_388 (auxDef_4738 0 (aux_sym_3113 a β)) (τ l)) ∧
      𝒢'.AuxNs220 (2 * auxDef_4738 0 (aux_sym_3113 a β)) X (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1) f ∧
      LinearIndependent F (𝒢'.aux_sym_6674 (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.aux_sym_57 (auxDef_6511 a β) (X ^ size (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def numberFieldMvpolyFinrankDef_59 : Prop := derivationMvpolyLogDef → AuxNs1887 → AuxNs1087 → mvpolyRingHomAevalDef_10 →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.AuxNs447 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  AuxNs5201 → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → auxDef_6511 a β ≤ L →
  𝒢.AuxNs1374 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) 2 →
  (∀ k, 𝒢.aux_sym_8954 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, aux_sym_388 (auxDef_4738 0 (aux_sym_3113 a β)) (τ l)) →
  𝒢'.AuxNs220 (2 * auxDef_4738 0 (aux_sym_3113 a β)) X (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.aux_sym_6674 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.AuxNs345 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.aux_sym_6674 (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.aux_sym_6674 𝒢.D f₀).map Rat.cast

def linIndepExpDef : Prop := derivationMvpolyLogDef → linIndepExpDef_2 → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.aux_decl_607 (auxDef_6511 a β) X L (depth a β * L) J →
  𝒢.AuxNs345 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.aux_sym_6674 𝒢.D f₀).row →
    AuxNs4713 (𝒢.z.val ∘ f₀) (𝒢.aux_sym_6674 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def numberFieldDerivationMatrixDef_3 : Prop := numberFieldDerivationMatrixDef → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.aux_sym_57 n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.aux_sym_6674 u f = U.map Rat.cast → (∀ w i, AuxNs3116 w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      auxDef_2803 N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.aux_sym_6674 u ξ)

def AuxNs121 : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def numberFieldMatrixDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → auxDef_2803 N Λ x Z → auxDef_2803 N Λ' x Z

def logDef_128 : Prop := logDef_148 → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → auxDef_6511 a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6)
    1 ≤ J ∧ 4 * (auxDef_6511 a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
