import Proofs.MatrixLinear.AbMatrixLinearNs2738

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.H
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 submodule_iff_lem_134)
open PureShimura.MatrixLinearNs806 (matrixLinearDef_916)
open PureShimura.MatrixLinearNs806.MatrixLinearNs1450 (submodule_iff_lem_46 matrix_iff_lem_144)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 matrix_lt_lem_32)
variable {D : PolynomialRingsNs280} {G : Type} [Group G] {ρ : Bool → G →* D.core_arithmetic_eq_of_matrix_lem_476 3} {𝒯 : Set (Bool → IsPolynomialRingsEqPred490 D.n ℝ)} {A : Set G}

def absDef_232 (R : Type) [CommRing R] : D.core_arithmetic_eq_of_matrix_lem_476 3 →* CoreArithmeticNs1920 D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype)
def matrixLinearDef_426 {R : Type} [CommRing R] (v : CoreArithmeticNs1920 D.n R) : Subgroup (D.core_arithmetic_eq_of_matrix_lem_476 3) where
  carrier := {δ | Commute (absDef_232 R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (absDef_232 R).toHomUnits a) h
theorem IsSubmoduleAbsExistsPred2 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) : submoduleDef_244 γ⁻¹.1.1 * submoduleDef_244 γ.1.1 = 1 := (matrix_linear_eq_lem_8980 γ.1).2
theorem polynomial_rings_eq_lem (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) : submoduleDef_244 γ.1.1 * submoduleDef_244 γ⁻¹.1.1 = 1 := (matrix_linear_eq_lem_8980 γ.1).1
theorem matrix_linear_eq_lem_3418 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (x : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction γ.1 (arithmeticAction γ⁻¹.1 x) = x :=
  (core_arithmetic_eq_lem_24950 _ _ _).symm.trans ((congrArg (arithmeticAction · x) (mul_inv_cancel γ.1)).trans (core_arithmetic_eq_lem_248 x))
theorem matrix_le_lem_248 (a : IsPolynomialRingsEqPred490 D.n ℤ) : submoduleDef_244 (ad D.L ℤ a) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) := by
  rw [matrix_eq_lem_2154, matrix_iff_lem_144]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem matrix_linear_exists_lem_1464 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.CanonicalHeights)
include lv
theorem polynomial_rings_eq_lem_90 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem matrix_linear_eq_lem_1678 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ (arithmeticAction γ.1 x) = submoduleDef_244 γ.1.1 * ad D.L ℝ x * submoduleDef_244 γ⁻¹.1.1 := matrix_linear_eq_lem_7176 (polynomial_rings_eq_lem_90 lv γ) x
theorem core_arithmetic_eq_lem_4906 (γ δ : D.core_arithmetic_eq_of_matrix_lem_476 3) (a b : IsPolynomialRingsEqPred490 D.n ℝ) (y : CoreArithmeticNs1920 D.n ℤ) :
    submoduleDef_244 γ.1.1 * complexAnalyticDef_62 (arithmeticAction γ⁻¹.1 a) (arithmeticAction δ⁻¹.1 b) (submoduleDef_244 y) * submoduleDef_244 δ⁻¹.1.1 = complexAnalyticDef_62 a b (submoduleDef_244 (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [core_arithmetic_eq_lem_20202, core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_1678 lv, matrix_linear_eq_lem_1678 lv, inv_inv, inv_inv, matrix_eq_lem_284, matrix_eq_lem_284]
  linear_combination (norm := noncomm_ring) polynomial_rings_eq_lem γ * ad D.L ℝ a * submoduleDef_244 γ.1.1 * submoduleDef_244 y * submoduleDef_244 δ⁻¹.1.1 -
    submoduleDef_244 γ.1.1 * submoduleDef_244 y * submoduleDef_244 δ⁻¹.1.1 * ad D.L ℝ b * polynomial_rings_eq_lem δ
theorem cont_abs_mem_lem_2 (F : ConvexMeasureNs1988 ρ 𝒯) {i j Λ} (h : MatrixLinearNs92 (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : complexAnalyticDef_62 (τ j) (τ i) (submoduleDef_244 y) ∈ submoduleDef_294 Λ)
    (γ : G) : complexAnalyticDef_62 (τ j) (τ i) (submoduleDef_244 ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ submoduleDef_294 Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (submodule_mem_lem_328 hy)) e
  rw [core_arithmetic_eq_zero_lem_842, map_inv, map_inv] at k
  exact core_arithmetic_eq_lem_4906 lv (ρ j γ) (ρ i γ) _ _ y ▸ matrix_linear_mem_lem_2478 (h γ) _ k
theorem matrix_linear_mem_lem_2658 (F : ConvexMeasureNs1988 ρ 𝒯) {W : MatrixLinearNs1520 D.n} (h : ∀ γ, ∀ a ∈ W, submoduleDef_162 (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ matrixLinearDef_666 W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ matrixLinearDef_666 W := by
  obtain ⟨k, z, matrixMatrixDef_208, sp⟩ := WittSubspaceNs26.submodule_exists_lem W
  have i : MatrixLinearNs92 (ρ false) (ρ false) (ad D.L ℤ '' {a | submoduleDef_248 a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show submoduleDef_248 _ ∈ W by rw [matrix_linear_eq_of_matrix_lem_974]; exact h γ _ q, matrix_linear_eq_lem_7176 (R := ℤ) (polynomial_rings_eq_lem_90 lv _) a⟩
  obtain ⟨u, hu, e⟩ := matrix_linear_mem_of_submodule_lem_68 LinearMap.id ((matrixLinearDef_666 W).map (matrixDef_478 D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, submodule_iff_lem_144 q, (matrix_le_lem_248 a).symm⟩) _ (F.key false false _ i t ht t' ht' (matrixDef_478 D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, matrixMatrixDef_208 i, rfl⟩, matrix_le_lem_248 _⟩) (sp m))))
  exact matrix_inj_exists_lem D.mem (e.trans (matrix_linear_eq_lem_4996 _ x).symm) ▸ hu
end

def IsMatrixLinearMemPred30 (σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set G) (y : CoreArithmeticNs1920 D.n ℤ) : Set (CoreArithmeticNs1920 D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem matrix_linear_mem_lem_1312 {σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3} {y : CoreArithmeticNs1920 D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ IsMatrixLinearMemPred30 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem matrix_linear_le_lem_1484 {σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3} {y : CoreArithmeticNs1920 D.n ℤ} : y ∈ IsMatrixLinearMemPred30 σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem {n c : ℕ} {w : Fin n → G} {o : G → CoreArithmeticNs1920 D.n ℤ} (hw : ∀ i, ConvexMeasureNs104 A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ submoduleDef_294 (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ submoduleDef_294 (Set.range (o ∘ w)) = submoduleDef_294 (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (matrix_linear_mem_of_submodule_lem_68 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem matrix_linear_le_lem_1664 (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (cg : IsLinIndepExistsPred6) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.core_arithmetic_eq_of_matrix_lem_476 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → D.ArtinGaloisNs1668 U τ → D.MatrixLinearNs80 U N v → (N : ℝ) ≤ B → Stab (complexAnalyticDef_62 τ τ) (IsMatrixLinearMemPred30 σ σ' A y) →
      (∀ z ∈ submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y), Commute z (submoduleDef_244 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, Commute (matrix_linear_exists_lem_470 l z) (matrix_linear_exists_lem_470 l v)) → l ∣ m := by
  obtain ⟨c₁, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := matrix_linear_eq_of_mvpoly_poly_lem hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (matrix_linear_exists_lem_1464 hB _))
    (hN.trans (matrix_linear_exists_lem_1464 hB _)) (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def IsAbsExistsPred358 : Set (D.core_arithmetic_eq_of_matrix_lem_476 3 × D.core_arithmetic_eq_of_matrix_lem_476 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def IsMatrixLinearMemPred80 : Set (CoreArithmeticNs1920 D.n ℤ) := IsMatrixLinearMemPred30 (MonoidHom.fst _ _) (MonoidHom.snd _ _) (IsAbsExistsPred358 ρ A) 1
theorem matrix_linear_mem_lem_2184 (gen : Submonoid.closure A = ⊤) (j : Bool) : MatrixLinearNs92 (ρ j) (ρ false) (IsMatrixLinearMemPred80 ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (IsAbsExistsPred358 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  matrix_linear_mem_lem_1312 (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem matrix_linear_mem_lem_544 {P : CoreArithmeticNs1920 D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ IsMatrixLinearMemPred80 ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ IsMatrixLinearMemPred80 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem matrix_linear_mem_lem_1950 {l : ℕ} {v v' : CoreArithmeticNs1920 D.n (ZMod l)} (hl : ∀ γ, absDef_232 _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * absDef_232 _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ IsMatrixLinearMemPred80 ρ A, Commute (matrix_linear_exists_lem_470 l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ matrixLinearDef_426 v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := matrix_linear_mem_lem_544 (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.core_arithmetic_eq_of_matrix_lem_476 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ matrixLinearDef_426 v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem matrix_linear_eq_lem_13658 : IsMatrixLinearEqPred574 := fun lv eq un artin_galois_le_of_submodule_sum_lem cg D => by
  obtain ⟨c, rr⟩ := matrix_linear_le_lem_1664 artin_galois_le_of_submodule_sum_lem cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_step_hyp_1910 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
    have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 b b) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
      (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => cont_abs_mem_lem_2 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (IsAbsExistsPred358 ρ A) 1 B U _ N v hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_hyp_1910 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => core_arithmetic_eq_zero_lem_842 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, matrix_linear_eq_zero_lem_986, sub_zero] at k)).symm⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l v' hl => abelian_heights_eq_lem_2914 l (matrix_linear_mem_lem_1950 hl)⟩
    rw [matrix_linear_eq_lem_1678 lv]
    refine matrix_linear_mem_lem_2478 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
    rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← matrix_linear_eq_lem_7996, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : MatrixLinearNs92 (ρ false) (ρ false) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => matrix_linear_mem_lem_1312 (top γ)
    have val_lt_lem_128 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have matrixLinearDef_1370 : Stab (complexAnalyticDef_62 (s false) (s false)) (IsMatrixLinearMemPred30 (ρ false) (ρ false) A (ρ false T).1.1) := matrix_linear_mem_of_submodule_lem_68 _ _ fun z hz => by
      obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split
      rw [← core_arithmetic_eq_zero_lem_842 _ _ Z Z]
      refine add_mem (matrix_linear_ne_zero_lem_38 _ st s hs _ (submodule_mem_lem_328 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := matrix_linear_eq_lem_1678 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [matrix_linear_mem_lem_1776] at this
      simp only [val_lt_lem_128]
      rw [core_arithmetic_eq_lem_20202, congrArg (· * submoduleDef_244 _) this, mul_assoc, IsSubmoduleAbsExistsPred2, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN matrixLinearDef_1370).imp (fun h => ⟨s false - arithmeticAction (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l hl => abelian_heights_eq_lem_2914 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ matrixLinearDef_426 (submoduleDef_244 v) := h _ (submodule_mem_lem_328 ⟨γ, top γ, rfl⟩)
      have m' : Commute (submoduleDef_244 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (submoduleDef_244 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (matrix_linear_mem_lem_2478 (st γ) _ (matrixLinearDef_1370 _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)))).mul_left m'
      rw [matrix_eq_lem_284, matrix_eq_lem_284, core_arithmetic_eq_lem_20202, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (submoduleDef_244 (ρ false γ).1.1), IsSubmoduleAbsExistsPred2, mul_one,
        mul_assoc (submoduleDef_244 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), polynomial_rings_eq_lem, mul_one, ← matrix_linear_eq_lem_1678 lv, ← matrix_linear_eq_lem_7996, ← matrix_linear_eq_lem_1678 lv] at this
      exact this
    · rw [mulVec_sub, matrix_linear_eq_zero_lem_986, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (polynomial_rings_eq_lem_90 lv _) hn.1)).1 k
      have tensorPower : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (core_arithmetic_eq_lem_248 _).symm
        | succ k ih => rw [pow_succ, core_arithmetic_eq_lem_24950, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (tensorPower k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [val_lt_lem_128] using hl γ

variable {U V W : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_iff_lem_1152 : x ∈ matrixLinearDef_666 (matrixLinearDef_916 D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 U :=
  ⟨fun h a m => matrix_linear_iff_lem_1258.2 fun φ => by rw [submodule_mem_lem_92, matrix_eq_lem_1910]; exact neg_mem (submodule_iff_lem_46.1 (matrix_linear_iff_lem_1258.1 h φ) a m),
    fun h => matrix_linear_iff_lem_1258.2 fun φ => submodule_iff_lem_46.2 fun a m => by rw [matrix_eq_lem_1910, ← submodule_mem_lem_92]; exact neg_mem (matrix_linear_iff_lem_1258.1 (h a m) φ)⟩
theorem matrix_linear_le_lem_190 : D.Sub (matrixLinearDef_916 D U U) := fun u p u' p' => submodule_iff_lem_46.2 fun c k => by
  rw [matrix_linear_eq_lem_128, matrix_eq_lem_1910 u]
  exact add_mem (submodule_iff_lem_46.1 p' _ (submodule_iff_lem_46.1 p c k)) (neg_mem (submodule_iff_lem_46.1 p _ (submodule_iff_lem_46.1 p' c k)))
theorem submodule_mem_lem_280 (pf : D.deriv_sum_eq_of_coeff_lem V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ matrixLinearDef_916 D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [matrix_linear_eq_lem_128, matrix_eq_lem_1910 (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (submodule_iff_lem_46.1 (h b p) c (le q))) (submodule_iff_lem_46.1 (h c q) b (le p))) (pf.ge m)
theorem tot_deg_ne_zero_lem_2 (a : D.ConvexMeasureNs1540 U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : matrixLinearDef_666 (matrixLinearDef_916 D U U) ⊓ D.pp y ≤ matrixLinearDef_666 W := fun x m => by
  rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 a.1 m.2, matrix_eq_lem_1910 y x]
  exact matrix_linear_mem_of_submodule_lem_100 (fun u p u' q => submodule_iff_lem_144 (b u p u' q)) y a.2.2 _ (neg_mem (matrix_linear_mem_of_submodule_lem_232 (matrix_linear_iff_lem_1152.1 m.1) y a.2.2))
theorem matrix_linear_le_lem_2152 (t : D.CoreArithmeticNs236 V y) (o : D.ArtinGaloisNs1668 W y) (le : V ≤ W) (h : matrixLinearDef_666 W ⊓ D.pp y ≤ matrixLinearDef_666 V) : W ≤ matrixLinearDef_916 D V V :=
  fun a m => submodule_iff_lem_46.2 fun b q => by
  have s := t.1.2.1
  rw [matrix_eq_lem_1910]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [matrix_linear_eq_lem_128]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := WittSubspaceNs26.matrix_linear_mem_lem_2298 o (o.2.2 a m)
    refine submodule_eq_lem_226.ge ⟨x1, submodule_matrix_iff_lem_6.2 ?_⟩
    rw [← matrix_eq_lem_2154, ← add_sub_cancel_right (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a)), ← matrix_linear_eq_lem_7480, sub_mulVec]
    refine sub_mem (h ⟨matrix_linear_iff_lem_510 o.2.1 _ (add_mem (submodule_iff_lem_144 m) c) _ (submodule_iff_lem_134 le x1), ?_⟩) (matrix_linear_iff_lem_510 s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, matrix_linear_eq_lem_128, matrix_eq_lem_1910 _ y, mulVec_add, matrix_linear_eq_lem_10982 (x := ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, sum_eq_zero_lem_176,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem matrix_linear_prop_of_matrix_lem (lv : F.CanonicalHeights) (F : ConvexMeasureNs1988 ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.ConvexMeasureNs1540 U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, arithmeticAction (ρ false γ).1 x ∈ matrixLinearDef_666 U) → x ∈ matrixLinearDef_666 W) ∧ ∀ t ∈ 𝒯, D.ArtinGaloisNs1668 W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ matrixLinearDef_666 W ↔ ∀ γ, arithmeticAction (ρ false γ).1 x ∈ matrixLinearDef_666 U := ⟨⨅ γ, U.comap (submoduleDef_162 (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, submodule_iff_lem_170, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [submodule_matrix_iff_lem_6, WittSubspaceNs26.matrix_linear_eq_lem_8040]⟩
  have st : ∀ γ, ∀ x ∈ matrixLinearDef_666 W, arithmeticAction (ρ false γ).1 x ∈ matrixLinearDef_666 W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, core_arithmetic_eq_lem_24950] at this
  have k := @matrix_linear_mem_lem_2658 _ _ _ _ _ lv F W fun γ b m => matrix_linear_iff_lem_854.1 (by rw [WittSubspaceNs26.matrix_eq_lem_522, WittSubspaceNs26.matrix_linear_eq_lem_8040]; exact st γ _ (submodule_iff_lem_144 m))
  have matrix_linear_le_of_matrix_lem_2 : ∀ (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) b c, arithmeticAction γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (arithmeticAction γ.1 b) *ᵥ arithmeticAction γ.1 c := fun γ => MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 lv γ))
  have le : matrixLinearDef_666 W ≤ matrixLinearDef_666 U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, core_arithmetic_eq_lem_248] at this
  refine ⟨W, matrix_linear_iff_lem_238.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => matrix_linear_iff_lem_854.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← matrix_linear_eq_lem_6016, matrix_linear_le_of_matrix_lem_2]
    exact matrix_linear_iff_lem_510 a.2.1 _ ((mem _).1 (submodule_iff_lem_144 p) γ) _ ((mem _).1 (submodule_iff_lem_144 q) γ)
  · rw [← sub_add_cancel (t false) (s false), matrix_linear_eq_lem_7480, add_mulVec]
    refine add_mem (k ht hs (submodule_iff_lem_144 p)) ((mem _).2 fun γ => ?_)
    rw [matrix_linear_le_of_matrix_lem_2, ← sub_add_cancel (arithmeticAction (ρ false γ).1 (s false)) (s false), matrix_linear_eq_lem_7480, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (submodule_iff_lem_144 p)))) (matrix_linear_iff_lem_510 a.2.1 _ a.2.2 _ ((mem _).1 (submodule_iff_lem_144 p) γ))

theorem polynomial_rings_eq_lem_1062 : IsMatrixLinearEqPred136 := fun lv _ val_fld_3436 val_fld_3346 _ _ polyIdealPrimeDef D => by
  obtain ⟨c, polyIdealPrimeDef⟩ := polyIdealPrimeDef D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ha' hd hN hn => ?_⟩
  have matrix_linear_eq_lem_6810 : ∀ {U y}, D.ArtinGaloisNs1668 U y → D.ConvexMeasureNs1540 (matrixLinearDef_916 D U U) y := fun o => ⟨o.1, matrix_linear_le_lem_190, matrix_linear_iff_lem_1152.2 o.2.2⟩
  obtain ⟨W, le, mem, matrix_linear_prop_lem_2132⟩ := matrix_linear_prop_of_matrix_lem lv F hs (matrix_linear_eq_lem_6810 (abelian_heights_eq_lem_404 ha.1))
  obtain ⟨V, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (val_fld_3346 D W _).1 (matrix_linear_prop_lem_2132 s hs)
  have pf := ((val_fld_3346 D V _).2 linear_recurrence_eq_lem_500).2.1
  have linear_recurrence_eq_lem_844 : matrixLinearDef_666 W ⊓ D.pp (s false) ≤ matrixLinearDef_666 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submodule_iff_lem_134 linear_recurrence_eq_lem_486)) (by
    rw [finrank_eq_lem_152 (matrix_linear_prop_lem_2132 s hs), finrank_eq_lem_152 linear_recurrence_eq_lem_500.1]
    exact Nat.mul_le_mul_left 2 ((val_fld_3436 D W _ (matrix_linear_prop_lem_2132 s hs)).2.1 V linear_recurrence_eq_lem_500.1 linear_recurrence_eq_lem_320.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ (matrix_linear_eq_lem_13516 hn.1).2.1 ((inf_le_inf_right _ (submodule_iff_lem_134 (linear_recurrence_eq_lem_486.trans le))).trans (tot_deg_ne_zero_lem_2 ha.1 ha.2))
  have o' := abelian_heights_eq_lem_404 ha'.1
  have m0 := (((val_fld_3436 D U' _ o').2.1 _ (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_6810 o')) fun _ m => ⟨m.1, submodule_iff_lem_134 (fun a q => submodule_iff_lem_46.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tot_deg_ne_zero_lem_2 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (matrix_linear_eq_lem_6810 hn).2.2 (matrix_linear_eq_lem_6810 o').2.2⟩
  have log_sum_prod_exists_lem : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have abelian_heights_eq_lem_2914 : D.submoduleDef_14 (τ false) ≤ matrixLinearDef_916 D W W := sInf_le (matrix_linear_eq_lem_6810 (matrix_linear_prop_lem_2132 τ hτ)).2
  obtain ⟨M, n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef U' V _ N' hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun z q => submodule_mem_lem_280 pf le_rfl fun a h => matrix_linear_le_lem_2152 linear_recurrence_eq_lem_500 (matrix_linear_prop_lem_2132 s hs) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844
    (submodule_mem_lem_280 pf linear_recurrence_eq_lem_486 (fun a h => abelian_heights_eq_lem_2914 (ha'.2 z q a (log_sum_prod_exists_lem h))) a h)) pf hd
  refine ⟨V, M, fun h0 => core_arithmetic_le_lem_5916 ?_, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (submodule_iff_lem_198 (U := V) (W := ⊥)).2 (fun w k => ?_) (linear_recurrence_eq_lem_844 ⟨WittSubspaceNs26.matrix_linear_mem_lem_2298 (matrix_linear_prop_lem_2132 s hs) (mem x fun γ =>
      matrix_linear_iff_lem_1152.2 ((matrix_linear_iff_lem_208 p (abelian_heights_eq_lem_404 ha.1) _).1 (core_arithmetic_le_lem_5742 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura.MatrixLinearNs1216.Ab
