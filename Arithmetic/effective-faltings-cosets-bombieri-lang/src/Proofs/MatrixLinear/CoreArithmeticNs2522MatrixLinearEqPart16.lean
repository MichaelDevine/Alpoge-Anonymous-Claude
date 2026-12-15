import Proofs.MatrixLinear.CoreArithmeticNs2522CoeffNatDegPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522ArtinGaloisNs2078

section

open ExplicitBounds ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : CombinatoricsGraphNs30 g k C Γ}
  {F F' F'' G G' : MatrixStruct42 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → MatrixStruct42 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem matrix_linear_eq_lem_13300 (n : ℕ) (a b : MatrixStruct42 (Fin g)) :
    wittSubspaceDef_82 (n • a) b = n * wittSubspaceDef_82 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668]

theorem matrix_linear_eq_lem_7806 (n : ℕ) (a b : MatrixStruct42 (Fin g)) :
    wittSubspaceDef_82 a (n • b) = n * wittSubspaceDef_82 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_21946]

theorem core_arithmetic_exists_lem_126 {n : ℕ} (h : n ≠ 0) (a : MatrixStruct42 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace CombinatoricsGraphNs30

theorem core_arithmetic_exists_lem_1272 {a b : MatrixStruct42 (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, wittSubspaceDef_82 a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, core_arithmetic_eq_lem_18276 l l'⟩

theorem core_arithmetic_eq_zero_lem_350 {m n : ℕ} {a : MatrixStruct42 (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem core_arithmetic_iff_lem_664 {a a' : MatrixStruct42 (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem core_arithmetic_exists_lem_580 (σ : Γ) (a' : MatrixStruct42 (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem CoreArithmeticNs218.smul (h : X.CoreArithmeticNs218 F) (c : ℂ) : X.CoreArithmeticNs218 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [core_arithmetic_eq_lem_356, h.2 l hl]⟩

theorem CoreArithmeticNs218.complex_analytic_prop_lem_48 (h : X.CoreArithmeticNs218 F) {b : MatrixStruct42 (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * wittSubspaceDef_82 b l = z) :
    X.CoreArithmeticNs218 (TorusFourierNs22.complex_analytic_prop_lem_48 1 b F) := by
  refine ⟨h.1.complex_analytic_prop_lem_48 X.absDef_314 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [complex_analytic_eq_lem_106, complex_analytic_eq_lem_106, add_comm,
    core_arithmetic_eq_zero_lem_1002 _ b, matrix_linear_eq_lem_7806, Nat.cast_ofNat, hz, core_arithmetic_eq_lem_5658 z]
  push_cast
  ring

theorem CoreArithmeticNs218.core_arithmetic_eq_lem_7818 (h : X.CoreArithmeticNs218 F) {l y : MatrixStruct42 (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * wittSubspaceDef_82 l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [TorusFourierNs22.complex_analytic_prop_lem_48, matrix_linear_eq_lem_13300, core_arithmetic_eq_lem_5658 (t := 0) z (by
    norm_cast; push_cast; linarith), matrix_linear_ne_zero_lem_794, one_mul] at e

theorem matrix_linear_eq_lem_3704 : X.CoreArithmeticNs218 (matrixDef_518 X.Ω) := by
  refine ⟨X.absDef_314.complex_analytic_prop_lem_72, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← core_arithmetic_eq_zero_lem_986,
    X.absDef_314.complex_analytic_eq_lem_76, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem CoreArithmeticNs218.matrix_linear_iff_lem_10 (h : X.CoreArithmeticNs218 F) : AbelianHeightsNs520 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem core_arithmetic_eq_lem_11064 (b) : X.CoreArithmeticNs218 (X.matrix_linear_prop_lem_16 b) := by
  unfold matrix_linear_prop_lem_16
  split_ifs with h
  · exact CombinatoricsGraphNs30.matrix_linear_eq_lem_3704.complex_analytic_prop_lem_48 fun l hl => core_arithmetic_eq_lem_12668 _ l 16 ▸ h l hl
  · simpa using (CombinatoricsGraphNs30.matrix_linear_eq_lem_3704 (X := X)).smul 0

theorem matrix_linear_eq_zero_lem_1394 {r : ℕ} (h : AbelianHeightsNs520 (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.polynomial_rings_exists_of_mvpoly_poly_lem_20 X.absDef_314 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (core_arithmetic_eq_zero_lem_350 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, core_arithmetic_eq_lem_118, core_arithmetic_exists_lem_126 h₀, X.exponent]

theorem supp_exists_of_mvpoly_poly_lem_22 (σ : Γ) (M₀ : M ≠ 0) {x' : MatrixStruct42 (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.MatrixLinearNs944 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.core_arithmetic_exists_lem_580 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← core_arithmetic_iff_lem_664 ha, e, mul_smul, core_arithmetic_exists_lem_126 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, core_arithmetic_exists_lem_126 h₀]

theorem MatrixLinearNs944.core_arithmetic_eq_lem_7988 (h : X.MatrixLinearNs944 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, core_arithmetic_exists_lem_126 h₀, hx]
  simpa only [core_arithmetic_exists_lem_126 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem MatrixLinearNs944.trans (h : X.MatrixLinearNs944 σ F F') (h' : X.MatrixLinearNs944 τ F' F'') :
    X.MatrixLinearNs944 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((core_arithmetic_iff_lem_664 ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem matrix_linear_prop_lem_636 (hF : X.CoreArithmeticNs218 F) {n : ℕ} (n₀ : n ≠ 0)
    {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (matrixDef_518 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (16 * wittSubspaceDef_82
        (U a) (U b)))
    {β β' : MatrixStruct42 (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * wittSubspaceDef_82 (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * wittSubspaceDef_82 (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (complex_analytic_prop_lem_48 1 (32 • β) (matrixDef_518 X.Ω) ((16 * m) • a)) = d * complex_analytic_prop_lem_48 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have submodule_exists_of_sum_prod_lem (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * wittSubspaceDef_82 (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.core_arithmetic_exists_lem_580 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← core_arithmetic_iff_lem_664 hy, core_arithmetic_exists_lem_126 n₀, hl]
    obtain ⟨ν, h_step_hyp_23374, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [matrix_linear_eq_lem_13300, core_arithmetic_eq_lem_5658 (t := 0) z (by norm_cast; push_cast; linarith),
      matrix_linear_ne_zero_lem_794, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      complex_analytic_eq_lem_766 (r := 8 * wittSubspaceDef_82 (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 ((core_arithmetic_iff_lem_664 e n).2 hβ) h_step_hyp_23374
    obtain ⟨z₃, h₄⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 μ₀ hl
    obtain ⟨h_le_hyp_1426, h₅⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 μ₀ h_step_hyp_23374
    simp only [map_nsmul, hμ, hν, smul_add, core_arithmetic_exists_lem_126 n₀, core_arithmetic_eq_lem_16490,
      core_arithmetic_eq_lem_17964, matrix_linear_eq_lem_13300,
      matrix_linear_eq_lem_7806, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * h_le_hyp_1426), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨submodule_exists_of_sum_prod_lem, fun m a a' hm ha e' => ?_⟩
  have a₀ := core_arithmetic_eq_zero_lem_350 ha hm
  obtain ⟨ν, h_step_hyp_23374, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := submodule_exists_of_sum_prod_lem μ μ₀
  obtain ⟨w, hw⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 h_step_hyp_23374 ((core_arithmetic_iff_lem_664 e' _).2 ha)
  have h₁ : complex_analytic_prop_lem_48 1 (32 • β') F = complex_analytic_prop_lem_48 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [complex_analytic_eq_lem_106, core_arithmetic_eq_zero_lem_1002, matrix_linear_eq_lem_7806,
      matrix_linear_eq_lem_7806, core_arithmetic_eq_lem_5658 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      matrix_linear_ne_zero_lem_794, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.complex_analytic_prop_lem_48 submodule_exists_of_sum_prod_lem).core_arithmetic_eq_lem_7818 (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, h_step_hyp_23374, smul_zero])
    (by
      rw [matrix_linear_eq_lem_7806] at hw ⊢
      rw [matrix_linear_eq_lem_13300]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [complex_analytic_prop_lem_48, map_mul, mul_smul 16 m, matrix_linear_eq_lem_7806 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem core_arithmetic_exists_lem_1184 (σ : Γ) (b) :
    ∃ F', X.CoreArithmeticNs218 F' ∧ X.MatrixLinearNs944 σ (X.matrix_linear_prop_lem_16 b) F' := by
  unfold matrix_linear_prop_lem_16
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (CombinatoricsGraphNs30.matrix_linear_eq_lem_3704
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [TorusFourierNs6, core_arithmetic_eq_lem_12668] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 X.absDef_314 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : CoreArithmeticStruct10 (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • matrixDef_680 b) = 0 := by
    rw [mul_smul, core_arithmetic_exists_lem_126 (by omega), mul_smul, core_arithmetic_eq_lem_22874,
      core_arithmetic_exists_lem_126 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * wittSubspaceDef_82 (matrixDef_680 c) l = z := by
    simpa only [core_arithmetic_eq_lem_12668] using torus_fourier_prop_lem
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • matrixDef_680 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • matrixDef_680 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * wittSubspaceDef_82 (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 X.Ω) ((16 * m) • a)) =
        σ.1 (core_arithmetic_nonempty_lem 2 X.Ω 0 c) / complex_analytic_prop_lem_48 1 (32 • γ) F 0 * complex_analytic_prop_lem_48 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := CombinatoricsGraphNs30.matrix_linear_prop_lem_636 ⟨h₁, h₂⟩ n₀ hU (core_arithmetic_eq_zero_lem_350 (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [core_arithmetic_exists_lem_126 (by omega)])
    have v := (CombinatoricsGraphNs30.matrix_linear_prop_lem_636 ⟨h₁, h₂⟩ n₀ hU (core_arithmetic_eq_zero_lem_350 (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [core_arithmetic_exists_lem_126 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [core_arithmetic_exists_lem_126 (by omega)] at u v
    rw [smul_zero, ← witt_subspace_eq_lem_3402 X.absDef_314] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (CoreArithmeticNs218.complex_analytic_prop_lem_48 ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end CombinatoricsGraphNs30

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : CombinatoricsGraphNs30 g k C Γ}
  {F F' F'' G G' : MatrixStruct42 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → MatrixStruct42 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace CombinatoricsGraphNs30

theorem CoreArithmeticNs218.add (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G) : X.CoreArithmeticNs218 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [TorusFourierNs22.complex_analytic_prop_lem_48, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem MatrixLinearNs944.add (h : X.MatrixLinearNs944 σ F F') (h' : X.MatrixLinearNs944 σ G G') :
    X.MatrixLinearNs944 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem MatrixLinearNs944.smul (h : X.MatrixLinearNs944 σ F F') (c : ℂ) :
    X.MatrixLinearNs944 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem MatrixLinearNs944.symm (h : X.MatrixLinearNs944 σ F F') : X.MatrixLinearNs944 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem CoreArithmeticNs218.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := matrix_linear_eq_zero_lem_1394 (h.add (h'.smul (-1))).matrix_linear_iff_lem_10 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem MatrixLinearNs944.convex_measure_mem_lem_14 (h : X.MatrixLinearNs944 σ F F') (h' : X.MatrixLinearNs944 σ F F'')
    (t : X.CoreArithmeticNs218 F') (t' : X.CoreArithmeticNs218 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := supp_exists_of_mvpoly_poly_lem_22 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def submoduleDef_188 : Submodule ℂ (MatrixStruct42 (Fin g) → ℂ) where
  carrier := {F | X.CoreArithmeticNs218 F ∧ ∀ σ : Γ, ∃ F', X.CoreArithmeticNs218 F' ∧ X.MatrixLinearNs944 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.CoreArithmeticNs218 0 :=
      ⟨by simpa using X.absDef_314.complex_analytic_prop_lem_72.smul 0,
        fun l _ => funext fun a => by simp [complex_analytic_prop_lem_48]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem matrix_linear_prop_lem_1874 (σ : Γ) (w : X.submoduleDef_188) :
    ∃ w' : X.submoduleDef_188, X.MatrixLinearNs944 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem matrix_linear_eq_lem_12966 :
    ∃ a : Γ → X.submoduleDef_188 →+ X.submoduleDef_188, (∀ σ w, X.MatrixLinearNs944 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using matrix_linear_prop_lem_1874 (X := X)
  have u : ∀ σ (w w' : X.submoduleDef_188), X.MatrixLinearNs944 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).convex_measure_mem_lem_14 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem MatrixLinearNs2268.artin_galois_eq_lem_36 (M₀ : M ≠ 0) (h : X.MatrixLinearNs2268 M B F)
    (e : X.MatrixLinearNs944 σ F F') :
    X.MatrixLinearNs2268 M B F' where
  core_arithmetic_prop_lem_1492 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := supp_exists_of_mvpoly_poly_lem_22 σ n₀ hx
    rw [e' _ _ e]
    exact (h.core_arithmetic_prop_lem_1492 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := supp_exists_of_mvpoly_poly_lem_22 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end CombinatoricsGraphNs30

theorem CombinatoricsGraphNs30.matrix_linear_prop_lem_998 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.CombinatoricsGraphNs2 M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.MatrixLinearNs2268 M B (c • X.matrix_linear_prop_lem_16 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → MatrixStruct42 (Fin g) → ℂ, X.SchemesCurvesNs554 ψ ∧
      ∀ i, X.MatrixLinearNs2268 M (abelianHeightsDef_662 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := SubmoduleSumNcardStruct h.orbit
  obtain ⟨a, ha, mul, lin⟩ := matrix_linear_eq_lem_12966 (X := X)
  let w : CoreArithmeticStruct10 (Fin g) (16 * k) → X.submoduleDef_188 := fun b =>
    c • ⟨X.matrix_linear_prop_lem_16 b, core_arithmetic_eq_lem_11064 b, fun σ => core_arithmetic_exists_lem_1184 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : CoreArithmeticStruct10 (Fin g) (16 * k) × Fin r → X.submoduleDef_188 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (CoreArithmeticStruct10 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.MatrixLinearNs2268 M B (a (s j) (w b)).1 :=
    fun b j => (low b).artin_galois_eq_lem_36 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.submoduleDef_188.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.matrix_linear_prop_lem_16 b = c⁻¹ • X.submoduleDef_188.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).polynomial_rings_eq_lem_8.pow _).mul ((lw _ j).core_arithmetic_prop_lem_1492 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact ArtinGaloisNs2078.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end CoreArithmeticNs2522

end
