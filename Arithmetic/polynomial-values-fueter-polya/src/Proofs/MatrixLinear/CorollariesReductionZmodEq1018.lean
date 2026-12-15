module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CombinatoricsGraph.CorollariesCardZmodEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNe

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_eq_lem_1018 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_942 : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma zmod_eq_lem_102 (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_1018, inv_mul_cancel, zmod_eq_lem_942]

private lemma zmod_eq_lem_524 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_1018, mul_inv_cancel, zmod_eq_lem_942]

private lemma matrix_linear_eq_of_zmod_lem_118 (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zmod_eq_lem_102, one_mulVec] using this

private lemma zmod_ne_zero_lem_122 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => core_arithmetic_eq_lem_15176 (matrix_linear_eq_of_zmod_lem_118 g (h0.trans (mulVec_zero _).symm))

private lemma matrix_eq_lem_886 (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [zmod_eq_lem_1018, mulVec_mulVec, Matrix.mul_assoc]

private lemma zmod_ne_lem_72 (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := zmod_ne_zero_lem_122 h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, zmod_eq_lem_524, one_mulVec]
  rw [matrix_eq_lem_886]
  refine ⟨fun h => (hT _ hu).1 (matrix_linear_eq_of_zmod_lem_118 h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact matrix_linear_eq_of_zmod_lem_118 h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma polynomial_rings_ne_zero_lem_274 {n : ℕ} (core_arithmetic_le_lem_1142 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd core_arithmetic_le_lem_1142 h) (by omega)

end Reduction

section Algebra

private lemma matrix_linear_eq_zero_lem_440 {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma matrix_linear_eq_lem_2244 {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have h1 := matrix_linear_eq_zero_lem_440 hab hb
  have h2 := matrix_linear_eq_zero_lem_440 hac hc
  have h3 := matrix_linear_eq_zero_lem_440 (Ne.symm coeff_ne_zero_of_val_lem.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem.2.1))
  exact coeff_ne_zero_of_val_lem.2.2 (by linear_combination s2 - s1)

private lemma abs_lt_lem_138 {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma matrix_linear_eq_lem_4402 {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def rho : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma matrix_linear_eq_lem_12708 : (rho : ℂ) ^ 2 = -1 - rho := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma matrix_linear_ne_lem_24 {z : ℂ} (hz : z.im = 0) : (rho : ℂ) ≠ z := by
  intro h
  have := rho.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def matrixDetDef_2 : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma matrix_linear_ne_zero_lem_590 : matrixDetDef_2 • rho = rho := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have coeff_ne_zero_of_val_lem : (rho : ℂ) + 1 ≠ 0 := by
    intro h
    exact matrix_linear_ne_lem_24 (z := -1) (by simp) (by linear_combination h)
  simp [matrixDetDef_2]
  field_simp
  linear_combination -matrix_linear_eq_lem_12708

private lemma matrix_linear_mem_lem_1768 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma matrix_linear_eq_zero_lem_448 {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma matrix_linear_eq_zero_lem_1296 : abelianHeightsDef_246 rho = 0 := by
  have m1 : (1 : ℂ) ∈ (abelianHeightsDef_192 rho).lattice := (abelianHeightsDef_192 rho).ω₁_mem_lattice
  have log_sum_prod_exists_lem : (rho : ℂ) ∈ (abelianHeightsDef_192 rho).lattice := (abelianHeightsDef_192 rho).ω₂_mem_lattice
  have h_le_hyp_5428 : (rho : ℂ) ^ 3 = 1 := by linear_combination ((rho : ℂ) - 1) * matrix_linear_eq_lem_12708
  have a1 : (rho : ℂ) * (abelianHeightsDef_192 rho).ω₁ ∈ (abelianHeightsDef_192 rho).lattice := by
    change (rho : ℂ) * 1 ∈ _; rw [mul_one]; exact log_sum_prod_exists_lem
  have a2 : (rho : ℂ) * (abelianHeightsDef_192 rho).ω₂ ∈ (abelianHeightsDef_192 rho).lattice := by
    change (rho : ℂ) * rho ∈ _; rw [← sq, matrix_linear_eq_lem_12708]; exact sub_mem (neg_mem m1) log_sum_prod_exists_lem
  have mvpoly_poly_eq_lem_1986 : (-1 - rho : ℂ) * (abelianHeightsDef_192 rho).ω₁ ∈ (abelianHeightsDef_192 rho).lattice := by
    change (-1 - rho : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) log_sum_prod_exists_lem
  have polynomial_rings_eq_lem_4406 : (-1 - rho : ℂ) * (abelianHeightsDef_192 rho).ω₂ ∈ (abelianHeightsDef_192 rho).lattice := by
    change (-1 - rho : ℂ) * rho ∈ _
    rw [show (-1 - rho : ℂ) * rho = 1 by linear_combination -matrix_linear_eq_lem_12708]; exact m1
  have h4 : (rho : ℂ) ^ 4 ≠ 1 := by
    rw [show (rho : ℂ) ^ 4 = rho by linear_combination (rho : ℂ) * h_le_hyp_5428]
    exact matrix_linear_ne_lem_24 (by simp)
  have hG := matrix_linear_eq_zero_lem_448 4 (by linear_combination -matrix_linear_eq_lem_12708)
    (fun l hl => matrix_linear_mem_lem_1768 a1 a2 hl) (fun l hl => matrix_linear_mem_lem_1768 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hl) h4
  simp [abelianHeightsDef_246, PeriodPair.g₂, hG]

private lemma matrix_linear_ne_zero_lem_46 : abelianHeightsDef_328 I = 0 := by
  have m1 : (1 : ℂ) ∈ (abelianHeightsDef_192 I).lattice := (abelianHeightsDef_192 I).ω₁_mem_lattice
  have log_sum_prod_exists_lem : Complex.I ∈ (abelianHeightsDef_192 I).lattice := (abelianHeightsDef_192 I).ω₂_mem_lattice
  have a1 : Complex.I * (abelianHeightsDef_192 I).ω₁ ∈ (abelianHeightsDef_192 I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact log_sum_prod_exists_lem
  have a2 : Complex.I * (abelianHeightsDef_192 I).ω₂ ∈ (abelianHeightsDef_192 I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have mvpoly_poly_eq_lem_1986 : -Complex.I * (abelianHeightsDef_192 I).ω₁ ∈ (abelianHeightsDef_192 I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem log_sum_prod_exists_lem
  have polynomial_rings_eq_lem_4406 : -Complex.I * (abelianHeightsDef_192 I).ω₂ ∈ (abelianHeightsDef_192 I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have core_arithmetic_eq_lem_23628 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := matrix_linear_eq_zero_lem_448 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => matrix_linear_mem_lem_1768 a1 a2 hl) (fun l hl => matrix_linear_mem_lem_1768 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hl) core_arithmetic_eq_lem_23628
  simp [abelianHeightsDef_328, PeriodPair.g₃, hG]

private lemma matrix_linear_ne_zero_lem_564 {τ : ℍ} (h4 : abelianHeightsDef_246 τ = 0) : zmodDef_170 τ = 0 := by
  simp [zmodDef_170, h4]

private lemma matrix_linear_eq_lem_10424 {τ : ℍ} (hΔ : abelianHeightsDef_74 τ ≠ 0) (core_arithmetic_eq_lem_23628 : abelianHeightsDef_328 τ = 0) :
    zmodDef_170 τ = 1728 := by
  have hD : abelianHeightsDef_74 τ = abelianHeightsDef_246 τ ^ 3 / 1728 := by simp [abelianHeightsDef_74, core_arithmetic_eq_lem_23628]
  have h4 : abelianHeightsDef_246 τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have h_eq_hyp_1048 : abelianHeightsDef_246 τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [zmodDef_170, hD]
  field_simp

private lemma prime_zmod_eq_lem_14 : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_eq_lem_620 (u : Fin 2 → ZMod p) :
    matrixDetDef_2.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [matrixDetDef_2, mulVec, dotProduct, Fin.sum_univ_two]

private lemma zmod_eq_lem_892 (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma zmod_ne_zero_lem_38 {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma zmod_ne_lem_38 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    matrixDetDef_2.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ matrixDetDef_2.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast polynomial_rings_ne_zero_lem_274 (n := 3) (by norm_num) (by omega)
  rw [zmod_eq_lem_620]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact zmod_ne_zero_lem_38 hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact zmod_ne_zero_lem_38 hu0 (by linear_combination -h0 + hu0)

private lemma zmod_ne_lem_52 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (matrixDetDef_2 * matrixDetDef_2).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (matrixDetDef_2 * matrixDetDef_2).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast polynomial_rings_ne_zero_lem_274 (n := 3) (by norm_num) (by omega)
  rw [zmod_eq_lem_1018, ← mulVec_mulVec, zmod_eq_lem_620, zmod_eq_lem_620]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact zmod_ne_zero_lem_38 hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact zmod_ne_zero_lem_38 (by linear_combination h1 - hu1) hu1

private lemma zmod_ne_lem_2 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast polynomial_rings_ne_zero_lem_274 (n := 2) (by norm_num) (by omega)
  rw [zmod_eq_lem_892]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact zmod_ne_zero_lem_38 (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact zmod_ne_zero_lem_38 hu0 (by linear_combination h1 - hu0)

private lemma matrix_linear_eq_lem_5288 {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma zmod_eq_of_card_lem (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (PolynomialRingsNs1156 : Finset SL(2, ℤ)) (hcard : PolynomialRingsNs1156.card ≤ 3) (hfix : ∀ R ∈ PolynomialRingsNs1156, R • τ = τ)
    (core_arithmetic_eq_lem_15176 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ PolynomialRingsNs1156,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := PolynomialRingsNs1156.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, h_le_hyp_15442⟩ := combinatorics_graph_exists_of_matrix_prime_lem _ S _ hc fun v abs_sum_le_lem_246 => by
    obtain ⟨R, hR, h⟩ := core_arithmetic_eq_lem_15176 v (by simpa using abs_sum_le_lem_246)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := zmod_eq_lem_102 (p := p) g
  rcases h_le_hyp_15442 with hg | hg
  · exact ⟨g⁻¹ * R, by rw [zmod_eq_lem_1018, ← hg, hinv], polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, polynomial_rings_eq_of_mvpoly_poly_lem_560]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, zmod_eq_lem_1018, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma matrix_linear_eq_of_prime_zmod_lem_10 {p : ℕ} [Fact p.Prime] (h_step_hyp_9082 : IsPrimeZmodExistsPred22)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : zmodZmodDef_50 p a τ = zmodZmodDef_50 p b τ) :
    a = b ∨ a = -b := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  exact (h_step_hyp_9082 p a b ha hb coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2).1 τ h

private lemma matrix_linear_ne_of_prime_zmod_lem_4 {p : ℕ} [Fact p.Prime] (h_step_hyp_9082 : IsPrimeZmodExistsPred22) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : zmodZmodDef_50 p a τ ≠ zmodZmodDef_50 p b τ :=
  (h_step_hyp_9082 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma zmod_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (h_eq_hyp_7568 : IsPrimeZmodEqPred4) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    absZmodDef_24 k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = absZmodDef_24 k p v τ := by
  have := h_eq_hyp_7568 k p R v τ
  rwa [hR] at this

theorem zmod_eq_of_prime_lem_48 (h_eq_hyp_7568 : IsPrimeZmodEqPred4) (h_step_hyp_9082 : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10)
    (h_coeff_eq_hyp_4 : IsAbelianHeightsEqPred250) (hF : IsAbelianHeightsExistsPred152) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = absZmodDef_24 k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := core_arithmetic_ne_zero_lem_26 hF τ
  have prop_fld_1748 : 5 ≤ p := by omega
  by_cases h4 : abelianHeightsDef_246 τ = 0
  ·
    have core_arithmetic_eq_lem_23628 : abelianHeightsDef_328 τ ≠ 0 := fun core_arithmetic_eq_lem_23628 => hΔ (by simp [abelianHeightsDef_74, h4, core_arithmetic_eq_lem_23628])
    obtain ⟨h₀, hh₀⟩ := (matrix_eq_zero_lem_168.2 rho τ).1 (by
      rw [← h_coeff_eq_hyp_4, ← h_coeff_eq_hyp_4, matrix_linear_ne_zero_lem_564 h4, matrix_linear_ne_zero_lem_564 matrix_linear_eq_zero_lem_1296])
    obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R, R = h₀ * matrixDetDef_2 * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', h_step_hyp_42748⟩ : ∃ R', R' = h₀ * (matrixDetDef_2 * matrixDetDef_2) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_eq_hyp_7114 ▸ matrix_linear_eq_lem_5288 hh₀ matrix_linear_ne_zero_lem_590
    have hR' : R' • τ = τ :=
      h_step_hyp_42748 ▸ matrix_linear_eq_lem_5288 hh₀ (by rw [mul_smul, matrix_linear_ne_zero_lem_590, matrix_linear_ne_zero_lem_590])
    have h_eq_hyp_1778 : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← zmod_eq_lem_1018, h_eq_hyp_7114, h_step_hyp_42748]; congr 1; group
    refine zmod_eq_of_card_lem hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v core_arithmetic_eq_lem_15176
    have hA := zmod_ne_lem_72 h₀ matrixDetDef_2 (zmod_ne_lem_38 prop_fld_1748) core_arithmetic_eq_lem_15176
    have hB := zmod_ne_lem_72 h₀ (matrixDetDef_2 * matrixDetDef_2) (zmod_ne_lem_52 prop_fld_1748) core_arithmetic_eq_lem_15176
    rw [← h_eq_hyp_7114] at hA
    rw [← h_step_hyp_42748] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_122 R core_arithmetic_eq_lem_15176
    have h_step_hyp_31994 : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_122 R' core_arithmetic_eq_lem_15176
    have hAB := zmod_ne_lem_72 h₀ matrixDetDef_2 (zmod_ne_lem_38 prop_fld_1748) hAv
    rw [← h_eq_hyp_7114, mulVec_mulVec, ← h_eq_hyp_1778] at hAB
    have convexMeasureDef_696 : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        zmodZmodDef_50 p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = zmodZmodDef_50 p w τ ^ 3 := fun w T hT =>
      matrix_linear_eq_lem_4402 core_arithmetic_eq_lem_23628 hΔ (zmod_eq_of_prime_lem_2 h_eq_hyp_7568 2 hT w)
    have hx := matrix_linear_eq_lem_2244 (matrix_linear_ne_of_prime_zmod_lem_4 h_step_hyp_9082 core_arithmetic_eq_lem_15176 hAv hA τ) (matrix_linear_ne_of_prime_zmod_lem_4 h_step_hyp_9082 core_arithmetic_eq_lem_15176 h_step_hyp_31994 hB τ)
      (matrix_linear_ne_of_prime_zmod_lem_4 h_step_hyp_9082 hAv h_step_hyp_31994 hAB τ) (convexMeasureDef_696 v R hR) (convexMeasureDef_696 v R' hR')
      (matrix_linear_eq_lem_4402 core_arithmetic_eq_lem_23628 hΔ (h 2 v core_arithmetic_eq_lem_15176))
    have h_step_hyp_15664 := zmod_ne_zero_lem_122 g core_arithmetic_eq_lem_15176
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zmod_eq_lem_942, one_mulVec]
      exact matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 h_step_hyp_15664 core_arithmetic_eq_lem_15176 hx
    · exact ⟨R, by simp, matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 h_step_hyp_15664 hAv hx⟩
    · exact ⟨R', by simp, matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 h_step_hyp_15664 h_step_hyp_31994 hx⟩
  by_cases core_arithmetic_eq_lem_23628 : abelianHeightsDef_328 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (matrix_eq_zero_lem_168.2 I τ).1 (by
      rw [← h_coeff_eq_hyp_4, ← h_coeff_eq_hyp_4, matrix_linear_eq_lem_10424 hΔ core_arithmetic_eq_lem_23628,
        matrix_linear_eq_lem_10424 (core_arithmetic_ne_zero_lem_26 hF I) matrix_linear_ne_zero_lem_46])
    obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_eq_hyp_7114 ▸ matrix_linear_eq_lem_5288 hh₀ prime_zmod_eq_lem_14
    refine zmod_eq_of_card_lem hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v core_arithmetic_eq_lem_15176
    have hA := zmod_ne_lem_72 h₀ ModularGroup.S (zmod_ne_lem_2 prop_fld_1748) core_arithmetic_eq_lem_15176
    rw [← h_eq_hyp_7114] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_122 R core_arithmetic_eq_lem_15176
    have h_eq_hyp_1048 : abelianHeightsDef_246 τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := abs_lt_lem_138 (matrix_linear_ne_of_prime_zmod_lem_4 h_step_hyp_9082 core_arithmetic_eq_lem_15176 hAv hA τ)
      (matrix_linear_eq_lem_4402 h_eq_hyp_1048 hΔ (zmod_eq_of_prime_lem_2 h_eq_hyp_7568 1 hR v)) (matrix_linear_eq_lem_4402 h_eq_hyp_1048 hΔ (h 1 v core_arithmetic_eq_lem_15176))
    have h_step_hyp_15664 := zmod_ne_zero_lem_122 g core_arithmetic_eq_lem_15176
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zmod_eq_lem_942, one_mulVec]
      exact matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 h_step_hyp_15664 core_arithmetic_eq_lem_15176 hx
    · exact ⟨R, by simp, matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 h_step_hyp_15664 hAv hx⟩
  ·
    refine zmod_eq_of_card_lem hp τ g {1} (by simp) (by simp) fun v core_arithmetic_eq_lem_15176 => ⟨1, by simp, ?_⟩
    rw [zmod_eq_lem_942, one_mulVec]
    exact matrix_linear_eq_of_prime_zmod_lem_10 h_step_hyp_9082 (zmod_ne_zero_lem_122 g core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176
      (matrix_linear_eq_lem_4402 (mul_ne_zero h4 core_arithmetic_eq_lem_23628) hΔ (h 0 v core_arithmetic_eq_lem_15176))

end Corollaries
