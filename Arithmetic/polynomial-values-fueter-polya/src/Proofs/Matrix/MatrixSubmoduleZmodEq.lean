module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Matrix.MatrixZmodPrimeEqZero
public import Proofs.Matrix.MatrixNeZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_eq_lem_226 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma zmod_eq_lem_211 : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma zmod_eq_lem_26 (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_226, inv_mul_cancel, zmod_eq_lem_211]

private lemma zmod_eq_lem_117 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zmod_eq_lem_226, mul_inv_cancel, zmod_eq_lem_211]

private lemma eq_of_zmod_lem_250 (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zmod_eq_lem_26, one_mulVec] using this

private lemma zmod_ne_zero_lem_26 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => aux_sym_6589 (eq_of_zmod_lem_250 g (h0.trans (mulVec_zero _).symm))

private lemma aux_lem_9374 (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [zmod_eq_lem_226, mulVec_mulVec, Matrix.mul_assoc]

private lemma zmod_ne_lem_12 (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := zmod_ne_zero_lem_26 h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, zmod_eq_lem_117, one_mulVec]
  rw [aux_lem_9374]
  refine ⟨fun h => (hT _ hu).1 (eq_of_zmod_lem_250 h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact eq_of_zmod_lem_250 h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma aux_ne_zero_lem_727 {n : ℕ} (aux_sym_1930 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd aux_sym_1930 h) (by omega)

end Reduction

section Algebra

private lemma eq_zero_of_complex_lem_41 {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma eq_of_complex_lem_176 {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have h1 := eq_zero_of_complex_lem_41 hab hb
  have h2 := eq_zero_of_complex_lem_41 hac hc
  have h3 := eq_zero_of_complex_lem_41 (Ne.symm aux_sym_8036.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm aux_sym_8036.2.1))
  exact aux_sym_8036.2.2 (by linear_combination s2 - s1)

private lemma aux_eq_lem_3949 {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma eq_of_complex_lem_340 {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def aux_sym_7793 : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma complex_eq_lem_692 : (aux_sym_7793 : ℂ) ^ 2 = -1 - aux_sym_7793 := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma complex_ne_lem_2 {z : ℂ} (hz : z.im = 0) : (aux_sym_7793 : ℂ) ≠ z := by
  intro h
  have := aux_sym_7793.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def matrixDef_9 : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma aux_eq_lem_11375 : matrixDef_9 • aux_sym_7793 = aux_sym_7793 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have aux_sym_8036 : (aux_sym_7793 : ℂ) + 1 ≠ 0 := by
    intro h
    exact complex_ne_lem_2 (z := -1) (by simp) (by linear_combination h)
  simp [matrixDef_9]
  field_simp
  linear_combination -complex_eq_lem_692

private lemma mem_of_complex_lem_120 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma eq_zero_of_complex_lem_42 {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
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

private lemma aux_eq_zero_lem_1661 : complexDef_157 aux_sym_7793 = 0 := by
  have m1 : (1 : ℂ) ∈ (aux_sym_2315 aux_sym_7793).lattice := (aux_sym_2315 aux_sym_7793).ω₁_mem_lattice
  have aux_sym_1112 : (aux_sym_7793 : ℂ) ∈ (aux_sym_2315 aux_sym_7793).lattice := (aux_sym_2315 aux_sym_7793).ω₂_mem_lattice
  have h_step_19514 : (aux_sym_7793 : ℂ) ^ 3 = 1 := by linear_combination ((aux_sym_7793 : ℂ) - 1) * complex_eq_lem_692
  have a1 : (aux_sym_7793 : ℂ) * (aux_sym_2315 aux_sym_7793).ω₁ ∈ (aux_sym_2315 aux_sym_7793).lattice := by
    change (aux_sym_7793 : ℂ) * 1 ∈ _; rw [mul_one]; exact aux_sym_1112
  have a2 : (aux_sym_7793 : ℂ) * (aux_sym_2315 aux_sym_7793).ω₂ ∈ (aux_sym_2315 aux_sym_7793).lattice := by
    change (aux_sym_7793 : ℂ) * aux_sym_7793 ∈ _; rw [← sq, complex_eq_lem_692]; exact sub_mem (neg_mem m1) aux_sym_1112
  have aux_sym_8407 : (-1 - aux_sym_7793 : ℂ) * (aux_sym_2315 aux_sym_7793).ω₁ ∈ (aux_sym_2315 aux_sym_7793).lattice := by
    change (-1 - aux_sym_7793 : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) aux_sym_1112
  have aux_sym_6691 : (-1 - aux_sym_7793 : ℂ) * (aux_sym_2315 aux_sym_7793).ω₂ ∈ (aux_sym_2315 aux_sym_7793).lattice := by
    change (-1 - aux_sym_7793 : ℂ) * aux_sym_7793 ∈ _
    rw [show (-1 - aux_sym_7793 : ℂ) * aux_sym_7793 = 1 by linear_combination -complex_eq_lem_692]; exact m1
  have h4 : (aux_sym_7793 : ℂ) ^ 4 ≠ 1 := by
    rw [show (aux_sym_7793 : ℂ) ^ 4 = aux_sym_7793 by linear_combination (aux_sym_7793 : ℂ) * h_step_19514]
    exact complex_ne_lem_2 (by simp)
  have hG := eq_zero_of_complex_lem_42 4 (by linear_combination -complex_eq_lem_692)
    (fun l hl => mem_of_complex_lem_120 a1 a2 hl) (fun l hl => mem_of_complex_lem_120 aux_sym_8407 aux_sym_6691 hl) h4
  simp [complexDef_157, PeriodPair.g₂, hG]

private lemma aux_eq_zero_lem_76 : complexDef_214 I = 0 := by
  have m1 : (1 : ℂ) ∈ (aux_sym_2315 I).lattice := (aux_sym_2315 I).ω₁_mem_lattice
  have aux_sym_1112 : Complex.I ∈ (aux_sym_2315 I).lattice := (aux_sym_2315 I).ω₂_mem_lattice
  have a1 : Complex.I * (aux_sym_2315 I).ω₁ ∈ (aux_sym_2315 I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact aux_sym_1112
  have a2 : Complex.I * (aux_sym_2315 I).ω₂ ∈ (aux_sym_2315 I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have aux_sym_8407 : -Complex.I * (aux_sym_2315 I).ω₁ ∈ (aux_sym_2315 I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem aux_sym_1112
  have aux_sym_6691 : -Complex.I * (aux_sym_2315 I).ω₂ ∈ (aux_sym_2315 I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have aux_sym_10106 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := eq_zero_of_complex_lem_42 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => mem_of_complex_lem_120 a1 a2 hl) (fun l hl => mem_of_complex_lem_120 aux_sym_8407 aux_sym_6691 hl) aux_sym_10106
  simp [complexDef_214, PeriodPair.g₃, hG]

private lemma aux_eq_zero_lem_1441 {τ : ℍ} (h4 : complexDef_157 τ = 0) : aux_sym_4549 τ = 0 := by
  simp [aux_sym_4549, h4]

private lemma aux_eq_lem_12246 {τ : ℍ} (hΔ : complexDef_55 τ ≠ 0) (aux_sym_10106 : complexDef_214 τ = 0) :
    aux_sym_4549 τ = 1728 := by
  have hD : complexDef_55 τ = complexDef_157 τ ^ 3 / 1728 := by simp [complexDef_55, aux_sym_10106]
  have h4 : complexDef_157 τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have h_step_6129 : complexDef_157 τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [aux_sym_4549, hD]
  field_simp

private lemma aux_eq_lem_14364 : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_eq_lem_141 (u : Fin 2 → ZMod p) :
    matrixDef_9.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [matrixDef_9, mulVec, dotProduct, Fin.sum_univ_two]

private lemma zmod_eq_lem_199 (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma eq_zero_of_zmod_lem_10 {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma zmod_ne_lem_7 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    matrixDef_9.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ matrixDef_9.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_727 (n := 3) (by norm_num) (by omega)
  rw [zmod_eq_lem_141]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact eq_zero_of_zmod_lem_10 hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact eq_zero_of_zmod_lem_10 hu0 (by linear_combination -h0 + hu0)

private lemma zmod_ne_lem_9 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (matrixDef_9 * matrixDef_9).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (matrixDef_9 * matrixDef_9).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_727 (n := 3) (by norm_num) (by omega)
  rw [zmod_eq_lem_226, ← mulVec_mulVec, zmod_eq_lem_141, zmod_eq_lem_141]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact eq_zero_of_zmod_lem_10 hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact eq_zero_of_zmod_lem_10 (by linear_combination h1 - hu1) hu1

private lemma zmod_ne_lem (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_727 (n := 2) (by norm_num) (by omega)
  rw [zmod_eq_lem_199]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact eq_zero_of_zmod_lem_10 (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact eq_zero_of_zmod_lem_10 hu0 (by linear_combination h1 - hu0)

private lemma aux_eq_lem_6281 {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma zmod_eq_of_finset_card_lem (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (aux_sym_5292 : Finset SL(2, ℤ)) (hcard : aux_sym_5292.card ≤ 3) (hfix : ∀ R ∈ aux_sym_5292, R • τ = τ)
    (aux_sym_6589 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ aux_sym_5292,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := aux_sym_5292.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, h_step_56129⟩ := eq_of_matrix_zmod_lem_59 _ S _ hc fun v aux_sym_10642 => by
    obtain ⟨R, hR, h⟩ := aux_sym_6589 v (by simpa using aux_sym_10642)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have aux_sym_4595 : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := zmod_eq_lem_26 (p := p) g
  rcases h_step_56129 with hg | hg
  · exact ⟨g⁻¹ * R, by rw [zmod_eq_lem_226, ← hg, hinv], aux_sym_4595⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, aux_sym_4595]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, zmod_eq_lem_226, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma aux_sym_10221 {p : ℕ} [Fact p.Prime] (h_step_7988 : zmodComplexDef_18)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : weierstrassZmodComplexDef p a τ = weierstrassZmodComplexDef p b τ) :
    a = b ∨ a = -b := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  exact (h_step_7988 p a b ha hb aux_sym_8036.1 aux_sym_8036.2).1 τ h

private lemma ne_of_zmod_lem_11 {p : ℕ} [Fact p.Prime] (h_step_7988 : zmodComplexDef_18) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : weierstrassZmodComplexDef p a τ ≠ weierstrassZmodComplexDef p b τ :=
  (h_step_7988 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma zmod_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (h_step_43374 : matrixZmodDef_19) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    zmodComplexDef_17 k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = zmodComplexDef_17 k p v τ := by
  have := h_step_43374 k p R v τ
  rwa [hR] at this

theorem zmod_eq_of_matrix_prime_lem_2 (h_step_43374 : matrixZmodDef_19) (h_step_7988 : zmodComplexDef_18) (aux_sym_5952 : complexDef_569)
    (h_step_3617 : auxDef_3268) (hF : weierstrassComplexDef_18) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = zmodComplexDef_17 k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := aux_ne_zero_lem_40 hF τ
  have aux_sym_8215 : 5 ≤ p := by omega
  by_cases h4 : complexDef_157 τ = 0
  ·
    have aux_sym_10106 : complexDef_214 τ ≠ 0 := fun aux_sym_10106 => hΔ (by simp [complexDef_55, h4, aux_sym_10106])
    obtain ⟨h₀, hh₀⟩ := (aux_sym_5952.2 aux_sym_7793 τ).1 (by
      rw [← h_step_3617, ← h_step_3617, aux_eq_zero_lem_1441 h4, aux_eq_zero_lem_1441 aux_eq_zero_lem_1661])
    obtain ⟨R, h_step_40938⟩ : ∃ R, R = h₀ * matrixDef_9 * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', h_step_37750⟩ : ∃ R', R' = h₀ * (matrixDef_9 * matrixDef_9) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_step_40938 ▸ aux_eq_lem_6281 hh₀ aux_eq_lem_11375
    have hR' : R' • τ = τ :=
      h_step_37750 ▸ aux_eq_lem_6281 hh₀ (by rw [mul_smul, aux_eq_lem_11375, aux_eq_lem_11375])
    have h_step_10213 : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← zmod_eq_lem_226, h_step_40938, h_step_37750]; congr 1; group
    refine zmod_eq_of_finset_card_lem hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v aux_sym_6589
    have hA := zmod_ne_lem_12 h₀ matrixDef_9 (zmod_ne_lem_7 aux_sym_8215) aux_sym_6589
    have hB := zmod_ne_lem_12 h₀ (matrixDef_9 * matrixDef_9) (zmod_ne_lem_9 aux_sym_8215) aux_sym_6589
    rw [← h_step_40938] at hA
    rw [← h_step_37750] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_26 R aux_sym_6589
    have h_step_28211 : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_26 R' aux_sym_6589
    have hAB := zmod_ne_lem_12 h₀ matrixDef_9 (zmod_ne_lem_7 aux_sym_8215) hAv
    rw [← h_step_40938, mulVec_mulVec, ← h_step_10213] at hAB
    have aux_sym_8728 : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        weierstrassZmodComplexDef p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = weierstrassZmodComplexDef p w τ ^ 3 := fun w T hT =>
      eq_of_complex_lem_340 aux_sym_10106 hΔ (zmod_eq_of_prime_lem_2 h_step_43374 2 hT w)
    have hx := eq_of_complex_lem_176 (ne_of_zmod_lem_11 h_step_7988 aux_sym_6589 hAv hA τ) (ne_of_zmod_lem_11 h_step_7988 aux_sym_6589 h_step_28211 hB τ)
      (ne_of_zmod_lem_11 h_step_7988 hAv h_step_28211 hAB τ) (aux_sym_8728 v R hR) (aux_sym_8728 v R' hR')
      (eq_of_complex_lem_340 aux_sym_10106 hΔ (h 2 v aux_sym_6589))
    have h_step_13826 := zmod_ne_zero_lem_26 g aux_sym_6589
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zmod_eq_lem_211, one_mulVec]
      exact aux_sym_10221 h_step_7988 h_step_13826 aux_sym_6589 hx
    · exact ⟨R, by simp, aux_sym_10221 h_step_7988 h_step_13826 hAv hx⟩
    · exact ⟨R', by simp, aux_sym_10221 h_step_7988 h_step_13826 h_step_28211 hx⟩
  by_cases aux_sym_10106 : complexDef_214 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (aux_sym_5952.2 I τ).1 (by
      rw [← h_step_3617, ← h_step_3617, aux_eq_lem_12246 hΔ aux_sym_10106,
        aux_eq_lem_12246 (aux_ne_zero_lem_40 hF I) aux_eq_zero_lem_76])
    obtain ⟨R, h_step_40938⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := h_step_40938 ▸ aux_eq_lem_6281 hh₀ aux_eq_lem_14364
    refine zmod_eq_of_finset_card_lem hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v aux_sym_6589
    have hA := zmod_ne_lem_12 h₀ ModularGroup.S (zmod_ne_lem aux_sym_8215) aux_sym_6589
    rw [← h_step_40938] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zmod_ne_zero_lem_26 R aux_sym_6589
    have h_step_6129 : complexDef_157 τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := aux_eq_lem_3949 (ne_of_zmod_lem_11 h_step_7988 aux_sym_6589 hAv hA τ)
      (eq_of_complex_lem_340 h_step_6129 hΔ (zmod_eq_of_prime_lem_2 h_step_43374 1 hR v)) (eq_of_complex_lem_340 h_step_6129 hΔ (h 1 v aux_sym_6589))
    have h_step_13826 := zmod_ne_zero_lem_26 g aux_sym_6589
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zmod_eq_lem_211, one_mulVec]
      exact aux_sym_10221 h_step_7988 h_step_13826 aux_sym_6589 hx
    · exact ⟨R, by simp, aux_sym_10221 h_step_7988 h_step_13826 hAv hx⟩
  ·
    refine zmod_eq_of_finset_card_lem hp τ g {1} (by simp) (by simp) fun v aux_sym_6589 => ⟨1, by simp, ?_⟩
    rw [zmod_eq_lem_211, one_mulVec]
    exact aux_sym_10221 h_step_7988 (zmod_ne_zero_lem_26 g aux_sym_6589) aux_sym_6589
      (eq_of_complex_lem_340 (mul_ne_zero h4 aux_sym_10106) hΔ (h 0 v aux_sym_6589))

end AuxNs3019
