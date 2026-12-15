import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs242

theorem val_iff_lem {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D)

theorem combinatorics_graph_lt_lem_30 (g : F) (h : ∀ d, MatrixLinearNs108 u S d ≤ IsPolynomialRingsIffPred48 (S.w d g)) : Sub u S :=
  ⟨fun d => IsPolynomialRingsIffPred48 (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem norm_iff_lem_90 (d : S.Dir) {a b : F} (h : S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.polynomial_rings_lt_lem_158 a ≠ 0 := by simpa using ha
  have polynomial_rings_eq_lem_496 : S.polynomial_rings_lt_lem_158 b ≠ 0 := by simpa using hb
  have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 a) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 b) := by
    have := (val_iff_lem polynomial_rings_eq_lem_496 ha0).not.mp (not_le.mpr h)
    rw [S.prop_fld_810, S.prop_fld_810] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (val_iff_lem (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem artin_galois_le_lem_590 (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0) (hlg : matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u) : MatrixLinearNs108 u S d ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
  rcases (val_iff_lem (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem core_arithmetic_lt_lem_238 (d : S.Dir) : S.w d 2 < 1 := by
  have := norm_iff_lem_90 S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem combinatorics_graph_prop_lem_200 (hR : ∀ d, PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u))
    (hle : ∀ d, S.w d g ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u) : Sub u S :=
  combinatorics_graph_lt_lem_30 u S g fun d => artin_galois_le_lem_590 u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem combinatorics_graph_eq_zero_lem_506 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) (d : S.Dir) : IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => IsPolynomialRingsIffPred48 (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra coeff_ne_zero_of_val_lem
  have hd : d ∈ hf.toFinset := by simpa using coeff_ne_zero_of_val_lem
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < IsPolynomialRingsIffPred48 (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm coeff_ne_zero_of_val_lem)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def combinatoricsGraphDef_260 {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def WittSubspaceNs8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = norm_le_lem w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = norm_le_lem w u → w (u l) = norm_le_lem w u →
    w (artinGaloisDef_26 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < norm_le_lem w u ∨ w (u l) < norm_le_lem w u) → pp D w u k l < tensor_liouville_eq_lem D w u)

def ConvexMeasurePermNs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ)) < S.polynomial_rings_lt_lem_158 (η * u 0) ^ 2

theorem combinatorics_graph_le_lem_66 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem combinatorics_graph_eq_zero_lem_144 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem combinatorics_graph_le_lem_178 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, combinatorics_graph_eq_zero_lem_144 hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (combinatorics_graph_le_lem_66 hA))

theorem combinatorics_graph_eq_lem_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    combinatoricsGraphDef_306 D δ g h = (δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g) / 2 := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_lem_508 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_4780 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_2184 {F : Type} [Field F] {w : Valuation F Γ} (h_le_hyp_11598 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr h_le_hyp_11598)).mpr he)

theorem combinatorics_graph_le_lem_2182 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {A : F} (h_ne_zero_hyp_1368 : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_1368
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_178 hA) zero_le

theorem combinatorics_graph_le_lem_2450 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {A B : F} (h_ne_zero_hyp_1368 : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B h_ne_zero_hyp_1368, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_1368)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem combinatorics_graph_le_lem_2140 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {A : F} (h_ne_zero_hyp_1368 : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 h_ne_zero_hyp_1368, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_1368), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (combinatorics_graph_le_lem_66 hA) h)


theorem combinatorics_graph_le_lem_2368 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : w 2 ≠ 0)
    {A B : F} (h_ne_zero_hyp_1368 : A ≠ 0) (hB0 : B ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-A) (-B) - combinatoricsGraphDef_306 D δ A B) ≤ max (w (artinGaloisDef_26 D A)) (w (artinGaloisDef_26 D B)) := by
  have e : combinatoricsGraphDef_306 D δ (-A) (-B) - combinatoricsGraphDef_306 D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * artinGaloisDef_26 D B - (δ (-B) / (-B) - δ B / B) / 2 * artinGaloisDef_26 D A := by
    rw [combinatorics_graph_eq_lem_104 D δ (neg_ne_zero.mpr h_ne_zero_hyp_1368) (neg_ne_zero.mpr hB0),
      combinatorics_graph_eq_lem_104 D δ h_ne_zero_hyp_1368 hB0,
      combinatorics_graph_eq_lem_508, combinatorics_graph_eq_lem_508]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (combinatorics_graph_le_lem_2184 h_le_hyp_11598 (combinatorics_graph_le_lem_2182 hA h_ne_zero_hyp_1368)).trans (le_max_right _ _)
  · exact (combinatorics_graph_le_lem_2184 h_le_hyp_11598 (combinatorics_graph_le_lem_2182 hA hB0)).trans (le_max_left _ _)

theorem combinatorics_graph_eq_lem_4340 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ h g = -combinatoricsGraphDef_306 D δ g h := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_le_lem_2990 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : w 2 ≠ 0)
    {A B : F} (h_ne_zero_hyp_1368 : A ≠ 0) (hB0 : B ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (B / A) (1 / A) - combinatoricsGraphDef_306 D δ A B) ≤ max (w (artinGaloisDef_26 D A)) (w (artinGaloisDef_26 D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 h_ne_zero_hyp_1368
  have h_le_hyp_9114 : 1 / A ≠ 0 := one_div_ne_zero h_ne_zero_hyp_1368
  have e : combinatoricsGraphDef_306 D δ (B / A) (1 / A) - combinatoricsGraphDef_306 D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * artinGaloisDef_26 D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * artinGaloisDef_26 D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * artinGaloisDef_26 D A := by
    rw [combinatorics_graph_eq_lem_104 D δ hBA h_le_hyp_9114, combinatorics_graph_eq_lem_104 D δ h_ne_zero_hyp_1368 hB0,
      combinatorics_graph_eq_lem_4780 D hB0 h_ne_zero_hyp_1368, combinatorics_graph_eq_lem_4780 D one_ne_zero h_ne_zero_hyp_1368]
    have : artinGaloisDef_26 D 1 = 0 := by simp [artinGaloisDef_26]
    rw [this]
    ring
  rw [e]
  have t1 := combinatorics_graph_le_lem_2184 (x := artinGaloisDef_26 D A) h_le_hyp_11598 (combinatorics_graph_le_lem_2450 hA h_ne_zero_hyp_1368 hB0)
  have t2 := combinatorics_graph_le_lem_2184 (x := artinGaloisDef_26 D B) h_le_hyp_11598 (combinatorics_graph_le_lem_2140 hA h_ne_zero_hyp_1368)
  have matrix_linear_le_lem_2088 := combinatorics_graph_le_lem_2184 (x := artinGaloisDef_26 D A) h_le_hyp_11598 (combinatorics_graph_le_lem_2140 hA h_ne_zero_hyp_1368)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact matrix_linear_le_lem_2088.trans (le_max_left _ _)

theorem combinatorics_graph_le_lem_1318 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (b / a) (c / a) - combinatoricsGraphDef_306 D δ (a / c) (b / c)) ≤
      max (w (artinGaloisDef_26 D (a / c))) (w (artinGaloisDef_26 D (b / c))) := by
  have h := combinatorics_graph_le_lem_2990 D hA h_le_hyp_11598 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem combinatorics_graph_eq_lem_2920 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : ConvexMeasureNs14 2 w δ)
    (hF : CombinatoricsGraphStruct30 w δ q) (h_le_hyp_11598 : w 2 ≠ 0) {A B : F} (h_ne_zero_hyp_1368 : A ≠ 0) (hB0 : B ≠ 0)
    (h_step_hyp_7762 : w (artinGaloisDef_26 D A) < w (combinatoricsGraphDef_306 D δ A B)) (h_step_hyp_51370 : w (artinGaloisDef_26 D B) < w (combinatoricsGraphDef_306 D δ A B)) :
    w (sum_eq_lem_32 D δ q (-A) (-B)) = w (combinatoricsGraphDef_306 D δ A B) ^ 2 := by
  have hj : w (combinatoricsGraphDef_306 D δ (-A) (-B)) = w (combinatoricsGraphDef_306 D δ A B) := by
    have h := combinatorics_graph_le_lem_2368 D hA h_le_hyp_11598 h_ne_zero_hyp_1368 hB0
    have hlt : w (combinatoricsGraphDef_306 D δ (-A) (-B) - combinatoricsGraphDef_306 D δ A B) < w (combinatoricsGraphDef_306 D δ A B) := h.trans_lt (max_lt h_step_hyp_7762 h_step_hyp_51370)
    have : combinatoricsGraphDef_306 D δ (-A) (-B) = combinatoricsGraphDef_306 D δ A B + (combinatoricsGraphDef_306 D δ (-A) (-B) - combinatoricsGraphDef_306 D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have core_arithmetic_eq_lem_9840 : ∀ x : F, w x < w (combinatoricsGraphDef_306 D δ A B) → w x ^ 2 < w (combinatoricsGraphDef_306 D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold sum_eq_lem_32
  rw [combinatorics_graph_eq_lem_508, combinatorics_graph_eq_lem_508, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr h_ne_zero_hyp_1368))).trans_lt (core_arithmetic_eq_lem_9840 _ h_step_hyp_51370)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (core_arithmetic_eq_lem_9840 _ h_step_hyp_7762)
  · rw [map_mul, sq]
    exact mul_lt_mul'' h_step_hyp_7762 h_step_hyp_51370 zero_le zero_le

theorem combinatorics_graph_eq_lem_856 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (combinatoricsGraphDef_306 D δ h g) = w (combinatoricsGraphDef_306 D δ g h) := by
  rw [combinatorics_graph_eq_lem_4340, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_950 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h_abs_le_hyp_136 : w (artinGaloisDef_26 D (a / c)) < w (combinatoricsGraphDef_306 D δ (a / c) (b / c)))
    (h_eq_hyp_9796 : w (artinGaloisDef_26 D (b / c)) < w (combinatoricsGraphDef_306 D δ (a / c) (b / c))) :
    w (combinatoricsGraphDef_306 D δ (b / a) (c / a)) = w (combinatoricsGraphDef_306 D δ (a / c) (b / c)) := by
  have hlt := (combinatorics_graph_le_lem_1318 D hA h_le_hyp_11598 ha hb hc).trans_lt (max_lt h_abs_le_hyp_136 h_eq_hyp_9796)
  have : combinatoricsGraphDef_306 D δ (b / a) (c / a) =
      combinatoricsGraphDef_306 D δ (a / c) (b / c) + (combinatoricsGraphDef_306 D δ (b / a) (c / a) - combinatoricsGraphDef_306 D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem combinatorics_graph_prop_lem_728 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : w 2 ≠ 0)
    {u : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (artinGaloisDef_26 D (u i / u j)) < w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (combinatoricsGraphDef_306 D δ (u x' / u z') (u y' / u z')) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) := by
  have c1 : w (combinatoricsGraphDef_306 D δ (u y / u x) (u z / u x)) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) :=
    combinatorics_graph_eq_lem_950 D hA h_le_hyp_11598 (coeff_ne_zero_of_val_lem x) (coeff_ne_zero_of_val_lem y) (coeff_ne_zero_of_val_lem z) (hom x z hxz) (hom y z hyz)
  have c2 : w (combinatoricsGraphDef_306 D δ (u z / u y) (u x / u y)) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) :=
    (combinatorics_graph_eq_lem_950 D hA h_le_hyp_11598 (coeff_ne_zero_of_val_lem y) (coeff_ne_zero_of_val_lem z) (coeff_ne_zero_of_val_lem x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (combinatoricsGraphDef_306 D δ (u y / u z) (u x / u z)) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) :=
    combinatorics_graph_eq_lem_856 D w δ _ _
  have s1 : w (combinatoricsGraphDef_306 D δ (u x / u y) (u z / u y)) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) :=
    (combinatorics_graph_eq_lem_856 D w δ _ _).trans c2
  have s2 : w (combinatoricsGraphDef_306 D δ (u z / u x) (u y / u x)) = w (combinatoricsGraphDef_306 D δ (u x / u z) (u y / u z)) :=
    (combinatorics_graph_eq_lem_856 D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem combinatorics_graph_ne_of_prod_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (G : F)
    (h : tensor_liouville_eq_lem D w u < w ((∏ i, u i) * G ^ 7) / norm_le_lem w u ^ 4) :
    ∀ i j, i ≠ j → w (artinGaloisDef_26 D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < norm_le_lem w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * norm_le_lem w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (norm_le_lem w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / norm_le_lem w u ^ 4 ≤
      w (u i) * w (u j) * norm_le_lem w u ^ 2 * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / norm_le_lem w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * norm_le_lem w u ^ 2 * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / norm_le_lem w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem combinatorics_graph_eq_of_bij_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : norm_le_lem w (u ∘ f) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem combinatorics_graph_prop_of_bij_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : CoreArithmeticOneNs D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem combinatorics_graph_eq_of_bij_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [combinatorics_graph_eq_of_bij_lem_4 w u hf]
  rfl

theorem combinatorics_graph_eq_lem_1252 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : artinGaloisDef_26 D (u b / u a) = -artinGaloisDef_26 D (u a / u b) := by
    rw [combinatorics_graph_eq_lem_4780 D (coeff_ne_zero_of_val_lem b) (coeff_ne_zero_of_val_lem a), combinatorics_graph_eq_lem_4780 D (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem combinatorics_graph_eq_of_bij_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : tensor_liouville_eq_lem D w (u ∘ f) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_of_bij_lem_6 D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [combinatorics_graph_eq_of_bij_lem_6 D w u hf, ha, hb]

theorem combinatorics_graph_eq_of_bij_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    polynomial_rings_eq_lem_2 D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold polynomial_rings_eq_lem_2
  rw [combinatorics_graph_eq_of_bij_lem_6 D w u hf, combinatorics_graph_eq_of_bij_lem_6 D w u hf]

theorem combinatorics_graph_eq_zero_lem_38 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem combinatorics_graph_lt_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (π : Perm (Fin 4)) : ¬ polynomial_rings_eq_lem_2 D w (u ∘ π) < tensor_liouville_eq_lem D w u := by
  intro hlt
  have inj := π.injective
  have hj := combinatorics_graph_eq_zero_lem_38 (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [combinatorics_graph_eq_of_bij_lem_8 D w u π.bijective] at hlt
  have combinatorics_graph_eq_lem_5482 : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact combinatorics_graph_eq_lem_1252 D w coeff_ne_zero_of_val_lem _ _
  have t0 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show coreArithmeticDef_2112 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      combinatorics_graph_eq_of_bij_lem_8 D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show coreArithmeticDef_2112 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      combinatorics_graph_eq_of_bij_lem_8 D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : polynomial_rings_eq_lem_2 D w (coreArithmeticDef_2112 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show coreArithmeticDef_2112 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      combinatorics_graph_eq_of_bij_lem_8 D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, combinatorics_graph_eq_lem_1252 D w coeff_ne_zero_of_val_lem 2 1]
  apply IsConvexMeasureExistsPred82
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [combinatorics_graph_eq_lem_5482 _ _ _ _ hab, combinatorics_graph_eq_lem_5482 _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem combinatorics_graph_exists_lem_258 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = norm_le_lem w u) : ∃ m, m ≠ l ∧ w (u m) = norm_le_lem w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < norm_le_lem w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : norm_le_lem w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem combinatorics_graph_exists_lem_324 : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem combinatorics_graph_eq_lem_2274 (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem inj_prop_lem_166 {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (core_arithmetic_eq_lem_23628 : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem combinatorics_graph_le_lem_3056 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (hO : ¬ IsCombinatoricsGraphLtPred26 w u) :
    ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u := by
  obtain ⟨⟨-, -, h_step_hyp_25218, -⟩, -⟩ := hL
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_le_hyp_11598 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => combinatoricsGraphDef_306 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / norm_le_lem w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold det_deriv_eq_lem_6
    rw [combinatorics_graph_eq_of_bij_lem_4 w u (swap 0 k).bijective, hp]
  have core_arithmetic_le_lem_1142 : norm_le_lem w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have h_eq_hyp_6070 : tensor_liouville_eq_lem D w u < det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) := core_arithmetic_exists_lem_758.trans_le (hk linear_recurrence_eq_lem_476 (Finset.mem_univ _))
  have hom := combinatorics_graph_ne_of_prod_lem D w u coeff_ne_zero_of_val_lem (J k) (by rw [← hjk]; exact h_eq_hyp_6070)
  by_cases h_step_hyp_31388 : w (u k) = norm_le_lem w u
  · have h_le_hyp_11494 : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = norm_le_lem w u := by simpa [h_le_hyp_11494] using h_step_hyp_31388
    have hIs : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ swap 0 k) (complexAnalyticDef_2 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show coreArithmeticDef_2112 i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          combinatorics_graph_eq_of_bij_lem_10 D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact combinatorics_graph_lt_lem_22 D w coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 _ this
      · rw [combinatorics_graph_eq_of_bij_lem_4 w u (swap 0 k).bijective]
        exact h0
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_le_hyp_4390 (swap 0 k) _ hIs
    have h_eq_hyp_1778 : PolynomialRingsNs1248 D w δ u = det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [PolynomialRingsNs1248, dif_neg IsConvexMeasureExistsPred82]
      congr 1
      apply le_antisymm
      · exact max_le h_eq_hyp_6070.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => det_deriv_eq_lem_6 D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have sumDef_264 : w (complexAnalyticDef_2 D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold complexAnalyticDef_2
      rw [neg_div, neg_div]
      exact combinatorics_graph_eq_lem_2920 D hA hF h_le_hyp_11598 (div_ne_zero (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _))
        (div_ne_zero (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have h_eq_hyp_2426 : nu_2 w (u ∘ swap 0 k) (complexAnalyticDef_2 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold nu_2
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [sumDef_264, h0]
      field_simp
    rw [h_eq_hyp_1778, h_eq_hyp_2426] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact lt_irrefl _ polynomial_rings_le_of_mvpoly_poly_lem_152
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = norm_le_lem w u := hl.symm
    obtain ⟨m, hml, hm⟩ := combinatorics_graph_exists_lem_258 hu w l hl'
    have hlk : l ≠ k := fun h => h_step_hyp_31388 (h ▸ hl')
    have artin_galois_eq_lem_782 : m ≠ k := fun h => h_step_hyp_31388 (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := combinatorics_graph_exists_lem_324 k l m
    have hfi := inj_prop_lem_166 hlk hxl.symm hml.symm hxk.symm artin_galois_eq_lem_782.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m) + u l * combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) ≤
        w (u m * artinGaloisDef_26 D (u x / u m)) :=
      (h_step_hyp_25218 K F D (u ∘ ![l, k, x, m]) (combinatorics_graph_prop_of_bij_lem hu hf) w δ q h2 hA hF
        (by rw [combinatorics_graph_eq_of_bij_lem_4 w u hf]; exact hm)).1
    have hV : w (combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) = w (J k) :=
      combinatorics_graph_prop_lem_728 D hA h_le_hyp_11598 coeff_ne_zero_of_val_lem (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (combinatorics_graph_eq_lem_2274 (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (combinatorics_graph_eq_lem_2274 (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (combinatorics_graph_eq_lem_2274 (swap 0 k) m (by rw [swap_apply_left]; exact artin_galois_eq_lem_782))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * artinGaloisDef_26 D (u x / u m)) < w (u l * combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr core_arithmetic_le_lem_1142)
    have heq : w (u k * combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m)) =
        w (u l * combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m) = -(u l * combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) +
          (u k * combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m) + u l * combinatoricsGraphDef_306 D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < norm_le_lem w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) h_step_hyp_31388
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (artinGaloisDef_26 D (u i / u j)) <
        w (combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have h_ne_zero_hyp_608 : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have h_eq_hyp_502 : w (J l) = w (combinatoricsGraphDef_306 D δ (u k / u m) (u x / u m)) :=
      combinatorics_graph_prop_lem_728 D hA h_le_hyp_11598 coeff_ne_zero_of_val_lem hxk.symm artin_galois_eq_lem_782.symm hxm hom'
        (cover _ (h_ne_zero_hyp_608 _ (by decide)))
        (cover _ (h_ne_zero_hyp_608 _ (by decide)))
        (cover _ (h_ne_zero_hyp_608 _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => coeff_ne_zero_of_val_lem i))
    have h_eq_hyp_4868 : det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) < det_deriv_eq_lem_6 D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, h_eq_hyp_502, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 core_arithmetic_le_lem_1142)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr h_eq_hyp_4868)

theorem combinatorics_graph_lt_lem_486 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem combinatorics_graph_ne_zero_lem_264 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem combinatorics_graph_lt_lem_164 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (matrix_linear_le_lem_662 : w (V 0 + V 1) < N) (h_ne_hyp_266 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact combinatorics_graph_lt_lem_486 w h2 (hV i).le hN
  have h_ne_zero_hyp_410 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact h_ne_hyp_266
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact matrix_linear_le_lem_662
  have h_step_hyp_48100 : w (V 1 + V 0) < N := by rw [add_comm]; exact matrix_linear_le_lem_662
  have h_le_hyp_11598 : w (V 2 + V 0) < N := by rw [add_comm]; exact h_ne_hyp_266
  have h_le_hyp_10858 : w (V 3 + V 0) < N := by rw [add_comm]; exact h_ne_zero_hyp_410
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem combinatorics_graph_prop_lem_944 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (h_eq_hyp_1636 : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (h_le_hyp_668 : w (P 1 - P 2 + P 0) < ε)
    (val_fld_588 : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have h_step_hyp_20612 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have val_fld_4070 : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (combinatorics_graph_lt_lem_486 w h2 ?_ h_step_hyp_20612) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_le_hyp_668 val_fld_4070
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have h_step_hyp_31388 : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact combinatorics_graph_ne_zero_lem_264 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have matrix_linear_le_lem_662 : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (mvpoly_poly_tot_deg_le_lem_206 _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have h_ne_hyp_266 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w matrix_linear_le_lem_662 h12)
        (combinatorics_graph_lt_lem_486 w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (combinatorics_graph_lt_lem_164 w h2 V N hN hV hs matrix_linear_le_lem_662 h_ne_hyp_266 h12 i j)
  have h_ne_hyp_266 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun h_ne_hyp_266 => ?_)
    have det_eq_lem_132 : w (P 2 + P 0) < ε := by
      refine h_step_hyp_31388 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (mvpoly_poly_tot_deg_le_lem_206 _ _ h_ne_hyp_266 (hp 0))) ?_
      exact combinatorics_graph_lt_lem_486 w h2 (by rw [map_mul, hV, hp0]) h_step_hyp_20612
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w det_eq_lem_132 (combinatorics_graph_lt_lem_486 w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [h_eq_hyp_1636, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w h_le_hyp_668 det_eq_lem_132)
        (combinatorics_graph_lt_lem_486 w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have matrix_linear_le_lem_662 : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun matrix_linear_le_lem_662 => ?_)
    have hb : w (P 2) < ε := by
      refine h_step_hyp_31388 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (mvpoly_poly_tot_deg_le_lem_206 _ _ matrix_linear_le_lem_662 (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (combinatorics_graph_lt_lem_486 w h2 (hp 0) hε) h_le_hyp_668) hb
    exact absurd val_fld_588 (not_le.mpr (max_lt ha (by rw [h_eq_hyp_1636, sub_zero]; exact hb)))
  have h_ne_zero_hyp_410 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, h_ne_hyp_266]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, matrix_linear_le_lem_662]
  have h_ne_zero_hyp_1502 : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at h_ne_zero_hyp_410; exact hN h_ne_zero_hyp_410.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with h_step_hyp_62146
  have h_lt_hyp_1032 : P 0 = η * (V 0 + V 3) := by rw [h_step_hyp_62146, div_mul_cancel₀ _ h_ne_zero_hyp_1502]
  have h_eq_hyp_6672 : w η * N = ε := by rw [h_step_hyp_62146, map_div₀, h_ne_zero_hyp_410, hp0, div_mul_cancel₀ _ hN]
  have h_step_hyp_45354 : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    combinatorics_graph_lt_lem_486 w h2 (by rw [map_mul, hx, h_eq_hyp_6672]) hε
  have h_step_hyp_1678 : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination h_lt_hyp_1032 + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact h_step_hyp_45354 _ (hV 2)) h_le_hyp_668
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have core_arithmetic_eq_lem_3242 : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine h_step_hyp_31388 (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * h_lt_hyp_1032 - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (combinatorics_graph_lt_lem_486 w h2 ?_ h_step_hyp_20612) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, h_eq_hyp_6672, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left h_step_hyp_1678 val_fld_4070
  have has_deriv_eq_lem_62 : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w core_arithmetic_eq_lem_3242 h_step_hyp_1678
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← h_lt_hyp_1032, sub_self, map_zero]; exact hε0
    · exact core_arithmetic_eq_lem_3242
    · exact has_deriv_eq_lem_62
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [h_eq_hyp_1636, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact h_step_hyp_45354 _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have h_step_hyp_48100 : w (V 1 + V 0) = N := by rw [add_comm]; exact matrix_linear_le_lem_662
    have h_le_hyp_11598 : w (V 2 + V 0) = N := by rw [add_comm]; exact h_ne_hyp_266
    have h_le_hyp_10858 : w (V 3 + V 0) = N := by rw [add_comm]; exact h_ne_zero_hyp_410
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l artin_galois_exists_lem_838
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl artin_galois_exists_lem_838 | assumption
  intro k l artin_galois_exists_lem_838
  refine ⟨hsum k l artin_galois_exists_lem_838, ?_⟩
  rw [map_mul, hsum k l artin_galois_exists_lem_838, h_eq_hyp_6672]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (h_step_hyp_45354 _ (hV l))

theorem combinatorics_graph_eq_lem_1604 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (g / h) = artinGaloisDef_26 D g - artinGaloisDef_26 D h := by
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_2812 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (core_arithmetic_eq_lem_15176 : ∀ i, w (v i) = N) : norm_le_lem w v = N := by
  simp only [norm_le_lem, core_arithmetic_eq_lem_15176]; exact Finset.sup_const Finset.univ_nonempty N

theorem combinatorics_graph_eq_lem_6024 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (core_arithmetic_eq_lem_15176 : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (artinGaloisDef_26 D (v i / v j)) ^ 7 := by
  rw [pp, combinatorics_graph_eq_lem_2812 w v N core_arithmetic_eq_lem_15176, map_mul, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem combinatorics_graph_eq_lem_4556 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (core_arithmetic_eq_lem_15176 : ∀ i, w (v i) = N) : det_deriv_eq_lem_6 D w δ v = w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [det_deriv_eq_lem_6, combinatorics_graph_eq_lem_2812 w v N core_arithmetic_eq_lem_15176, map_mul, map_prod, Valuation.map_pow]
  simp only [core_arithmetic_eq_lem_15176, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem abs_ne_zero_lem_194 {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem combinatorics_graph_lt_lem_826 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem combinatorics_graph_le_lem_3144 {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (h_step_hyp_48100 : W 1 0 = W 0 1)
    (h_le_hyp_11598 : W 2 0 = W 0 2) (h_le_hyp_10858 : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (matrix_det_le_of_cont_lem : a ≠ d)
    (hbc : b ≠ c) (supp_coeff_le_of_mvpoly_poly_lem_80 : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, h_step_hyp_48100, h_le_hyp_11598, h_le_hyp_10858, h21, h31, h32] at *) <;> tauto

theorem combinatorics_graph_prop_lem_274 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (h_step_hyp_31388 : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ ε)
    (h_step_hyp_38906 : ∀ i j, i ≠ 3 → j ≠ 3 → w (combinatoricsGraphDef_306 D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (h_step_hyp_32114 : ∀ σ : Perm (Fin 4), w (complexAnalyticDef_2 D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (h_mem_hyp_2798 : σ 3 = 3) (hσ2 : w (artinGaloisDef_26 D (u (σ 2) / u 3)) = ε) :
    w (artinGaloisDef_26 D (u (σ 0) / u (σ 1)) + artinGaloisDef_26 D (u (σ 2) / u 3)) < ε := by
  have core_arithmetic_eq_lem_15176 : ∀ i, w ((u ∘ σ) i) = N := fun i => h_step_hyp_31388 _
  have h_exists_hyp_20 : CoreArithmeticOneNs D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) h_exists_hyp_20 w δ q h2 hA hF
    (by rw [combinatorics_graph_eq_lem_2812 w _ N core_arithmetic_eq_lem_15176]; exact core_arithmetic_eq_lem_15176 3)).2
  have coeff_ne_zero_of_val_lem : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans h_mem_hyp_2798.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_mem_hyp_2798]
    exact max_le (h_step_hyp_38906 _ _ (coeff_ne_zero_of_val_lem 1 (by decide)) (coeff_ne_zero_of_val_lem 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, h_mem_hyp_2798]
    exact max_le (h_step_hyp_38906 _ _ (coeff_ne_zero_of_val_lem 0 (by decide)) (coeff_ne_zero_of_val_lem 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (combinatorics_graph_lt_lem_826 w h2 (max_le (max_le
    (by rw [core_arithmetic_eq_lem_15176]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [core_arithmetic_eq_lem_15176]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, core_arithmetic_eq_lem_15176]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (complexAnalyticDef_2 D δ q (u ∘ σ)) < ε ^ 2 := h_step_hyp_32114 σ
  have hB' : w (complexAnalyticDef_2 D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact h_step_hyp_32114 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (core_arithmetic_eq_lem_15176 1) hA')
    (hsq _ _ (core_arithmetic_eq_lem_15176 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (artinGaloisDef_26 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, h_mem_hyp_2798]; exact hσ2
  have hg : artinGaloisDef_1432 D (u ∘ σ) = artinGaloisDef_26 D (u (σ 0) / u (σ 1)) + artinGaloisDef_26 D (u (σ 2) / u 3) := by
    simp only [artinGaloisDef_1432, Function.comp_apply, h_mem_hyp_2798]
  rw [map_mul, map_mul, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact combinatorics_graph_ne_zero_lem_264 hlt

theorem combinatorics_graph_exists_lem_334 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (hO : ¬ IsCombinatoricsGraphLtPred26 w u)
    (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u) (h_step_hyp_31388 : ∀ k, w (u k) = norm_le_lem w u) :
    ∃ η, WittSubspaceNs8 D w u η := by
  set N := norm_le_lem w u with h_step_hyp_57466
  have hN : N ≠ 0 := by rw [← h_step_hyp_31388 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have val_fld_4070 : 0 < N := zero_lt_iff.mpr hN
  have core_arithmetic_ne_zero_lem_718 : ∀ i j, artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j) := fun i j =>
    combinatorics_graph_eq_lem_1604 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (artinGaloisDef_26 D (u i / u 3))) Finset.univ_nonempty
  set ε := w (artinGaloisDef_26 D (u m / u 3)) with h_step_hyp_16728
  have hmax : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ ε := by
    intro i j
    rw [show artinGaloisDef_26 D (u i / u j) = artinGaloisDef_26 D (u i / u 3) - artinGaloisDef_26 D (u j / u 3) by
      rw [core_arithmetic_ne_zero_lem_718, core_arithmetic_ne_zero_lem_718, core_arithmetic_ne_zero_lem_718]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have h_step_hyp_21166 : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => h_step_hyp_31388 _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (artinGaloisDef_26 D (v i / v j)) ^ 7 :=
    fun v core_arithmetic_eq_lem_15176 => combinatorics_graph_eq_lem_6024 D w v N hN core_arithmetic_eq_lem_15176
  have h_step_hyp_11058 : ∀ σ : Perm (Fin 4), tensor_liouville_eq_lem D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (h_step_hyp_21166 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : tensor_liouville_eq_lem D w u = ε ^ 7 := by
    apply le_antisymm (h_step_hyp_11058 1)
    rw [h_step_hyp_16728, ← hpp u h_step_hyp_31388 m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D w δ u = (ε ^ 7) ^ 14 := by
    unfold PolynomialRingsNs1248; rw [dif_neg IsConvexMeasureExistsPred82, max_eq_left (Finset.sup_le fun k _ => matrix_eq_zero_lem_168 k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [h_eq_hyp_1778, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have h_step_hyp_31850 : ∀ i : Fin 3, ε ≤ max (w (artinGaloisDef_26 D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (artinGaloisDef_26 D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => IsConvexMeasureExistsPred82 ⟨i, h⟩
    have core_arithmetic_eq_lem_15176 : ∀ j, w (coreArithmeticDef_2112 i u j) = N := fun j => h_step_hyp_31388 _
    rw [polynomial_rings_eq_lem_2, hpp _ core_arithmetic_eq_lem_15176, hpp _ core_arithmetic_eq_lem_15176, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have h_step_hyp_14074 : ∀ a b, w (artinGaloisDef_26 D (u a / u b)) = w (artinGaloisDef_26 D (u b / u a)) := fun a b => by
    rw [core_arithmetic_ne_zero_lem_718, core_arithmetic_ne_zero_lem_718, Valuation.map_sub_swap]
  have h_step_hyp_19536 : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (artinGaloisDef_26 D (u a / u b)) ∨ ε ≤ w (artinGaloisDef_26 D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := h_step_hyp_31850 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have h_step_hyp_18170 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (artinGaloisDef_26 D (u a / u b))) (w (artinGaloisDef_26 D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 =>
    le_max_iff.mpr (combinatorics_graph_le_lem_3144 (fun a b => w (artinGaloisDef_26 D (u a / u b))) (h_step_hyp_14074 1 0) (h_step_hyp_14074 2 0)
      (h_step_hyp_14074 3 0) (h_step_hyp_14074 2 1) (h_step_hyp_14074 3 1) (h_step_hyp_14074 3 2) (h_step_hyp_19536 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (h_step_hyp_19536 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := h_step_hyp_19536 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [h_step_hyp_14074 2 1] at h)
      a b c d h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628)
  have h_step_hyp_47996 : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ σ)) := by
    intro σ i log_le_fld_16
    have core_arithmetic_eq_lem_15176 : ∀ j, w (coreArithmeticDef_2112 i (u ∘ σ) j) = N := fun j => h_step_hyp_31388 _
    have h1 := log_le_fld_16.1
    rw [polynomial_rings_eq_lem_2, hpp _ core_arithmetic_eq_lem_15176, hpp _ core_arithmetic_eq_lem_15176] at h1
    have h2' : tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i (u ∘ σ)) ≤ ε ^ 7 := h_step_hyp_11058 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := h_step_hyp_18170 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (abs_ne_zero_lem_194 hp))
  have h_step_hyp_32114 : ∀ σ : Perm (Fin 4), w (complexAnalyticDef_2 D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_le_hyp_4390 σ (complexAnalyticDef_2 D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨h_step_hyp_47996 σ, Or.inl ⟨by rw [combinatorics_graph_eq_lem_2812 w _ N (h_step_hyp_21166 σ)]; exact h_step_hyp_21166 σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [h_step_hyp_21166 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 7) ^ 7 = w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [h_eq_hyp_1778, nu_2, hx, e1, e2] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_42994 : ∀ k, w (combinatoricsGraphDef_306 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := matrix_eq_zero_lem_168 k
    rw [combinatorics_graph_eq_lem_4556 D w δ (u ∘ swap 0 k) N hN (fun i => h_step_hyp_31388 _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_step_hyp_27228 : ∀ g h, combinatoricsGraphDef_306 D δ h g = - combinatoricsGraphDef_306 D δ g h := by
    intro g h; simp only [combinatoricsGraphDef_306, symbol]; ring
  have h_step_hyp_38906 : ∀ i j, i ≠ 3 → j ≠ 3 → w (combinatoricsGraphDef_306 D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := h_step_hyp_42994 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := h_step_hyp_42994 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := h_step_hyp_42994 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have matrix_linear_eq_lem_4104 : w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_step_hyp_27228, Valuation.map_neg]
    have mvpoly_poly_eq_lem_1986 : w (combinatoricsGraphDef_306 D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [h_step_hyp_27228, Valuation.map_neg]
    have polynomial_rings_eq_lem_4406 : w (combinatoricsGraphDef_306 D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [h_step_hyp_27228, Valuation.map_neg]
    have hd : ∀ g, w (combinatoricsGraphDef_306 D δ g g) ≤ ε := fun g => by simp [combinatoricsGraphDef_306, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have val_fld_1074 := combinatorics_graph_prop_lem_274 hL D u hu w δ q h2 hA hF N ε hN hε h_step_hyp_31388 hmax h_step_hyp_38906 h_step_hyp_32114
  have prop_fld_212 : m ≠ 3 := by
    rintro rfl; apply hε; rw [h_step_hyp_16728, div_self (hu.ne 3)]; simp [artinGaloisDef_26]
  obtain ⟨τ, h_step_hyp_23186, h_le_hyp_8702, h_mem_hyp_2746⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm prop_fld_212), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have h_step_hyp_13388 : ∀ i, w ((u ∘ τ) i) = N := fun i => h_step_hyp_31388 _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have h_mem_hyp_1110 : ∀ k, artinGaloisDef_26 D ((u ∘ τ) k / (u ∘ τ) 3) = artinGaloisDef_26 D ((u ∘ τ) k) - artinGaloisDef_26 D ((u ∘ τ) 3) :=
    fun k => core_arithmetic_ne_zero_lem_718 (τ k) (τ 3)
  have h_eq_hyp_1636 : artinGaloisDef_26 D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [h_mem_hyp_1110, sub_self]
  have hR1 : (u ∘ τ) 0 * artinGaloisDef_26 D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * artinGaloisDef_26 D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * artinGaloisDef_26 D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have h_le_hyp_12146 : ∀ k, (u ∘ τ) k * artinGaloisDef_26 D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [artinGaloisDef_26, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [h_mem_hyp_1110, h_mem_hyp_1110, h_mem_hyp_1110]
    linear_combination h_le_hyp_12146 0 + h_le_hyp_12146 1 + h_le_hyp_12146 2 + hD - artinGaloisDef_26 D ((u ∘ τ) 3) * hs + h_le_hyp_12146 3
  have hp0 : w (artinGaloisDef_26 D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, h_le_hyp_8702, h_step_hyp_23186]
    exact h_step_hyp_16728.symm
  have h_le_hyp_668 : w (artinGaloisDef_26 D ((u ∘ τ) 1 / (u ∘ τ) 3) - artinGaloisDef_26 D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + artinGaloisDef_26 D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have IsCoreArithmeticExistsPred468 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have h_step_hyp_18308 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have matrix_linear_eq_zero_lem_828 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have h_eq_hyp_936 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := val_fld_1074 (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, h_eq_hyp_936, h_step_hyp_23186])
      (by rw [Perm.mul_apply, matrix_linear_eq_zero_lem_828, h_le_hyp_8702])
    simp only [Perm.mul_apply, IsCoreArithmeticExistsPred468, h_step_hyp_18308, matrix_linear_eq_zero_lem_828, h_le_hyp_8702] at h
    have e : artinGaloisDef_26 D ((u ∘ τ) 1 / (u ∘ τ) 3) - artinGaloisDef_26 D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + artinGaloisDef_26 D ((u ∘ τ) 0 / (u ∘ τ) 3) = artinGaloisDef_26 D (u (τ 1) / u (τ 2)) + artinGaloisDef_26 D (u m / u 3) := by
      simp only [Function.comp_apply, h_le_hyp_8702, h_step_hyp_23186, core_arithmetic_ne_zero_lem_718]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (artinGaloisDef_26 D ((u ∘ τ) a / (u ∘ τ) 3) - artinGaloisDef_26 D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (artinGaloisDef_26 D ((u ∘ τ) c / (u ∘ τ) 3) - artinGaloisDef_26 D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    have := h_step_hyp_18170 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne core_arithmetic_eq_lem_23628)
    simp only [Function.comp_apply, core_arithmetic_ne_zero_lem_718] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have h_eq_hyp_4800 : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, h_mem_hyp_2746] using this
  obtain ⟨η, hη⟩ := combinatorics_graph_prop_lem_944 w h2 (u ∘ τ) (fun k => artinGaloisDef_26 D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε h_step_hyp_13388 hs h_eq_hyp_1636 hR1 hp0 (fun i => hmax _ _) h_le_hyp_668
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) h_eq_hyp_4800
  refine ⟨η, ?_⟩
  unfold WittSubspaceNs8
  refine ⟨fun k hk => ?_, fun k l artin_galois_exists_lem_838 _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, h_mem_hyp_2746] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne artin_galois_exists_lem_838)).2
    simp only [Function.comp_apply, h_mem_hyp_2746] at this
    rwa [core_arithmetic_ne_zero_lem_718 k, core_arithmetic_ne_zero_lem_718 l, sub_sub_sub_cancel_right, ← core_arithmetic_ne_zero_lem_718 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (h_step_hyp_31388 _) (ne_of_lt h)

theorem combinatorics_graph_eq_lem_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : artinGaloisDef_26 D (u l / u k) = -artinGaloisDef_26 D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem combinatorics_graph_eq_of_sum_lem_60 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (h_step_hyp_31388 : ∀ k, k ≠ a → w (u k) = norm_le_lem w u)
    (ha : w (u a) < norm_le_lem w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = norm_le_lem w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < norm_le_lem w u → w y = norm_le_lem w u → w (x + y) = norm_le_lem w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have artin_galois_eq_lem_4406 : ∀ x y z, x = -(y + z) → w y < norm_le_lem w u → w z = norm_le_lem w u → w x = norm_le_lem w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have h_step_hyp_45880 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h_step_hyp_45880 k with rfl | rfl | rfl | rfl <;> rcases h_step_hyp_45880 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (h_step_hyp_31388 _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (h_step_hyp_31388 _ (by decide)))
    | exact artin_galois_eq_lem_4406 _ _ (u 3) (by linear_combination h4) ha (h_step_hyp_31388 3 (by decide))
    | exact artin_galois_eq_lem_4406 _ _ (u 2) (by linear_combination h4) ha (h_step_hyp_31388 2 (by decide))
    | exact artin_galois_eq_lem_4406 _ _ (u 1) (by linear_combination h4) ha (h_step_hyp_31388 1 (by decide))

theorem combinatorics_graph_ne_zero_lem_284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : artinGaloisDef_26 D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * artinGaloisDef_26 D (x 0 / x 3)) < N * w (artinGaloisDef_26 D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (artinGaloisDef_26 D (x i / x j) - artinGaloisDef_26 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (artinGaloisDef_26 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_step_hyp_24744
  have hom : ∀ i j, artinGaloisDef_26 D (x i / x j) = f i - f j := by
    intro i j
    have hi := coeff_ne_zero_of_val_lem i
    have hj := coeff_ne_zero_of_val_lem j
    simp only [artinGaloisDef_26, h_step_hyp_24744, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_step_hyp_24744]
    field_simp [coeff_ne_zero_of_val_lem i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using coeff_ne_zero_of_val_lem 1
  have h_le_hyp_1950 : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have h_lt_hyp_2154 : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos h_le_hyp_1950 h_lt_hyp_2154
  have h_step_hyp_44336 : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have h_le_hyp_5458 : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have matrix_linear_eq_lem_4600 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have h_lt_hyp_2070 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine matrix_linear_eq_lem_4600 _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 h_lt_hyp_2154
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have h_sum_hyp_116 : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE h_step_hyp_4898
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ h_le_hyp_1950,
      mul_comm]
    exact h_step_hyp_4898
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (h_lt_hyp_2070 _ _ hA (h_step_hyp_44336 _ h_sum_hyp_116))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact h_step_hyp_44336 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine matrix_linear_eq_lem_4600 _ _ ?_ (h_step_hyp_44336 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact h_lt_hyp_2070 _ _ hA (h_step_hyp_44336 _ h_sum_hyp_116)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine matrix_linear_eq_lem_4600 _ _ ?_ (h_step_hyp_44336 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem combinatorics_graph_lt_lem_282 {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem combinatorics_graph_ne_lem_64 : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem combinatorics_graph_exists_lem_488 : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem combinatorics_graph_exists_lem_238 : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem combinatorics_graph_eq_zero_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, artinGaloisDef_26, div_self (hu k)]

theorem combinatorics_graph_ne_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (h_step_hyp_31388 : ∀ k, k ≠ a → w (u k) = norm_le_lem w u) (ha : w (u a) < norm_le_lem w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < tensor_liouville_eq_lem D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = norm_le_lem w u → w (u l) = norm_le_lem w u →
      w (artinGaloisDef_26 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : norm_le_lem w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have h_le_hyp_1950 : 0 < norm_le_lem w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨matrix_linear_eq_lem_4104, c0, h1, h2, h3⟩ := combinatorics_graph_exists_lem_488 a
    exact ⟨(matrix_linear_eq_lem_4104, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (artinGaloisDef_26 D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := combinatorics_graph_exists_lem_238 a b c hba hca hbc
  have hep : 0 < tensor_liouville_eq_lem D w u := by
    obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
    have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)) (pow_ne_zero 7 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : tensor_liouville_eq_lem D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [combinatorics_graph_eq_zero_lem_150 D w u coeff_ne_zero_of_val_lem] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have h_ne_hyp_46 : j ≠ a := by
    rintro rfl
    rw [combinatorics_graph_eq_lem_288 D w u coeff_ne_zero_of_val_lem] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [combinatorics_graph_eq_zero_lem_150 D w u coeff_ne_zero_of_val_lem] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (artinGaloisDef_26 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_step_hyp_31388 k hk, h_step_hyp_31388 l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : tensor_liouville_eq_lem D w u ≤ w (artinGaloisDef_26 D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia h_ne_hyp_46]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, h_ne_hyp_46, hii⟩) 7
  have hM : artinGaloisDef_26 D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact combinatorics_graph_ne_lem_64 a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * artinGaloisDef_26 D (u a / u d)) < norm_le_lem w u * w (artinGaloisDef_26 D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, h_step_hyp_31388 d hda, div_lt_iff₀ (pow_pos h_le_hyp_1950 2)] at h1
    rw [map_mul]
    refine combinatorics_graph_lt_lem_282 ha ?_
    refine (mul_lt_mul_iff_of_pos_right h_le_hyp_1950).mp ?_
    calc w (u a) * w (artinGaloisDef_26 D (u a / u d)) ^ 7 * norm_le_lem w u
        = w (u a) * norm_le_lem w u * w (artinGaloisDef_26 D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (artinGaloisDef_26 D (u b / u c)) ^ 7 * norm_le_lem w u ^ 2 := h1
      _ = norm_le_lem w u * w (artinGaloisDef_26 D (u b / u c)) ^ 7 * norm_le_lem w u := by
          rw [pow_two]
          ac_rfl
  have core := combinatorics_graph_ne_zero_lem_284 D w h2 ![u a, u b, u c, u d] (norm_le_lem w u) hsum
    (fun i => by fin_cases i <;> simp [coeff_ne_zero_of_val_lem]) ha (h_step_hyp_31388 b hba) (h_step_hyp_31388 c hca) (h_step_hyp_31388 d hda)
    hM hpd
  refine ⟨artinGaloisDef_26 D (u b / u c) / (u b + u c), fun k l artin_galois_exists_lem_838 hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases combinatorics_graph_ne_lem_64 a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases combinatorics_graph_ne_lem_64 a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) artin_galois_exists_lem_838
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem combinatorics_graph_lt_lem_172 {s N Y Z : Γ} (hs : s < N) (IsConvexMeasureExistsPred82 : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have core_arithmetic_eq_lem_23628 : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right core_arithmetic_eq_lem_23628 IsConvexMeasureExistsPred82
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem combinatorics_graph_lt_lem_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * artinGaloisDef_26 D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * artinGaloisDef_26 D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * artinGaloisDef_26 D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with h_step_hyp_24744
  have hom : ∀ i j, artinGaloisDef_26 D (x i / x j) = f i - f j := by
    intro i j
    have hi := coeff_ne_zero_of_val_lem i
    have hj := coeff_ne_zero_of_val_lem j
    simp only [artinGaloisDef_26, h_step_hyp_24744, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [h_step_hyp_24744]
    field_simp [coeff_ne_zero_of_val_lem i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have h_le_hyp_8370 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have matrix_linear_exists_lem_288 : ∀ t : Fin 4, w (x t * x 2 * artinGaloisDef_26 D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have h_step_hyp_62116 : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using coeff_ne_zero_of_val_lem t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have h_deriv_hyp_28 : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [h_deriv_hyp_28, zero_pow (by norm_num), mul_zero]
        exact h_le_hyp_8370
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (matrix_linear_exists_lem_288 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (h_step_hyp_62116.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (h_step_hyp_62116.trans (max_le le_rfl h))
  ·
    have h_step_hyp_62116 : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact h_le_hyp_8370
      have hs := combinatorics_graph_lt_lem_172 ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (matrix_linear_exists_lem_288 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (h_step_hyp_62116.trans (max_le h le_rfl))
    · exact key 0 h0 (h_step_hyp_62116.trans (max_le le_rfl h))

theorem combinatorics_graph_eq_lem_3752 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem combinatorics_graph_eq_lem_1090 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (coreArithmeticDef_2112 i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold coreArithmeticDef_2112
  rw [pp, combinatorics_graph_eq_lem_3752]
  rfl

theorem combinatorics_graph_lt_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) :
    0 < tensor_liouville_eq_lem D w u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : norm_le_lem w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = norm_le_lem w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (coeff_ne_zero_of_val_lem 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
  have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : artinGaloisDef_26 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)) (pow_ne_zero 7 tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem combinatorics_graph_ne_lem_34 : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem combinatorics_graph_eq_lem_3596 : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem combinatorics_graph_not_lem_72 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < norm_le_lem w u) (hb : w (u b) < norm_le_lem w u) : False := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_le_hyp_1950 : 0 < norm_le_lem w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ norm_le_lem w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := combinatorics_graph_ne_lem_34 a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact combinatorics_graph_ne_lem_64 a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : norm_le_lem w u = w (u m) := hm
  have core_arithmetic_eq_lem_7230 : ¬ (w (u c) < norm_le_lem w u ∧ w (u d) < norm_le_lem w u) := by
    rintro ⟨hc, hd⟩
    rcases combinatorics_graph_ne_lem_64 a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = norm_le_lem w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => core_arithmetic_eq_lem_7230 ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = norm_le_lem w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => core_arithmetic_eq_lem_7230 ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := combinatorics_graph_lt_lem_70 D u hu w
  have h_step_hyp_29290 : ∀ p q : Fin 4, w (u p * u q * artinGaloisDef_26 D (u p / u q) ^ 7) ≤ tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos h_le_hyp_1950 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := combinatorics_graph_lt_lem_160 D w (u ∘ ![a, b, c, d]) (norm_le_lem w u) (tensor_liouville_eq_lem D w u)
    (by simpa using hsum) (fun i => coeff_ne_zero_of_val_lem _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => h_step_hyp_29290 _ _)
  have hAB' : pp D w u a b < tensor_liouville_eq_lem D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_le_hyp_1950 2)]
    simpa using hAB
  have h_step_hyp_18442 : pp D w u c d < tensor_liouville_eq_lem D w u := by
    rw [pp, div_lt_iff₀ (pow_pos h_le_hyp_1950 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < tensor_liouville_eq_lem D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [combinatorics_graph_eq_lem_288 D w u coeff_ne_zero_of_val_lem]
      exact hAB'
    · exact h_step_hyp_18442
    · rw [combinatorics_graph_eq_lem_288 D w u coeff_ne_zero_of_val_lem]
      exact h_step_hyp_18442
  obtain ⟨i, matrix_linear_le_lem_662, h23⟩ := combinatorics_graph_eq_lem_3596 a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine IsConvexMeasureExistsPred82 ⟨i, ?_⟩
  show max (pp D w (coreArithmeticDef_2112 i u) 0 1) (pp D w (coreArithmeticDef_2112 i u) 2 3) < tensor_liouville_eq_lem D w u
  rw [combinatorics_graph_eq_lem_1090, combinatorics_graph_eq_lem_1090]
  exact max_lt (hP _ _ matrix_linear_le_lem_662) (hP _ _ h23)

theorem combinatorics_graph_eq_lem_2444 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, combinatorics_graph_eq_lem_3752]
  rfl

theorem combinatorics_graph_eq_lem_1702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ ρ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_2444]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [combinatorics_graph_eq_lem_2444] using this

theorem combinatorics_graph_lt_lem_764 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (ρ : Perm (Fin 4)) : ¬ polynomial_rings_eq_lem_2 D w (u ∘ ρ) < tensor_liouville_eq_lem D w u := by
  intro h
  have coeff_ne_zero_of_val_lem := hu.ne
  have matrix_linear_le_lem_662 : pp D w u (ρ 0) (ρ 1) < tensor_liouville_eq_lem D w u :=
    lt_of_le_of_lt (by rw [← combinatorics_graph_eq_lem_2444]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < tensor_liouville_eq_lem D w u :=
    lt_of_le_of_lt (by rw [← combinatorics_graph_eq_lem_2444]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < tensor_liouville_eq_lem D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact matrix_linear_le_lem_662
    · rw [combinatorics_graph_eq_lem_288 D w u coeff_ne_zero_of_val_lem]
      exact matrix_linear_le_lem_662
    · exact h23
    · rw [combinatorics_graph_eq_lem_288 D w u coeff_ne_zero_of_val_lem]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, h_step_hyp_50438, h_eq_hyp_7186⟩ := combinatorics_graph_eq_lem_3596 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine IsConvexMeasureExistsPred82 ⟨i, ?_⟩
  show max (pp D w (coreArithmeticDef_2112 i u) 0 1) (pp D w (coreArithmeticDef_2112 i u) 2 3) < tensor_liouville_eq_lem D w u
  rw [combinatorics_graph_eq_lem_1090, combinatorics_graph_eq_lem_1090]
  exact max_lt (hP _ _ h_step_hyp_50438) (hP _ _ h_eq_hyp_7186)

theorem combinatorics_graph_eq_lem_1016 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u) :
    PolynomialRingsNs1248 D w δ u = tensor_liouville_eq_lem D w u ^ 14 := by
  unfold PolynomialRingsNs1248
  rw [dif_neg IsConvexMeasureExistsPred82, max_eq_left (Finset.sup_le fun k _ => matrix_eq_zero_lem_168 k)]

theorem prod_lt_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = norm_le_lem w u) :
    w ((∏ i, u i) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ σ) ^ 7) < tensor_liouville_eq_lem D w u ^ 2 * norm_le_lem w u ^ 8 := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : 0 < norm_le_lem w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem _))
  have hIs : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) (complexAnalyticDef_2 D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [combinatorics_graph_eq_lem_3752]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : coreArithmeticDef_2112 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, combinatorics_graph_eq_lem_1702] at h1
    exact combinatorics_graph_lt_lem_764 D u hu w IsConvexMeasureExistsPred82 _ h1
  have hl := h_le_hyp_4390 σ _ hIs
  rw [combinatorics_graph_eq_lem_1016 D u w δ IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168, nu_2, show tensor_liouville_eq_lem D w u ^ 14 = (tensor_liouville_eq_lem D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [mvpoly_poly_tot_deg_le_lem_206] at hl'
  have hu0 : w ((u ∘ σ) 0) = norm_le_lem w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * complexAnalyticDef_2 D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := coeff_ne_zero_of_val_lem (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def combinatoricsGraphDef_430 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * artinGaloisDef_26 D B - δ B / B * artinGaloisDef_26 D A + δ B / B * artinGaloisDef_26 D C - δ C / C * artinGaloisDef_26 D B +
    δ C / C * artinGaloisDef_26 D A - δ A / A * artinGaloisDef_26 D C

theorem combinatorics_graph_le_lem_2968 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (h_ne_zero_hyp_1368 : A ≠ 0) (hB0 : B ≠ 0) (val_fld_5594 : C ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (A / C) (B / C) - combinatoricsGraphDef_430 D δ A B C / 2) ≤
      max (w (artinGaloisDef_26 D (A / C))) (w (artinGaloisDef_26 D (B / C))) := by
  have h_le_hyp_11598 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set CoreArithmeticNs3744 := δ A - A / C * δ C - C * δ (A / C) with h_step_hyp_33408
  set E2 := δ B - B / C * δ C - C * δ (B / C) with h_step_hyp_58780
  have val_fld_2826 : w CoreArithmeticNs3744 ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A val_fld_5594, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr val_fld_5594)] at this
    simpa [h_step_hyp_33408] using this
  have val_fld_1674 : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B val_fld_5594, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr val_fld_5594)] at this
    simpa [h_step_hyp_58780] using this
  have coreArithmeticDef_2274 : combinatoricsGraphDef_306 D δ (A / C) (B / C) - combinatoricsGraphDef_430 D δ A B C / 2 =
      (-(CoreArithmeticNs3744 / A) * artinGaloisDef_26 D (B / C) + E2 / B * artinGaloisDef_26 D (A / C)) / 2 := by
    have h_sum_le_hyp_20 : δ (A / C) = (δ A - A / C * δ C - CoreArithmeticNs3744) / C := by
      rw [h_step_hyp_33408]
      field_simp
      ring
    have h_step_hyp_38314 : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [h_step_hyp_58780]
      field_simp
      ring
    simp only [combinatoricsGraphDef_306, symbol, combinatoricsGraphDef_430, artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, h_sum_le_hyp_20, h_step_hyp_38314]
    field_simp
    ring
  rw [coreArithmeticDef_2274, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w CoreArithmeticNs3744 / w A * w (artinGaloisDef_26 D (B / C)) ≤ w 2 * w (artinGaloisDef_26 D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr h_ne_zero_hyp_1368))]
          exact val_fld_2826
      _ ≤ max (w (artinGaloisDef_26 D (A / C))) (w (artinGaloisDef_26 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (artinGaloisDef_26 D (A / C)) ≤ w 2 * w (artinGaloisDef_26 D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact val_fld_1674
      _ ≤ max (w (artinGaloisDef_26 D (A / C))) (w (artinGaloisDef_26 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem combinatorics_graph_ne_lem_48 : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem combinatorics_graph_prop_lem_1156 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (Ω : Γ) (h_step_hyp_61992 : ∀ x y, w (artinGaloisDef_26 D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (matrix_linear_eq_lem_7668 : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (combinatoricsGraphDef_306 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (combinatoricsGraphDef_306 D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have h_le_hyp_1738 : ∀ A B C : Fin 4, w (combinatoricsGraphDef_306 D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (combinatoricsGraphDef_430 D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := combinatorics_graph_le_lem_2968 D w δ hA h2 (coeff_ne_zero_of_val_lem A) (coeff_ne_zero_of_val_lem B) (coeff_ne_zero_of_val_lem C)
    have e : combinatoricsGraphDef_430 D δ (u A) (u B) (u C) / 2 = combinatoricsGraphDef_306 D δ (u A / u C) (u B / u C) -
        (combinatoricsGraphDef_306 D δ (u A / u C) (u B / u C) - combinatoricsGraphDef_430 D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (h_step_hyp_61992 _ _) (h_step_hyp_61992 _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (combinatoricsGraphDef_430 D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases combinatorics_graph_ne_lem_48 m p a j matrix_linear_eq_lem_7668 ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := h_le_hyp_1738 _ _ _ hjk
    · exact hh
    · rwa [show combinatoricsGraphDef_430 D δ (u a) (u j) (u p) = combinatoricsGraphDef_430 D δ (u p) (u a) (u j) by
        unfold combinatoricsGraphDef_430; ring] at hh
    · rwa [show combinatoricsGraphDef_430 D δ (u j) (u p) (u a) = combinatoricsGraphDef_430 D δ (u p) (u a) (u j) by
        unfold combinatoricsGraphDef_430; ring] at hh
    · rwa [show combinatoricsGraphDef_430 D δ (u a) (u p) (u j) = -combinatoricsGraphDef_430 D δ (u p) (u a) (u j) by
        unfold combinatoricsGraphDef_430; ring, hw] at hh
    · rwa [show combinatoricsGraphDef_430 D δ (u p) (u j) (u a) = -combinatoricsGraphDef_430 D δ (u p) (u a) (u j) by
        unfold combinatoricsGraphDef_430; ring, hw] at hh
    · rwa [show combinatoricsGraphDef_430 D δ (u j) (u a) (u p) = -combinatoricsGraphDef_430 D δ (u p) (u a) (u j) by
        unfold combinatoricsGraphDef_430; ring, hw] at hh
  have hn := combinatorics_graph_le_lem_2968 D w δ hA h2 (coeff_ne_zero_of_val_lem p) (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem j)
  have e : combinatoricsGraphDef_306 D δ (u p / u j) (u a / u j) = combinatoricsGraphDef_430 D δ (u p) (u a) (u j) / 2 +
      (combinatoricsGraphDef_306 D δ (u p / u j) (u a / u j) - combinatoricsGraphDef_430 D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (h_step_hyp_61992 _ _) (h_step_hyp_61992 _ _))))

theorem combinatorics_graph_eq_lem_6122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    artinGaloisDef_26 D (h / g) = -artinGaloisDef_26 D (g / h) := by
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_prop_lem_704 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_670 : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem prod_eq_lem_276 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (h_step_hyp_31388 : ∀ k, k ≠ a → w (u k) = norm_le_lem w u) : w (∏ i, u i) = w (u a) * norm_le_lem w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => h_step_hyp_31388 k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem combinatorics_graph_prop_lem_1400 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (h_step_hyp_61992 : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (h_step_hyp_44928 : w (artinGaloisDef_26 D (v 2 / v 3)) = Ω) (h_step_hyp_10984 : w (artinGaloisDef_26 D (v 0 / v 1)) < Ω)
    (h_step_hyp_55924 : w (artinGaloisDef_26 D (v 1 / v 3)) ≤ Ω) (h_step_hyp_45464 : w (artinGaloisDef_26 D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (combinatoricsGraphDef_306 D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (h_step_hyp_26740 : w (complexAnalyticDef_2 D δ q v) < Ω ^ 2) (infPlaceFinPlaceDiscrDef : w (complexAnalyticDef_2 D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * complexAnalyticDef_2 D δ q v + v 0 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 2 / v 3))) ^ 2) :
    False := by
  have val_fld_1074 : w (artinGaloisDef_1432 D v) = Ω := by
    unfold artinGaloisDef_1432
    rw [w.map_add_eq_of_lt_right (h_step_hyp_10984.trans_eq h_step_hyp_44928.symm), h_step_hyp_44928]
  have hP : w (v 0 * v 1 * artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, h_step_hyp_44928, val_fld_1074, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * complexAnalyticDef_2 D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left h_step_hyp_26740 (pow_pos hN 2)
  have h_step_hyp_61424 : w (v 0 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left infPlaceFinPlaceDiscrDef (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * complexAnalyticDef_2 D δ q v + v 0 ^ 2 * complexAnalyticDef_2 D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * artinGaloisDef_26 D (v 2 / v 3) * artinGaloisDef_1432 D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 h_step_hyp_61424).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le h_step_hyp_55924 h_step_hyp_44928.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le h_step_hyp_45464 h_step_hyp_44928.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, h_step_hyp_44928]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * artinGaloisDef_26 D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN h_step_hyp_61992) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem combinatorics_graph_prop_lem_1112 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q)
    (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u)
    (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u) (a : Fin 4)
    (h_step_hyp_31388 : ∀ k, k ≠ a → w (u k) = norm_le_lem w u) (ha : w (u a) < norm_le_lem w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < tensor_liouville_eq_lem D w u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hN : 0 < norm_le_lem w u := lt_of_le_of_lt zero_le ha
  have hep := combinatorics_graph_lt_lem_70 D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (coeff_ne_zero_of_val_lem a))
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have h_ne_zero_hyp_740 : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_ne_zero_hyp_556
  obtain ⟨prodDef_92, hjs, h_step_hyp_54116⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (artinGaloisDef_26 D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs h_step_hyp_54116
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a prodDef_92 := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, h_step_hyp_31388 i hi, h_step_hyp_31388 prodDef_92 hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (h_step_hyp_54116 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (artinGaloisDef_26 D (u a / u prodDef_92)) with h_step_hyp_61076
  have hE : tensor_liouville_eq_lem D w u * norm_le_lem w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, h_step_hyp_31388 prodDef_92 hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc tensor_liouville_eq_lem D w u * norm_le_lem w u * norm_le_lem w u = tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * norm_le_lem w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * norm_le_lem w u := by ac_rfl
  have h_card_lt_hyp_16 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (artinGaloisDef_26 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, h_step_hyp_31388 k hk, h_step_hyp_31388 l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have h_ne_hyp_10 : ∀ k l, k ≠ a → l ≠ a → w (artinGaloisDef_26 D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (artinGaloisDef_26 D (u k / u l)) ^ 7 * norm_le_lem w u < Ω ^ 7 * norm_le_lem w u := by
      calc w (artinGaloisDef_26 D (u k / u l)) ^ 7 * norm_le_lem w u ≤ tensor_liouville_eq_lem D w u * norm_le_lem w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < norm_le_lem w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos h_card_lt_hyp_16 7)
        _ = Ω ^ 7 * norm_le_lem w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have h_step_hyp_49242 : ∀ x y, w (artinGaloisDef_26 D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [artinGaloisDef_26, div_self (coeff_ne_zero_of_val_lem a)]
      · rw [hx]
        exact h_step_hyp_54116 y hy
    · by_cases hy : y = a
      · rw [hy, combinatorics_graph_eq_lem_6122 D (coeff_ne_zero_of_val_lem a) (coeff_ne_zero_of_val_lem x), Valuation.map_neg]
        exact h_step_hyp_54116 x hx
      · exact (h_ne_hyp_10 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, artin_galois_exists_lem_838⟩ := combinatorics_graph_ne_lem_34 a prodDef_92 (Ne.symm hjs)
  have mvpoly_poly_tot_deg_le_lem_206 := prod_eq_lem_276 w u a h_step_hyp_31388
  have h_ne_hyp_366 : ∀ m, m ≠ a →
      w (combinatoricsGraphDef_306 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := matrix_eq_zero_lem_168 m
    rw [det_deriv_eq_lem_6, combinatorics_graph_eq_lem_3752, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, mvpoly_poly_tot_deg_le_lem_206] at h1
    have h2' : w (combinatoricsGraphDef_306 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * norm_le_lem w u ^ 3) ≤ Ω ^ 7 * (w (u a) * norm_le_lem w u ^ 3) := by
      calc _ = w (u a) * norm_le_lem w u ^ 3 *
            w (combinatoricsGraphDef_306 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 4 := h1
        _ = tensor_liouville_eq_lem D w u * norm_le_lem w u * norm_le_lem w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * norm_le_lem w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * norm_le_lem w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := combinatorics_graph_prop_lem_1156 D w δ hA h_ne_zero_hyp_740 u coeff_ne_zero_of_val_lem Ω h_step_hyp_49242 k l a prodDef_92 artin_galois_exists_lem_838.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (h_ne_hyp_366 k hka)
  have hjk := combinatorics_graph_prop_lem_1156 D w δ hA h_ne_zero_hyp_740 u coeff_ne_zero_of_val_lem Ω h_step_hyp_49242 l k a prodDef_92 artin_galois_exists_lem_838 hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (h_ne_hyp_366 l hla)
  have h_step_hyp_32836 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = norm_le_lem w u → w (complexAnalyticDef_2 D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := prod_lt_lem_2 D u hu w δ q h_le_hyp_4390 IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 σ hσ
    rw [map_mul, map_pow, map_pow, mvpoly_poly_tot_deg_le_lem_206] at h1
    have h3 : w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 7 * (w (u a) * norm_le_lem w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * norm_le_lem w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * norm_le_lem w u ^ 3) ^ 2 * w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < tensor_liouville_eq_lem D w u ^ 2 * norm_le_lem w u ^ 8 := h1
        _ = (tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * norm_le_lem w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc tensor_liouville_eq_lem D w u * norm_le_lem w u ^ 4 = tensor_liouville_eq_lem D w u * norm_le_lem w u * norm_le_lem w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * norm_le_lem w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * norm_le_lem w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := combinatorics_graph_eq_lem_670 k l a prodDef_92 artin_galois_exists_lem_838 hka hkj hla hlj (Ne.symm hjs)
  have norm_le_lem_352 := combinatorics_graph_eq_lem_670 l k a prodDef_92 artin_galois_exists_lem_838.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp norm_le_lem_352) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have matrix_linear_eq_lem_9940 : (u ∘ σ1) 3 = u prodDef_92 := rfl
  have h_eq_hyp_1942 : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (combinatorics_graph_prop_lem_704 D u hu σ1) w δ q h2 hA hF
    (by rw [combinatorics_graph_eq_lem_3752, matrix_linear_eq_lem_9940]; exact h_step_hyp_31388 prodDef_92 hjs)).2
  rw [h_eq_hyp_1942] at hK
  refine combinatorics_graph_prop_lem_1400 D w δ q (u ∘ σ1) (norm_le_lem w u) Ω h2 hN h_card_lt_hyp_16
    (by rw [e0]; exact h_step_hyp_31388 k hka) (by rw [e1]; exact h_step_hyp_31388 l hla) (by rw [matrix_linear_eq_lem_9940]; exact h_step_hyp_31388 prodDef_92 hjs)
    (by rw [e2, matrix_linear_eq_lem_9940]) (by rw [e0, e1]; exact h_ne_hyp_10 k l hka hla) (by rw [e1, matrix_linear_eq_lem_9940]; exact h_step_hyp_49242 _ _)
    (by rw [e0, matrix_linear_eq_lem_9940]; exact h_step_hyp_49242 _ _) (by rw [e1, e2, matrix_linear_eq_lem_9940]; exact hjl)
    (by rw [e0, e2, matrix_linear_eq_lem_9940]; exact hjk) (h_step_hyp_32836 σ1 (h_step_hyp_31388 k hka)) ?_ hK
  rw [h_eq_hyp_1942]
  exact h_step_hyp_32836 σ2 (h_step_hyp_31388 l hla)

theorem combinatorics_graph_prop_lem_106 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hF : CombinatoricsGraphStruct30 w δ q) (hw : ∀ g, IsPolynomialRingsIffPred48 (w g) = 0)
    (h_le_hyp_4390 : AbelianHeightsNs112 D w δ q u) (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (hO : ¬ IsCombinatoricsGraphLtPred26 w u)
    (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u) (h_step_hyp_47216 : ¬ ∀ k, w (u k) = norm_le_lem w u) :
    ∃ η, WittSubspaceNs8 D w u η := by
  have hle : ∀ k, w (u k) ≤ norm_le_lem w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < norm_le_lem w u := by
    by_contra h
    push Not at h
    exact h_step_hyp_47216 fun k => le_antisymm (hle k) (h k)
  have h_step_hyp_31388 : ∀ k, k ≠ a → w (u k) = norm_le_lem w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => combinatorics_graph_not_lem_72 D u hu w IsConvexMeasureExistsPred82 hk hk' ha)
  have hp := combinatorics_graph_prop_lem_1112 hL D u hu w δ q h2 hA hF h_le_hyp_4390 IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 a h_step_hyp_31388 ha
  obtain ⟨η, hη⟩ := combinatorics_graph_ne_lem_30 D u hu w h2 a h_step_hyp_31388 ha hp
  refine ⟨η, fun k hk => combinatorics_graph_eq_of_sum_lem_60 w u hu.eq a h_step_hyp_31388 ha k hk, hη, ?_⟩
  intro k l artin_galois_exists_lem_838 h_le_hyp_2592
  have hka : k = a ∨ l = a := by
    rcases h_le_hyp_2592 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (h_step_hyp_31388 k h'))
    · exact Or.inr (by_contra fun h' => h.ne (h_step_hyp_31388 l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm artin_galois_exists_lem_838)
  · rw [combinatorics_graph_eq_lem_288 D w u hu.ne]
    exact hp k artin_galois_exists_lem_838

theorem combinatorics_graph_le_lem_486 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem combinatorics_graph_le_lem_636 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem combinatorics_graph_le_lem_1280 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_step_hyp_62116 : w (artinGaloisDef_26 D x) ≤ m) (h_step_hyp_32508 : w (artinGaloisDef_26 D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * artinGaloisDef_26 D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * artinGaloisDef_26 D x := by
    simp only [symbol, artinGaloisDef_26, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := combinatorics_graph_le_lem_636 hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (combinatorics_graph_le_lem_486 hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) h_step_hyp_32508
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) h_step_hyp_62116

theorem combinatorics_graph_le_lem_2932 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (h_step_hyp_62116 : w (artinGaloisDef_26 D x) ≤ m) (h_step_hyp_48180 : w (artinGaloisDef_26 D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * artinGaloisDef_26 D x +
        (δ (1 / x) / (1 / x) + δ x / x) * artinGaloisDef_26 D (y / x)) := by
    simp only [symbol, artinGaloisDef_26, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := combinatorics_graph_le_lem_636 hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := combinatorics_graph_le_lem_636 hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (combinatorics_graph_le_lem_486 hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha h_step_hyp_62116
  · rw [map_mul]
    exact mul_le_mul' hb h_step_hyp_48180

theorem combinatorics_graph_le_lem_2844 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem combinatorics_graph_ne_lem_40 {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have complex_analytic_ne_zero_lem_6 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have linear_recurrence_eq_lem_486 := hc a b c hab hbc hac h
    have linear_recurrence_eq_lem_500 := hc b c a hbc hac.symm hab.symm linear_recurrence_eq_lem_486
    exact ⟨hs a b c h, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, hs c a b linear_recurrence_eq_lem_500, hs b c a linear_recurrence_eq_lem_486⟩
  obtain ⟨a0, matrix_linear_eq_lem_4104, c0, d0, e0⟩ := complex_analytic_ne_zero_lem_6 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, mvpoly_poly_eq_lem_1986, c1, d1, e1⟩ := complex_analytic_ne_zero_lem_6 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, polynomial_rings_eq_lem_4406, c2, d2, e2⟩ := complex_analytic_ne_zero_lem_6 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_12938, d3, matrix_linear_eq_lem_9940⟩ := complex_analytic_ne_zero_lem_6 1 2 0 (by decide) (by decide) (by decide) h3
  clear complex_analytic_ne_zero_lem_6 hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem combinatorics_graph_prop_lem_310 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, ArtinGaloisNs758 S t) (hF0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0)
    (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (h_le_hyp_4390 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u) (η : F) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η)
    (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D S.polynomial_rings_lt_lem_158 S.δ0 (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) : ConvexMeasurePermNs D S q u η := by
  intro h_step_hyp_31388 σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨N, h_tot_deg_le_hyp_6⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = N := fun k => (h_step_hyp_31388 k).trans h_tot_deg_le_hyp_6
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m, S.polynomial_rings_lt_lem_158 η * N = m := ⟨_, rfl⟩
  have matrix_linear_eq_lem_662 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) = N := (hS.1 1 (by decide)).trans h_tot_deg_le_hyp_6
  have s2 : S.polynomial_rings_lt_lem_158 (u 0 + u 2) = N := (hS.1 2 (by decide)).trans h_tot_deg_le_hyp_6
  have witt_subspace_eq_lem_2272 : S.polynomial_rings_lt_lem_158 (u 0 + u 3) = N := (hS.1 3 (by decide)).trans h_tot_deg_le_hyp_6
  have hsum : ∀ a c : Fin 4, a ≠ c → S.polynomial_rings_lt_lem_158 (u a + u c) = N := by
    have complex_analytic_eq_lem_314 : S.polynomial_rings_lt_lem_158 (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have h_eq_hyp_8344 : S.polynomial_rings_lt_lem_158 (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have h_eq_hyp_2064 : S.polynomial_rings_lt_lem_158 (u 3 + u 0) = N := by rw [add_comm]; exact witt_subspace_eq_lem_2272
    have h_eq_hyp_8740 : S.polynomial_rings_lt_lem_158 (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination matrix_linear_eq_lem_662, Valuation.map_neg]; exact witt_subspace_eq_lem_2272
    have h_step_hyp_46870 : S.polynomial_rings_lt_lem_158 (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination matrix_linear_eq_lem_662, Valuation.map_neg]; exact s2
    have h_step_hyp_56090 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination matrix_linear_eq_lem_662, Valuation.map_neg]; exact s1
    have h_step_hyp_54454 : S.polynomial_rings_lt_lem_158 (u 2 + u 1) = N := by rw [add_comm]; exact h_eq_hyp_8740
    have h_eq_hyp_3912 : S.polynomial_rings_lt_lem_158 (u 3 + u 1) = N := by rw [add_comm]; exact h_step_hyp_46870
    have f32 : S.polynomial_rings_lt_lem_158 (u 3 + u 2) = N := by rw [add_comm]; exact h_step_hyp_56090
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (h_step_hyp_31388 a) (h_step_hyp_31388 c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, h_finrank_le_hyp_74]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (h_step_hyp_31388 0) (h_step_hyp_31388 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), h_finrank_le_hyp_74] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, norm_le_lem S.polynomial_rings_lt_lem_158 (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ f : Fin 4 → Fin 4, S.polynomial_rings_lt_lem_158 (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.polynomial_rings_lt_lem_158 (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_eq_hyp_2822 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.polynomial_rings_lt_lem_158 (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, artinGaloisDef_26, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold tensor_liouville_eq_lem
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, h_eq_hyp_2822]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = m ^ 7 := hep id Function.injective_id
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u = m ^ 98 := by
    unfold PolynomialRingsNs1248
    rw [dif_neg IsConvexMeasureExistsPred82, max_eq_left (Finset.sup_le fun k _ => matrix_eq_zero_lem_168 k), h_lt_hyp_838, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ f) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ f) := by
    intro f hfi
    unfold polynomial_rings_eq_lem_2
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := matrix_eq_zero_lem_168 k
    unfold det_deriv_eq_lem_6 at h
    rw [h_lt_hyp_838, hnA, map_mul, mvpoly_poly_tot_deg_le_lem_206, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have PolynomialRingsNs244 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have BinaryPolynomial : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have MatrixLinearNs1854 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have h_step_hyp_14074 : ∀ a b c : Fin 4, S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : combinatoricsGraphDef_306 D S.δ0 (u b / u c) (u a / u c) = -combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c) := by
      simp only [combinatoricsGraphDef_306, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have h_mem_hyp_4048 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := combinatorics_graph_le_lem_2844 (w := S.polynomial_rings_lt_lem_158) h_ne_zero_hyp_556
      (combinatorics_graph_le_lem_2932 D S.matrix_linear_eq_lem_1908 hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have matrix_linear_eq_lem_9940 : combinatoricsGraphDef_306 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (combinatoricsGraphDef_306 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c)) + combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [matrix_linear_eq_lem_9940]
    exact Valuation.map_add_le _ hd h
  have hP := combinatorics_graph_ne_lem_40
    (P := fun a b c => S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (u a / u c) (u b / u c)) ≤ m) h_step_hyp_14074 h_mem_hyp_4048 P0 PolynomialRingsNs244 BinaryPolynomial MatrixLinearNs1854
  have core_arithmetic_eq_lem_15176 : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ MatrixLinearExpansionNs D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : IsCombinatoricsGraphLtPred2 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := h_le_hyp_4390 σ _ hIs
    rw [h_eq_hyp_1778] at h
    unfold nu_2 at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [core_arithmetic_eq_lem_15176 0]
    have witt_subspace_eq_lem_2668 : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, mvpoly_poly_tot_deg_le_lem_206] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), witt_subspace_eq_lem_2668, mul_one, ← pow_mul] at h
    have h' : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (core_arithmetic_eq_lem_15176 2) (core_arithmetic_eq_lem_15176 3)
  have h_step_hyp_14278 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have h_le_hyp_8346 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_26 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have h_step_hyp_8706 : ∀ z : F, artinGaloisDef_26 D (-z) = artinGaloisDef_26 D z := fun z => by simp [artinGaloisDef_26, neg_div_neg_eq]
  have h_step_hyp_34420 : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := combinatorics_graph_le_lem_2844 (w := S.polynomial_rings_lt_lem_158) h_ne_zero_hyp_556 (combinatorics_graph_le_lem_1280 D S.matrix_linear_eq_lem_1908 hx hy h_step_hyp_14278.le h_le_hyp_8346.le)
    have hb : S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : combinatoricsGraphDef_306 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (combinatoricsGraphDef_306 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          combinatoricsGraphDef_306 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have log_height_finrank_log_le_lem_8 : size D S.polynomial_rings_lt_lem_158 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [h_step_hyp_8706, h_step_hyp_8706]
    exact max_le h_step_hyp_34420 (max_le h_step_hyp_14278.le h_le_hyp_8346.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ) - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold complexAnalyticDef_2
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.polynomial_rings_lt_lem_158 2 * size D S.polynomial_rings_lt_lem_158 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.polynomial_rings_lt_lem_158 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' log_height_finrank_log_le_lem_8 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [map_mul, hf 0, h_finrank_le_hyp_74]
  have e : complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ) =
      (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ σ) - complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ)) + complexAnalyticDef_2 D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff polynomial_rings_le_of_mvpoly_poly_lem_152

theorem combinatorics_graph_eq_lem_4586 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : WittSubspaceNs8 D w u η)
    (IsConvexMeasureExistsPred82 : ¬ IsCombinatoricsGraphExistsPred20 D w u) (matrix_eq_zero_lem_168 : ∀ k, det_deriv_eq_lem_6 D w δ (u ∘ swap 0 k) ≤ tensor_liouville_eq_lem D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (combinatoricsGraphDef_260 u η m) = PolynomialRingsNs1248 D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_le_lem w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have h_step_hyp_18170 : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = norm_le_lem w u := by
    have h1 : w (u 0 + u 1) = norm_le_lem w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = norm_le_lem w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = norm_le_lem w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = norm_le_lem w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = norm_le_lem w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = norm_le_lem w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l artin_galois_exists_lem_838
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl artin_galois_exists_lem_838
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = norm_le_lem w u → w (u l) = norm_le_lem w u →
      w (artinGaloisDef_26 D (u k / u l)) = w η * norm_le_lem w u := by
    intro k l artin_galois_exists_lem_838 hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l artin_galois_exists_lem_838 hk hl), Valuation.map_mul, h_step_hyp_18170 k l artin_galois_exists_lem_838]
  have h_step_hyp_63034 : ∀ k l : Fin 4, k ≠ l → w (u k) = norm_le_lem w u → w (u l) = norm_le_lem w u →
      pp D w u k l = (w η * norm_le_lem w u) ^ 7 := by
    intro k l artin_galois_exists_lem_838 hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l artin_galois_exists_lem_838 hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have h_eq_hyp_8954 : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, artinGaloisDef_26, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : norm_le_lem w u = w (u i) := hi
  have h_exists_hyp_200 : ∃ j, j ≠ i ∧ w (u j) = norm_le_lem w u := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < norm_le_lem w u := fun j hj =>
      lt_of_le_of_ne (hle j) (coeff_ne_zero_of_val_lem j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < norm_le_lem w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : tensor_liouville_eq_lem D w u = (w η * norm_le_lem w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := h_exists_hyp_200
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : tensor_liouville_eq_lem D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, h_eq_hyp_8954]
        exact zero_le
      by_cases hf : w (u c.1) = norm_le_lem w u ∧ w (u c.2) = norm_le_lem w u
      · rw [hc', h_step_hyp_63034 _ _ h12 hf.1 hf.2]
      · have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w (u c.1) < norm_le_lem w u ∨ w (u c.2) < norm_le_lem w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 polynomial_rings_eq_of_mvpoly_poly_lem_560).ne'
    · rw [← h_step_hyp_63034 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : PolynomialRingsNs1248 D w δ u = tensor_liouville_eq_lem D w u ^ 14 := by
    unfold PolynomialRingsNs1248
    rw [dif_neg IsConvexMeasureExistsPred82, max_eq_left (Finset.sup_le fun k _ => matrix_eq_zero_lem_168 k)]
  rw [hR, hX]
  simp only [combinatoricsGraphDef_260, Valuation.map_mul, Valuation.map_pow, h_step_hyp_18170 0 1 (by decide),
    h_step_hyp_18170 0 2 (by decide), h_step_hyp_18170 0 3 (by decide), h_step_hyp_18170 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem combinatorics_graph_eq_lem_2604 {k l m m' : Fin 4} (artin_galois_exists_lem_838 : k ≠ l) (artin_galois_eq_lem_8704 : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (h_step_hyp_5274 : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [artin_galois_exists_lem_838, artin_galois_eq_lem_8704, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, h_step_hyp_5274]), Finset.card_pair hmm']
  rfl

theorem combinatorics_graph_ne_lem_2 (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem combinatorics_graph_ne_zero_of_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem combinatorics_graph_exists_of_sum_lem_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * norm_le_lem w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := norm_le_lem w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have det_eq_lem_132 : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_13608 : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have h_ne_zero_hyp_1368 : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 0))) (hxA 0))
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y artin_galois_exists_lem_838 hk hy artin_galois_eq_lem_3756 ht
    refine ⟨k, l, artin_galois_exists_lem_838, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, artin_galois_eq_lem_3756⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (mvpoly_poly_tot_deg_le_lem_206 y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' artin_galois_eq_lem_3756 (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have ArtinGaloisNs674 : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l artin_galois_exists_lem_838 hk hl ht
    refine ⟨k, l, artin_galois_exists_lem_838, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 det_eq_lem_132) h_le_hyp_13608
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w h_ne_zero_hyp_1368 hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have artin_galois_exists_lem_838 : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := combinatorics_graph_ne_lem_2 k l artin_galois_exists_lem_838
  have hU := combinatorics_graph_eq_lem_2604 artin_galois_exists_lem_838 h1 h2 h3 h4 h5
  have h_step_hyp_13624 : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [artin_galois_exists_lem_838, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 artin_galois_exists_lem_838 hk' (by decide) (hl ▸ hsA 1) ht
  have core_arithmetic_prop_lem_1342 : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination h_step_hyp_13624, Valuation.map_neg]
  obtain ⟨y, hy, core_arithmetic_eq_lem_9086⟩ := combinatorics_graph_ne_zero_of_sum_lem_2 w u hsum k l artin_galois_exists_lem_838
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab h_val_hyp_264 core_arithmetic_prop_lem_2528
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact core_arithmetic_prop_lem_1342), hxa]
      have core_arithmetic_eq_lem_7230 : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := h_val_hyp_264 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', h_step_hyp_3070⟩ := hmax
      exact ArtinGaloisNs674 0 y' hy'.symm (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 y') h_step_hyp_3070
    · have h_step_hyp_20434 : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have h_step_hyp_14070 : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact h_step_hyp_20434), hk']
      exact C1 k a y hka hk' hy (core_arithmetic_eq_lem_9086 ▸ core_arithmetic_prop_lem_2528) h_step_hyp_14070
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 h_step_hyp_13624 hU h
  · exact R m' m h2 h4 (by linear_combination h_step_hyp_13624) (by rw [hU, Finset.pair_comm]) h

theorem combinatorics_graph_le_lem_506 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η)
    (d : S.Dir) : V (S.w d) u η ≤ tensor_liouville_eq_lem D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have h_step_hyp_31388 : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (norm_iff_lem_90 S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, artin_galois_exists_lem_838, hk, hl, hP⟩ := combinatorics_graph_exists_of_sum_lem_10 (S.w d) u hu.eq hu.ne
  have hom : S.w d (artinGaloisDef_26 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (norm_iff_lem_90 S d (hS2 k l artin_galois_exists_lem_838 (h_step_hyp_31388 k hk) (h_step_hyp_31388 l hl)))
  have hpp : pp D (S.w d) u k l ≤ tensor_liouville_eq_lem D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have h_ne_zero_hyp_1368 : (0 : Γ) < norm_le_lem (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ h_ne_zero_hyp_1368]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          norm_le_lem (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem abs_le_lem_638 {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem combinatorics_graph_le_lem_1386 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem combinatorics_graph_le_lem_2392 {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem combinatorics_graph_eq_lem_6292 {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem combinatorics_graph_eq_lem_1398 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem combinatorics_graph_eq_lem_4282 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem combinatorics_graph_eq_lem_864 {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem combinatorics_graph_le_lem_594 {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem combinatorics_graph_le_lem_2390 {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (h_le_hyp_13008 : z ≤ N)
    (h_norm_lt_hyp_2 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(combinatorics_graph_eq_lem_864 hN hz he).1, (combinatorics_graph_eq_lem_864 hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' h_le_hyp_13008 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left h_norm_lt_hyp_2 _

theorem combinatorics_graph_lt_lem_46 {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (h_eq_hyp_3670 : b ≤ max x a) (h_eq_hyp_7284 : c ≤ max y a)
    (matrix_linear_le_lem_2088 : a ≤ max z d) (h_eq_hyp_6612 : d ≤ max z a) (h_eq_hyp_9768 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := abs_le_lem_638 h_eq_hyp_3670 (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := abs_le_lem_638 h_eq_hyp_7284 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := abs_le_lem_638 h_eq_hyp_6612 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := abs_le_lem_638 t1 hx
  have hD := abs_le_lem_638 matrix_linear_le_lem_2088 hz
  rcases h_eq_hyp_9768 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem combinatorics_graph_le_lem_1142 {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (h_step_hyp_21172 : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (matrix_linear_le_lem_2088 : b ≤ max z c) (matrix_linear_lt_lem_352 : c ≤ max z b)
    (matrix_linear_eq_lem_12402 : z ≤ max b c) (matrix_linear_prop_lem_1706 : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := combinatorics_graph_le_lem_594 (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := abs_le_lem_638 t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := abs_le_lem_638 matrix_linear_le_lem_2088 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := abs_le_lem_638 matrix_linear_lt_lem_352 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := abs_le_lem_638 t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp matrix_linear_eq_lem_12402 with h | h
      · exact (combinatorics_graph_le_lem_2390 hN h_step_hyp_21172 he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (combinatorics_graph_le_lem_2390 hN h_step_hyp_21172 he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp matrix_linear_prop_lem_1706 with h | h
      · refine (combinatorics_graph_le_lem_2390 hN h_step_hyp_21172 he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (combinatorics_graph_le_lem_2390 hN h_step_hyp_21172 he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem combinatorics_graph_le_lem_524 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 b :=
  not_lt.mp fun h' => not_le.mpr (norm_iff_lem_90 S d h') h

theorem combinatorics_graph_lt_lem_340 {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem combinatorics_graph_ne_lem_32 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (matrix_linear_le_lem_662 : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (h_ne_hyp_266 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (h_ne_zero_hyp_410 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have h_sum_mem_hyp_66 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_step_hyp_31906 : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have h_eq_hyp_8098 : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l artin_galois_exists_lem_838
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at artin_galois_exists_lem_838 ⊢)
  all_goals first
    | exact absurd rfl artin_galois_exists_lem_838
    | exact matrix_linear_le_lem_662
    | exact h_ne_hyp_266
    | exact h_ne_zero_hyp_410
    | (rw [h_eq_hyp_8098]; exact h12)
    | (rw [h_step_hyp_31906]; exact h13)
    | (rw [h_sum_mem_hyp_66]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact matrix_linear_le_lem_662)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_ne_hyp_266)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact h_ne_zero_hyp_410)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_eq_hyp_8098]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_step_hyp_31906]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), h_sum_mem_hyp_66]; exact h23)

theorem combinatorics_graph_le_lem_2414 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η)
    (d : S.Dir) (hn : polynomial_rings_eq_lem_2 D (S.w d) u < tensor_liouville_eq_lem D (S.w d) u) (hN : ¬ MatrixLinearExpansionNs D (S.w d) u) :
    V (S.w d) u η ≤ combinatoricsGraphDef_342 D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, val_fld_3972⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_le_hyp_10054 : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ norm_le_lem (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (u i))
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change norm_le_lem S.polynomial_rings_lt_lem_158 u = S.polynomial_rings_lt_lem_158 (u i0) at matrix_linear_eq_zero_lem_1390
  change norm_le_lem (S.w d) u = S.w d (u ideal_zmod_eventually_lem) at hj0
  have hex : S.w d (u 0) = norm_le_lem (S.w d) u ∨ S.w d (u 1) = norm_le_lem (S.w d) u ∨
      S.w d (u 2) = norm_le_lem (S.w d) u ∨ S.w d (u 3) = norm_le_lem (S.w d) u := by
    fin_cases ideal_zmod_eventually_lem
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (coeff_ne_zero_of_val_lem i)
  have h_ne_zero_hyp_106 : norm_le_lem (S.w d) u ≠ 0 := hj0 ▸ hai ideal_zmod_eventually_lem
  have h_ne_zero_hyp_1990 : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := matrix_linear_eq_zero_lem_1390 ▸ (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i0)
  have h_le_hyp_1950 : 0 < norm_le_lem (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_ne_zero_hyp_106) 2
  have h_lt_hyp_496 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u ^ 2 := pow_pos (pos_iff_ne_zero.mpr h_ne_zero_hyp_1990) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have h_step_hyp_47954 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_eq_hyp_7880 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have h_step_hyp_24906 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have h_sum_mem_hyp_66 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h_step_hyp_47954, Valuation.map_neg]
  have h_step_hyp_31906 : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [h_eq_hyp_7880, Valuation.map_neg]
  have h_eq_hyp_8098 : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [h_step_hyp_24906, Valuation.map_neg]
  have core_arithmetic_eq_zero_lem_560 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hS1 1 (by decide)
  have h_step_hyp_34012 : S.polynomial_rings_lt_lem_158 (u 0 + u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hS1 2 (by decide)
  have h_step_hyp_44082 : S.polynomial_rings_lt_lem_158 (u 0 + u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hS1 3 (by decide)
  have h_step_hyp_56090 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h_step_hyp_47954, Valuation.map_neg, core_arithmetic_eq_zero_lem_560]
  have h_step_hyp_46870 : S.polynomial_rings_lt_lem_158 (u 1 + u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h_eq_hyp_7880, Valuation.map_neg, h_step_hyp_34012]
  have h_eq_hyp_8740 : S.polynomial_rings_lt_lem_158 (u 1 + u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [h_step_hyp_24906, Valuation.map_neg, h_step_hyp_44082]
  have h_step_hyp_792 : ∀ (g : F) k, S.polynomial_rings_lt_lem_158 g = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.w d g ≤ S.w d (u k) →
      S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := fun g k hg h =>
    le_antisymm (h_le_hyp_10054 k) (hg ▸ combinatorics_graph_le_lem_524 S d h)
  have h_step_hyp_45114 : ∀ k, S.w d (u k) = norm_le_lem (S.w d) u → S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := fun k h =>
    h_step_hyp_792 (u i0) k matrix_linear_eq_zero_lem_1390.symm (h ▸ hle i0)
  have core_arithmetic_le_lem_6836 : ∀ (g : F) k, S.polynomial_rings_lt_lem_158 (g + u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 g < norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro g k hs hg
    have := S.polynomial_rings_lt_lem_158.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (h_le_hyp_10054 k) (abs_le_lem_638 this hg)
  have hpp : ∀ k l, k ≠ l → S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_le_lem (S.w d) u ^ 2) := by
    intro k l artin_galois_exists_lem_838 hk hl
    have h := norm_iff_lem_90 S d (hS2 k l artin_galois_exists_lem_838 hk hl)
    have hom : S.w d (artinGaloisDef_26 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have h_step_hyp_11708 : ∀ k l, pp D (S.w d) u k l ≤ tensor_liouville_eq_lem D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨linear_recurrence_eq_lem_486, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change tensor_liouville_eq_lem D (S.w d) u = pp D (S.w d) u linear_recurrence_eq_lem_486 l1 at hep
  have h_ne_hyp_430 : linear_recurrence_eq_lem_486 ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486 = 0 := by
      simp [pp, artinGaloisDef_26, div_self (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_486)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have h_step_hyp_32928 : S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_486) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u l1) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    by_contra hc
    have hlt : S.polynomial_rings_lt_lem_158 (u linear_recurrence_eq_lem_486) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ S.polynomial_rings_lt_lem_158 (u l1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (h_le_hyp_10054 linear_recurrence_eq_lem_486) h)
      · exact Or.inr (lt_of_le_of_ne (h_le_hyp_10054 l1) h)
    have h3 := val_fld_3972 linear_recurrence_eq_lem_486 l1 h_ne_hyp_430 hlt
    obtain ⟨⟨linear_recurrence_eq_lem_500, sqrtNormIntegralDef⟩, -, h_lt_hyp_838⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
    change tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u linear_recurrence_eq_lem_500 sqrtNormIntegralDef at h_lt_hyp_838
    rw [h_lt_hyp_838] at h3
    simp only [pp] at h3
    have h4 := norm_iff_lem_90 S d ((div_lt_div_iff_of_pos_right h_lt_hyp_496).mp h3)
    have h5 : pp D (S.w d) u linear_recurrence_eq_lem_486 l1 < pp D (S.w d) u linear_recurrence_eq_lem_500 sqrtNormIntegralDef := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right h_le_hyp_1950).mpr h4
    exact absurd (hep ▸ h_step_hyp_11708 linear_recurrence_eq_lem_500 sqrtNormIntegralDef) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / norm_le_lem (S.w d) u ^ 2) ≤ polynomial_rings_eq_lem_2 D (S.w d) u := by
    unfold polynomial_rings_eq_lem_2
    by_cases hA : S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · by_cases hB : S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, h_sum_mem_hyp_66]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.polynomial_rings_lt_lem_158 (u 2 * u 3) < S.polynomial_rings_lt_lem_158 (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine combinatorics_graph_lt_lem_340 (h_le_hyp_10054 2) (h_le_hyp_10054 3) h_ne_zero_hyp_1990 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (h_le_hyp_10054 2) h)
          · exact Or.inr (lt_of_le_of_ne (h_le_hyp_10054 3) h)
        have h := norm_iff_lem_90 S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.polynomial_rings_lt_lem_158 (u 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (h_le_hyp_10054 0) h
          exact ⟨core_arithmetic_le_lem_6836 _ 2 h_step_hyp_34012 h', core_arithmetic_le_lem_6836 _ 3 h_step_hyp_44082 h'⟩
        · have h' := lt_of_le_of_ne (h_le_hyp_10054 1) h
          exact ⟨core_arithmetic_le_lem_6836 _ 2 h_eq_hyp_8740 h', core_arithmetic_le_lem_6836 _ 3 h_step_hyp_46870 h'⟩
      have hlt : S.polynomial_rings_lt_lem_158 (u 0 * u 1) < S.polynomial_rings_lt_lem_158 (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine combinatorics_graph_lt_lem_340 (h_le_hyp_10054 0) (h_le_hyp_10054 1) h_ne_zero_hyp_1990 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (h_le_hyp_10054 0) h)
        · exact Or.inr (lt_of_le_of_ne (h_le_hyp_10054 1) h)
      have h := norm_iff_lem_90 S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, h_sum_mem_hyp_66]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_le_lem (S.w d) u ^ 2) ≤ M) →
      M ≤ polynomial_rings_eq_lem_2 D (S.w d) u → False := by
    intro M hM h_le_hyp_8008
    have := hM linear_recurrence_eq_lem_486 l1 h_ne_hyp_430
    rw [← hpp linear_recurrence_eq_lem_486 l1 h_ne_hyp_430 h_step_hyp_32928.1 h_step_hyp_32928.2, ← hep] at this
    exact absurd (this.trans h_le_hyp_8008) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    combinatorics_graph_le_lem_1386 _ _ _
  have h_step_hyp_33304 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have h_step_hyp_36766 := tr 0 2
  have h_le_hyp_6700 : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have h_step_hyp_60774 := tr 0 3
  have h_step_hyp_45982 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have h_step_hyp_38412 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [h_sum_mem_hyp_66] at this
  have h_step_hyp_4954 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), h_sum_mem_hyp_66] at this
  have h_step_hyp_7428 : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [h_step_hyp_31906] at this
  have h_step_hyp_12272 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), h_step_hyp_31906] at this
  have h_step_hyp_5238 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [h_eq_hyp_8098] at this
  have h_step_hyp_16090 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), h_eq_hyp_8098] at this
  have h_eq_hyp_9234 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← h_sum_mem_hyp_66]; exact (S.w d).map_add _ _
  have h_step_hyp_26258 : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← h_step_hyp_31906]; exact (S.w d).map_add _ _
  have h_step_hyp_59900 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← h_eq_hyp_8098]; exact (S.w d).map_add _ _
  have coreArithmeticDef_1294 : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have h_step_hyp_56754 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have h_step_hyp_47420 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have h_log_le_hyp_1170 : ∀ k, S.w d (u 0 + u k) ≤ norm_le_lem (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply norm_iff_lem_90 S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0))) h2).trans_le (h_le_hyp_10054 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact combinatorics_graph_le_lem_2392 _ _ _ _
  have log_sum_prod_exists_lem : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact combinatorics_graph_le_lem_2392 _ _ _ _
  have abelian_heights_eq_lem_2914 : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact combinatorics_graph_le_lem_2392 _ _ _ _
  have h_eq_hyp_9768 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := combinatorics_graph_lt_lem_46 (hle 0) hex h_step_hyp_33304 t10 h_le_hyp_6700 h_step_hyp_60774 h_step_hyp_45982 h_eq_hyp_9768
  have h_step_hyp_13832 : S.w d (u 0 + u 2) < norm_le_lem (S.w d) u → S.w d (u 0 + u 1) = norm_le_lem (S.w d) u →
      S.w d (u 0 + u 3) = norm_le_lem (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = norm_le_lem (S.w d) u ∨ S.w d (u 1) = norm_le_lem (S.w d) u ∨
        S.w d (u 3) = norm_le_lem (S.w d) u ∨ S.w d (u 2) = norm_le_lem (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have complex_analytic_ne_zero_lem_6 := combinatorics_graph_le_lem_1142 (e := S.w d η) h_ne_zero_hyp_106 he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz h_step_hyp_36766 h_le_hyp_6700 h_step_hyp_7428 h_step_hyp_12272 h_step_hyp_26258 h_step_hyp_56754
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at complex_analytic_ne_zero_lem_6
    refine hcontra _ (combinatorics_graph_ne_lem_32 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / norm_le_lem (S.w d) u ^ 2) _ ?_ ?_ complex_analytic_ne_zero_lem_6.2.2.1 complex_analytic_ne_zero_lem_6.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact complex_analytic_ne_zero_lem_6.1
    · simp only [h3]; exact complex_analytic_ne_zero_lem_6.2.1
    · rw [h1] at hNN; exact hNN
  have h_step_hyp_59556 : S.w d (u 0 + u 3) < norm_le_lem (S.w d) u → S.w d (u 0 + u 1) = norm_le_lem (S.w d) u →
      S.w d (u 0 + u 2) = norm_le_lem (S.w d) u → False := by
    intro hz h1 h2'
    have complex_analytic_ne_zero_lem_6 := combinatorics_graph_le_lem_1142 (e := S.w d η) h_ne_zero_hyp_106 he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz h_step_hyp_60774 h_step_hyp_45982 h_step_hyp_5238 h_step_hyp_16090 h_step_hyp_59900 h_step_hyp_47420
    refine hcontra _ (combinatorics_graph_ne_lem_32 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / norm_le_lem (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ complex_analytic_ne_zero_lem_6.2.2.1 complex_analytic_ne_zero_lem_6.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact complex_analytic_ne_zero_lem_6.1
    · simp only [h2']; exact complex_analytic_ne_zero_lem_6.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = norm_le_lem (S.w d) u := by
    by_contra h_ne_zero_hyp_740
    have h_step_hyp_44336 := lt_of_le_of_ne (h_log_le_hyp_1170 2) h_ne_zero_hyp_740
    have hX1 : S.w d (u 0 + u 1) = norm_le_lem (S.w d) u := by
      by_contra h_ne_zero_hyp_160
      have h_lt_hyp_548 := lt_of_le_of_ne (h_log_le_hyp_1170 1) h_ne_zero_hyp_160
      have h_eq_hyp_2716 : S.w d (u 0 + u 3) < norm_le_lem (S.w d) u := by
        refine lt_of_le_of_ne (h_log_le_hyp_1170 3) fun h3 => ?_
        have := abelian_heights_eq_lem_2914.trans_lt (max_lt ((ht 1 (by decide)).trans h_lt_hyp_548) (max_lt h_lt_hyp_548 h_step_hyp_44336))
        exact absurd h3 this.ne
      exact hA1 ⟨h_lt_hyp_548, h_step_hyp_44336, h_eq_hyp_2716⟩
    have h_le_hyp_8760 : S.w d (u 0 + u 3) = norm_le_lem (S.w d) u := by
      by_contra h_eq_hyp_6138
      have h_eq_hyp_2716 := lt_of_le_of_ne (h_log_le_hyp_1170 3) h_eq_hyp_6138
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans h_step_hyp_44336) (max_lt h_step_hyp_44336 h_eq_hyp_2716))
      exact absurd hX1 this.ne
    exact h_step_hyp_13832 h_step_hyp_44336 hX1 h_le_hyp_8760
  have h_le_hyp_8760 : S.w d (u 0 + u 3) = norm_le_lem (S.w d) u := by
    by_contra h_eq_hyp_6138
    have h_eq_hyp_2716 := lt_of_le_of_ne (h_log_le_hyp_1170 3) h_eq_hyp_6138
    have hX1 : S.w d (u 0 + u 1) = norm_le_lem (S.w d) u := by
      by_contra h_ne_zero_hyp_160
      have h_lt_hyp_548 := lt_of_le_of_ne (h_log_le_hyp_1170 1) h_ne_zero_hyp_160
      have := log_sum_prod_exists_lem.trans_lt (max_lt ((ht 1 (by decide)).trans h_lt_hyp_548) (max_lt h_lt_hyp_548 h_eq_hyp_2716))
      exact absurd hX2 this.ne
    exact h_step_hyp_59556 h_eq_hyp_2716 hX1 hX2
  have val_fld_1540 : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases h_eq_hyp_9768 with h | h
    · exact min_le_of_left_le (max_le (h_step_hyp_33304.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (h_step_hyp_38412.trans (max_le le_rfl h)) h)
  have h_ne_hyp_250 : ∀ k l, k ≠ l → S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u l) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.w d (u k + u l) = norm_le_lem (S.w d) u → S.w d (u k) = norm_le_lem (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * norm_le_lem (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ tensor_liouville_eq_lem D (S.w d) u := by
    intro k l artin_galois_exists_lem_838 hk hl hs h_le_hyp_13218 h_poly_hyp_12
    calc S.w d η ^ 7 * norm_le_lem (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * norm_le_lem (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right h_poly_hyp_12 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / norm_le_lem (S.w d) u ^ 2) := by
        rw [hs, h_le_hyp_13218, ← mul_div_assoc]
        exact (combinatorics_graph_eq_lem_6292 h_ne_zero_hyp_106 (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l artin_galois_exists_lem_838 hk hl).symm
      _ ≤ tensor_liouville_eq_lem D (S.w d) u := h_step_hyp_11708 k l
  have artin_galois_ne_zero_lem_828 : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have artin_galois_ne_zero_lem_586 : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have h_step_hyp_15774 : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have artin_galois_ne_zero_lem_184 : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), h_eq_hyp_8098]
  have h_step_hyp_36586 : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), h_step_hyp_31906]
  have val_fld_1626 : S.w d η ^ 7 * norm_le_lem (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ tensor_liouville_eq_lem D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp h_eq_hyp_9234 with h' | h'
      · exact h_ne_hyp_250 0 2 (by decide) (h_step_hyp_45114 0 h) (h_step_hyp_792 _ 2 core_arithmetic_eq_zero_lem_560 h') hX2 h h'
      · exact h_ne_hyp_250 0 3 (by decide) (h_step_hyp_45114 0 h) (h_step_hyp_792 _ 3 core_arithmetic_eq_zero_lem_560 h') h_le_hyp_8760 h h'
    · rcases le_max_iff.mp h_eq_hyp_9234 with h' | h'
      · exact h_ne_hyp_250 1 2 (by decide) (h_step_hyp_45114 1 h) (h_step_hyp_792 _ 2 core_arithmetic_eq_zero_lem_560 h') (h_eq_hyp_8098.trans h_le_hyp_8760) h h'
      · exact h_ne_hyp_250 1 3 (by decide) (h_step_hyp_45114 1 h) (h_step_hyp_792 _ 3 core_arithmetic_eq_zero_lem_560 h') (h_step_hyp_31906.trans hX2) h h'
    · rcases le_max_iff.mp coreArithmeticDef_1294 with h' | h'
      · exact h_ne_hyp_250 2 0 (by decide) (h_step_hyp_45114 2 h) (h_step_hyp_792 _ 0 core_arithmetic_eq_zero_lem_560 h') (artin_galois_ne_zero_lem_586.trans hX2) h h'
      · exact h_ne_hyp_250 2 1 (by decide) (h_step_hyp_45114 2 h) (h_step_hyp_792 _ 1 core_arithmetic_eq_zero_lem_560 h') (artin_galois_ne_zero_lem_184.trans h_le_hyp_8760) h h'
    · rcases le_max_iff.mp coreArithmeticDef_1294 with h' | h'
      · exact h_ne_hyp_250 3 0 (by decide) (h_step_hyp_45114 3 h) (h_step_hyp_792 _ 0 core_arithmetic_eq_zero_lem_560 h') (h_step_hyp_15774.trans h_le_hyp_8760) h h'
      · exact h_ne_hyp_250 3 1 (by decide) (h_step_hyp_45114 3 h) (h_step_hyp_792 _ 1 core_arithmetic_eq_zero_lem_560 h') (h_step_hyp_36586.trans hX2) h h'
  have h_ne_zero_hyp_1014 := hX 1 (by decide)
  have h_lt_hyp_1046 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr h_ne_zero_hyp_106)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u ≤ S.w d (u 0 + u 1) / norm_le_lem (S.w d) u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    exact div_le_div₀ zero_le val_fld_1540 (pos_iff_ne_zero.mpr h_ne_zero_hyp_106) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * norm_le_lem (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, h_le_hyp_8760, max_self, max_eq_right (h_log_le_hyp_1170 1)]
    exact combinatorics_graph_eq_lem_1398 h_ne_zero_hyp_106 h_ne_zero_hyp_1014 he
  have IsConvexMeasureExistsPred82 : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * norm_le_lem (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / norm_le_lem (S.w d) u) ^ 7 * tensor_liouville_eq_lem D (S.w d) u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u ^ 5 := by
    rw [← combinatorics_graph_eq_lem_4282 h_ne_zero_hyp_106 h_ne_zero_hyp_1014 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' val_fld_1626 2) _)
      (pow_pos h_lt_hyp_1046 5) (pow_le_pow_left' mvpoly_poly_supp_mem_lem_114 5)
  unfold combinatoricsGraphDef_342
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' IsConvexMeasureExistsPred82 7

theorem combinatorics_graph_ne_zero_lem_222 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem combinatorics_graph_lt_lem_434 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (combinatorics_graph_ne_zero_lem_222 hd h1)

theorem combinatorics_graph_ne_zero_lem_426 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem combinatorics_graph_le_lem_1490 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem combinatorics_graph_le_lem_370 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : matrixLinearDef_900 (S.w d a) ≤ matrixLinearDef_900 (S.w d b) := by
    rcases (val_iff_lem (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [val_iff_lem (by simpa using ha) (by simpa using hb), S.prop_fld_810, S.prop_fld_810]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem combinatorics_graph_eq_lem_628 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (polynomial_rings_lt_lem_158 W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → polynomial_rings_lt_lem_158 a ≤ polynomial_rings_lt_lem_158 b) (η : F) (hS : WittSubspaceNs8 D polynomial_rings_lt_lem_158 u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, polynomial_rings_lt_lem_158 (u k) = norm_le_lem polynomial_rings_lt_lem_158 u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, polynomial_rings_lt_lem_158 (u k) ≤ norm_le_lem polynomial_rings_lt_lem_158 u := fun k =>
    Finset.le_sup (f := fun i => polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ k)
  have hs1 : polynomial_rings_lt_lem_158 (u 0 + u 1) = norm_le_lem polynomial_rings_lt_lem_158 u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : polynomial_rings_lt_lem_158 (u 1) = norm_le_lem polynomial_rings_lt_lem_158 u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have linear_recurrence_eq_lem_228 : polynomial_rings_lt_lem_158 (u 3) = norm_le_lem polynomial_rings_lt_lem_158 u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have linear_recurrence_eq_lem_96 : polynomial_rings_lt_lem_158 (u 0) = norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : polynomial_rings_lt_lem_158 (u 2) = norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [← linear_recurrence_eq_lem_228]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact linear_recurrence_eq_lem_96
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact linear_recurrence_eq_lem_228

theorem combinatorics_graph_lt_lem_14 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem combinatorics_graph_le_lem_1230 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem combinatorics_graph_le_lem_2724 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (combinatorics_graph_ne_zero_lem_222 hc h')

theorem combinatorics_graph_exists_lem_130 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact combinatorics_graph_lt_lem_434 h h.le (zero_le.trans_lt h).ne'

theorem combinatorics_graph_exists_lem_472 {F : Type} [Field F] (polynomial_rings_lt_lem_158 W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : polynomial_rings_lt_lem_158 a ≤ L) (hb : polynomial_rings_lt_lem_158 b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ polynomial_rings_lt_lem_158 z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem combinatorics_graph_eq_lem_3436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_lt_lem_548 {F : Type} [Field F] (polynomial_rings_lt_lem_158 : Valuation F Γ) (h2 : polynomial_rings_lt_lem_158 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : polynomial_rings_lt_lem_158 a ≤ polynomial_rings_lt_lem_158 2 * L) : polynomial_rings_lt_lem_158 a < L :=
  ha.trans_lt (by simpa using combinatorics_graph_ne_zero_lem_222 hL h2)

theorem combinatorics_graph_lt_lem_522 {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine combinatorics_graph_ne_zero_lem_426 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact combinatorics_graph_ne_zero_lem_222 (by simpa using hc) h

theorem combinatorics_graph_lt_lem_710 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (coeff_ne_zero_of_val_lem : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (artinGaloisDef_26 D (u k / u l)) = W η * W (u k + u l))
    (core_arithmetic_eq_lem_15176 : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : polynomial_rings_eq_lem_2 D W u < tensor_liouville_eq_lem D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have h_le_hyp_13608 : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have h_step_hyp_18170 : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact h_le_hyp_13608
    | 3, 0 => rw [add_comm]; exact h_le_hyp_13608
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_le_hyp_13608
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact h_le_hyp_13608
  have h_step_hyp_890 : ∀ i j : Fin 4, W (artinGaloisDef_26 D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (coeff_ne_zero_of_val_lem i)]
      simp [artinGaloisDef_26]
    · rw [hom i j hij]
      exact mul_le_mul_right (h_step_hyp_18170 i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (norm_le_lem W u ^ 2), div_eq_mul_inv _ (norm_le_lem W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, core_arithmetic_eq_lem_15176 i, core_arithmetic_eq_lem_15176 j, core_arithmetic_eq_lem_15176 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (h_step_hyp_890 i j) 7) _
  have hle : tensor_liouville_eq_lem D W u ≤ polynomial_rings_eq_lem_2 D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem combinatorics_graph_prop_lem_930 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (polynomial_rings_lt_lem_158 W : Valuation F Γ) (δ q : F → F) (η : F)
    (mvpoly_poly_ideal_exists_lem_42 : ∀ a b, polynomial_rings_lt_lem_158 a < polynomial_rings_lt_lem_158 b → W a < W b) (hdn : ∀ a b, W a ≤ W b → polynomial_rings_lt_lem_158 a ≤ polynomial_rings_lt_lem_158 b)
    (h2 : polynomial_rings_lt_lem_158 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) (hS : WittSubspaceNs8 D polynomial_rings_lt_lem_158 u η)
    (h_step_hyp_31388 : ∀ k, polynomial_rings_lt_lem_158 (u k) = norm_le_lem polynomial_rings_lt_lem_158 u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : MatrixLinearExpansionNs D W u) (hH : polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D δ q u) < polynomial_rings_lt_lem_158 (η * u 0) ^ 2)
    (hA : ConvexMeasureNs14 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (h_step_hyp_28838 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (sum_eq_lem_32 D δ q (-1) h - artinGaloisDef_26 D h ^ 2) ≤ W 2 * W (artinGaloisDef_26 D h) ^ 2 ∧
      W (sum_eq_lem_32 D δ q h h - artinGaloisDef_26 D h ^ 2) ≤ W 2 * W (artinGaloisDef_26 D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * sum_eq_lem_32 D δ q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q g h -
          h * artinGaloisDef_26 D g * (artinGaloisDef_26 D h - artinGaloisDef_26 D g)) ≤
        W 2 * max (W (combinatoricsGraphDef_306 D δ g (1 + h))) (W (artinGaloisDef_26 D g)) * W (artinGaloisDef_26 D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (combinatoricsGraphDef_558 D δ u) ^ 2 * W (u 1 * u 3) := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := coeff_ne_zero_of_val_lem 0
  have hu1 := coeff_ne_zero_of_val_lem 1
  have hu2 := coeff_ne_zero_of_val_lem 2
  have hu3 := coeff_ne_zero_of_val_lem 3
  have core_arithmetic_le_lem_1142 : norm_le_lem polynomial_rings_lt_lem_158 u ≠ 0 := by rw [← h_step_hyp_31388 0]; simpa using hu0
  have h_step_hyp_7078 : polynomial_rings_lt_lem_158 (u 0 + u 1) = norm_le_lem polynomial_rings_lt_lem_158 u := hS.1 1 (by decide)
  have h_step_hyp_60180 : polynomial_rings_lt_lem_158 (u 0 + u 2) = norm_le_lem polynomial_rings_lt_lem_158 u := hS.1 2 (by decide)
  have h_step_hyp_56672 : polynomial_rings_lt_lem_158 (u 1 + u 3) = norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, h_step_hyp_60180]
  have h_step_hyp_59800 : polynomial_rings_lt_lem_158 (u 2 + u 3) = norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, h_step_hyp_7078]
  have h_coeff_eq_hyp_48 : ∀ k l, k ≠ l → polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u l) - η * (u k + u l)) < polynomial_rings_lt_lem_158 (η * (u k + u l)) :=
    fun k l artin_galois_exists_lem_838 => hS.2.1 k l artin_galois_exists_lem_838 (h_step_hyp_31388 k) (h_step_hyp_31388 l)
  have hη : η ≠ 0 := by
    intro h
    have := h_coeff_eq_hyp_48 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have abs_exists_lem_488 : polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u ≠ 0 := mul_ne_zero (by simpa using hη) core_arithmetic_le_lem_1142
  have hom : ∀ k l, k ≠ l → W (artinGaloisDef_26 D (u k / u l)) = W η * W (u k + u l) := fun k l artin_galois_exists_lem_838 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (mvpoly_poly_ideal_exists_lem_42 _ _ (h_coeff_eq_hyp_48 k l artin_galois_exists_lem_838))
  have tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 : ∀ k l, k ≠ l → polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u k / u l)) = polynomial_rings_lt_lem_158 η * polynomial_rings_lt_lem_158 (u k + u l) := fun k l artin_galois_exists_lem_838 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (h_coeff_eq_hyp_48 k l artin_galois_exists_lem_838)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have h_le_hyp_6554 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have matrix_linear_eq_lem_7092 : artinGaloisDef_26 D (1 + b) = artinGaloisDef_26 D (u 2 / u 3) := by rw [hB, neg_div, combinatorics_graph_eq_lem_3436]
  have h_step_hyp_52604 : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_step_hyp_35784 : artinGaloisDef_26 D b = -(artinGaloisDef_26 D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold artinGaloisDef_26
    rw [h_step_hyp_52604, hb]
    field_simp
    try ring
  have h_step_hyp_31906 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D U - η * (u 1 + u 3)) < polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    have := h_coeff_eq_hyp_48 1 3 (by decide); rwa [map_mul, h_step_hyp_56672, ← hU] at this
  have h_sum_mem_hyp_66 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u 2 / u 3) - η * (u 2 + u 3)) < polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    have := h_coeff_eq_hyp_48 2 3 (by decide); rwa [map_mul, h_step_hyp_59800] at this
  have h_step_hyp_26530 : artinGaloisDef_26 D b - η * u 2 =
      -(artinGaloisDef_26 D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [h_step_hyp_35784, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have artin_galois_le_lem_2990 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D b - η * u 2) < polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [h_step_hyp_26530, map_div₀, map_mul, Valuation.map_neg, h_step_hyp_31388 2, h_step_hyp_7078, mul_div_cancel_right₀ _ core_arithmetic_le_lem_1142]
    exact h_sum_mem_hyp_66
  have h_step_hyp_10736 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D b - artinGaloisDef_26 D U - η * u 0) < polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    have e : artinGaloisDef_26 D b - artinGaloisDef_26 D U - η * u 0 =
        (artinGaloisDef_26 D b - η * u 2) - (artinGaloisDef_26 D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (combinatorics_graph_lt_lem_14 _ artin_galois_le_lem_2990 h_step_hyp_31906) ?_
    apply combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 abs_exists_lem_488
    rw [map_mul, map_mul, h_step_hyp_31388 2]
  have h_step_hyp_22736 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D U) = polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by rw [hU, tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 1 3 (by decide), h_step_hyp_56672]
  have h_step_hyp_6008 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (1 + b)) = polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    rw [matrix_linear_eq_lem_7092, tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 2 3 (by decide), h_step_hyp_59800]
  have h_step_hyp_4950 : W (artinGaloisDef_26 D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have h_step_hyp_50056 : W (artinGaloisDef_26 D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [matrix_linear_eq_lem_7092, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have h_step_hyp_25038 : W (artinGaloisDef_26 D b) = W (η * u 3) := by
    have : W (artinGaloisDef_26 D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (mvpoly_poly_ideal_exists_lem_42 _ _ (by rwa [map_mul, h_step_hyp_31388 2]))
    rw [this, map_mul, map_mul, e2]
  have IsDetExistsPred28 : W (artinGaloisDef_26 D b - artinGaloisDef_26 D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (mvpoly_poly_ideal_exists_lem_42 _ _ (by rwa [map_mul, h_step_hyp_31388 0]))
  have CoreArithmeticNs3368 : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have h_le_hyp_10324 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact combinatorics_graph_le_lem_1230 (by simpa using hu3) hN.2.2.le
  have h_step_hyp_30706 : polynomial_rings_lt_lem_158 (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, h_step_hyp_31388 2, h_step_hyp_31388 3, div_self core_arithmetic_le_lem_1142]
  have h_step_hyp_23692 : polynomial_rings_lt_lem_158 b = 1 := by rw [hb, map_div₀, h_step_hyp_7078, h_step_hyp_31388 3, div_self core_arithmetic_le_lem_1142]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    mvpoly_poly_ideal_exists_lem_42 _ _ (by rw [h_step_hyp_7078]; exact combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 core_arithmetic_le_lem_1142 (by rw [map_mul, h_step_hyp_31388 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact combinatorics_graph_ne_zero_lem_222 (by simpa using hu3) hN.2.1
    · have core_arithmetic_eq_lem_15176 : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := combinatorics_graph_lt_lem_710 D u W η coeff_ne_zero_of_val_lem hsum hom core_arithmetic_eq_lem_15176 h2u hN.1
      rw [← h]
      exact combinatorics_graph_ne_zero_lem_222 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact combinatorics_graph_lt_lem_434 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have polynomial_rings_le_lem_24 : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact combinatorics_graph_lt_lem_434 hN.2.1 polynomial_rings_le_lem_24 (by simpa using hu3)
    · have core_arithmetic_eq_lem_1284 : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact combinatorics_graph_lt_lem_434 hN.2.2 core_arithmetic_eq_lem_1284 (by simpa using hu1)
  have h_mvpoly_poly_eq_hyp_2 : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have h_step_hyp_52114 : W (b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) = W M' := by
    rw [hM']; simp only [map_mul, h_step_hyp_4950, IsDetExistsPred28]
  have h_step_hyp_12950 : polynomial_rings_lt_lem_158 M' = (polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u) ^ 2 := by
    rw [hM']; simp only [map_mul, h_step_hyp_23692, h_step_hyp_56672, h_step_hyp_31388 0, one_mul, sq]
  have h_step_hyp_61344 : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_step_hyp_10136 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have h_step_hyp_59198 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [h_step_hyp_61344]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have norm_le_lem_26 : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact combinatorics_graph_le_lem_1230 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → polynomial_rings_lt_lem_158 (q g / g ^ 2 * y) ≤ polynomial_rings_lt_lem_158 y := fun g y hg => by
    rw [map_mul]
    have h1 : polynomial_rings_lt_lem_158 (q g) ≤ polynomial_rings_lt_lem_158 (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : polynomial_rings_lt_lem_158 (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact combinatorics_graph_le_lem_1230 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have MatrixLinearNs352 : W ((1 + b) ^ 2 * artinGaloisDef_26 D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * artinGaloisDef_26 D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, CoreArithmeticNs3368, h_step_hyp_50056, one_pow, one_mul]
    rw [e]
    refine combinatorics_graph_lt_lem_522 W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) h_step_hyp_61344 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have MatrixLinearNs2380 : W (b ^ 2 * (q U / U ^ 2 * artinGaloisDef_26 D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * artinGaloisDef_26 D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (artinGaloisDef_26 D b), h_step_hyp_25038,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U h_le_hyp_6554) _).trans_eq (one_mul _)) _
    refine e.trans_lt (combinatorics_graph_lt_lem_522 W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ h_step_hyp_61344 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have MatrixLinearNs1292 : W (b ^ 2 * (q b / b ^ 2 * artinGaloisDef_26 D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * artinGaloisDef_26 D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (artinGaloisDef_26 D U), h_step_hyp_4950,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b polynomial_rings_eq_lem_496) _).trans_eq (one_mul _)) _
    refine e.trans_lt (combinatorics_graph_lt_lem_522 W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ h_step_hyp_10136 norm_le_lem_26 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have CoreArithmeticNs2858 : W (b ^ 2 * (artinGaloisDef_26 D U * artinGaloisDef_26 D b)) < W M' := by
    have e : W (b ^ 2 * (artinGaloisDef_26 D U * artinGaloisDef_26 D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (artinGaloisDef_26 D U), h_step_hyp_4950, h_step_hyp_25038, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine combinatorics_graph_lt_lem_522 W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ h_step_hyp_59198 norm_le_lem_26 h_mvpoly_poly_eq_hyp_2
    rw [hb]; field_simp; try ring
  have h_lt_hyp_1960 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-1 * U) (1 + b) := by
    unfold complexAnalyticDef_2; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨CoreArithmeticNs3744, h_step_hyp_33408⟩ : ∃ E, E = sum_eq_lem_32 D δ q (-1 * U) (1 + b) - sum_eq_lem_32 D δ q (-1) (1 + b) -
      sum_eq_lem_32 D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, h_step_hyp_58780⟩ : ∃ E, E = sum_eq_lem_32 D δ q (-1) (1 + b) - artinGaloisDef_26 D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs2568, h_step_hyp_32624⟩ : ∃ E, E = (1 + b) ^ 2 * sum_eq_lem_32 D δ q U (1 + b) - b ^ 2 * sum_eq_lem_32 D δ q U b -
      b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := h_step_hyp_28838 (-1) (1 + b) U (by norm_num) hB0 h_le_hyp_6554
  obtain ⟨-, -, -, combinatoricsGraphDef_634⟩ := h_step_hyp_28838 U b U h_le_hyp_6554 polynomial_rings_eq_lem_496 h_le_hyp_6554
  have h_step_hyp_322 := combinatoricsGraphDef_634 h_le_hyp_10324 CoreArithmeticNs3368
  rw [← h_step_hyp_33408] at c1
  rw [← h_step_hyp_58780] at c2
  rw [← h_step_hyp_32624] at h_step_hyp_322
  simp only [size] at c1
  have prop_fld_1244 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have h_step_hyp_46482 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, prop_fld_1244, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : combinatoricsGraphDef_306 D δ (-1) (1 + b) * 2 = -δ (-1) * artinGaloisDef_26 D (1 + b) := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have h_step_hyp_48636 : W (combinatoricsGraphDef_306 D δ (-1) (1 + b)) ≤ W (artinGaloisDef_26 D (1 + b)) := by
    refine combinatorics_graph_le_lem_2724 (c := W 2) (by simpa using h_le_hyp_11598) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (artinGaloisDef_26 D (1 + b)))]
    exact mul_le_mul_left h_step_hyp_46482 _
  have h_step_hyp_3750 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (-1)) = 0 := by simp [artinGaloisDef_26]
  have val_fld_2826 : ∀ L', polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u ≤ L' → polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ≤ L' → polynomial_rings_lt_lem_158 CoreArithmeticNs3744 ≤ polynomial_rings_lt_lem_158 2 * L' ^ 2 := by
    intro L' hL hj
    have h_abs_le_hyp_60 : polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (1 + b)) ≤ L' := h_step_hyp_6008.le.trans hL
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_eq_lem_13028, h_step_hyp_3250⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W (artinGaloisDef_26 D (-1)) (artinGaloisDef_26 D (1 + b))
      (by rw [h_step_hyp_3750]; exact zero_le) h_abs_le_hyp_60
    obtain ⟨matrix_linear_ne_zero_lem_38, hz2, h_log_hyp_204⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W (combinatoricsGraphDef_306 D δ (-1) (1 + b)) matrix_linear_mem_lem_1776
      ((hdn _ _ h_step_hyp_48636).trans h_abs_le_hyp_60) h_step_hyp_3250
    obtain ⟨matrix_linear_mem_lem_616, hz3, h_step_hyp_17838⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W (artinGaloisDef_26 D U) (artinGaloisDef_26 D (1 + b))
      (h_step_hyp_22736.le.trans hL) h_abs_le_hyp_60
    obtain ⟨polynomialRingsDef_754, h_step_hyp_11988, h_step_hyp_47774⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W (combinatoricsGraphDef_306 D δ U (1 + b)) matrix_linear_mem_lem_616 hj h_step_hyp_17838
    obtain ⟨h_step_hyp_15942, h_step_hyp_5322, h_step_hyp_10626⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W matrix_linear_ne_zero_lem_38 polynomialRingsDef_754 h_log_hyp_204 h_step_hyp_47774
    rw [← matrix_linear_eq_lem_13028, ← hz2, ← hz3, ← h_step_hyp_11988, ← h_step_hyp_5322] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * h_step_hyp_15942 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' h_step_hyp_10626 2) _)
  have val_fld_1674 : polynomial_rings_lt_lem_158 E2 ≤ polynomial_rings_lt_lem_158 2 * (polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * artinGaloisDef_26 D (1 + b) ^ 2))
    rwa [map_mul, map_pow, h_step_hyp_6008] at this
  have val_fld_2596 : ∀ L', polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u ≤ L' → polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ≤ L' →
      polynomial_rings_lt_lem_158 CoreArithmeticNs2568 ≤ polynomial_rings_lt_lem_158 2 * L' * (polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u) := by
    intro L' hL hj
    obtain ⟨h_norm_hyp_106, h_riemann_zeta_ne_zero_hyp, h_step_hyp_6480⟩ := combinatorics_graph_exists_lem_472 polynomial_rings_lt_lem_158 W (combinatoricsGraphDef_306 D δ U (1 + b)) (artinGaloisDef_26 D U) hj
      (h_step_hyp_22736.le.trans hL)
    rw [← h_riemann_zeta_ne_zero_hyp] at h_step_hyp_322
    have := hdn _ _ (h_step_hyp_322.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * h_norm_hyp_106 * artinGaloisDef_26 D U))
    rw [map_mul, map_mul, h_step_hyp_22736] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right h_step_hyp_6480 _) _)
  have h_ne_zero_hyp_280 : polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D δ q u) < (polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u) ^ 2 := by
    have := hH; rwa [map_mul, h_step_hyp_31388 0] at this
  have h_lt_hyp_4 : polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ≤ polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (polynomial_rings_lt_lem_158 η * norm_le_lem polynomial_rings_lt_lem_158 u) ^ 2 < polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ^ 2 := combinatorics_graph_exists_lem_130 hc
    have e : combinatoricsGraphDef_306 D δ U (1 + b) ^ 2 = complexAnalyticDef_2 D δ q u - CoreArithmeticNs3744 - artinGaloisDef_26 D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * artinGaloisDef_26 D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * artinGaloisDef_26 D U ^ 2 +
          artinGaloisDef_26 D U * artinGaloisDef_26 D (1 + b)) := by
      rw [h_step_hyp_33408, h_step_hyp_58780, h_lt_hyp_1960]; unfold sum_eq_lem_32; ring
    have hlt : polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b) ^ 2) < polynomial_rings_lt_lem_158 (combinatoricsGraphDef_306 D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine combinatorics_graph_lt_lem_14 _ (combinatorics_graph_lt_lem_14 _ (combinatorics_graph_lt_lem_14 _
        (combinatorics_graph_lt_lem_14 _ (h_ne_zero_hyp_280.trans hsq) ?_) ?_) ?_) ?_
      · exact combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 (pow_ne_zero 2 hj0) (val_fld_2826 _ hc.le le_rfl)
      · rw [map_pow, h_step_hyp_6008]; exact hsq
      · exact (combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 (pow_ne_zero 2 abs_exists_lem_488) val_fld_1674).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ h_le_hyp_6554).trans (le_of_eq (by rw [map_pow, h_step_hyp_6008]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, h_step_hyp_22736]))
        · exact le_of_eq (by rw [map_mul, h_step_hyp_22736, h_step_hyp_6008, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have coreArithmeticDef_2274 : b ^ 2 * combinatoricsGraphDef_306 D δ U b ^ 2 = -(b * artinGaloisDef_26 D U * (artinGaloisDef_26 D b - artinGaloisDef_26 D U)) +
      ((1 + b) ^ 2 * complexAnalyticDef_2 D δ q u - (1 + b) ^ 2 * CoreArithmeticNs3744 - (1 + b) ^ 2 * artinGaloisDef_26 D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - CoreArithmeticNs2568 - b ^ 2 * (q U / U ^ 2 * artinGaloisDef_26 D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * artinGaloisDef_26 D U ^ 2) - b ^ 2 * (artinGaloisDef_26 D U * artinGaloisDef_26 D b)) := by
    rw [h_step_hyp_33408, h_step_hyp_58780, h_step_hyp_32624, h_lt_hyp_1960]; unfold sum_eq_lem_32; ring
  have h_step_hyp_45032 : ∀ x, polynomial_rings_lt_lem_158 ((1 + b) ^ 2 * x) = polynomial_rings_lt_lem_158 x := fun x => by
    rw [map_mul, map_pow, h_step_hyp_30706, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * complexAnalyticDef_2 D δ q u) < W M' :=
    mvpoly_poly_ideal_exists_lem_42 _ _ (by rw [h_step_hyp_45032, h_step_hyp_12950]; exact h_ne_zero_hyp_280)
  have PolynomialRingsNs736 : W ((1 + b) ^ 2 * CoreArithmeticNs3744) < W M' := by
    refine mvpoly_poly_ideal_exists_lem_42 _ _ ?_
    rw [h_step_hyp_45032, h_step_hyp_12950]
    exact combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 (pow_ne_zero 2 abs_exists_lem_488) (val_fld_2826 _ le_rfl h_lt_hyp_4)
  have PolynomialRingsNs1402 : W ((1 + b) ^ 2 * E2) < W M' :=
    mvpoly_poly_ideal_exists_lem_42 _ _ (by rw [h_step_hyp_45032, h_step_hyp_12950]; exact combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 (pow_ne_zero 2 abs_exists_lem_488) val_fld_1674)
  have T5 : W CoreArithmeticNs2568 < W M' :=
    mvpoly_poly_ideal_exists_lem_42 _ _ (by
      rw [h_step_hyp_12950]
      exact combinatorics_graph_lt_lem_548 polynomial_rings_lt_lem_158 h2 (pow_ne_zero 2 abs_exists_lem_488)
        ((val_fld_2596 _ le_rfl h_lt_hyp_4).trans_eq (by rw [mul_assoc, sq])))
  have hR := combinatorics_graph_lt_lem_14 W (combinatorics_graph_lt_lem_14 W (combinatorics_graph_lt_lem_14 W
    (combinatorics_graph_lt_lem_14 W (combinatorics_graph_lt_lem_14 W (combinatorics_graph_lt_lem_14 W
      (combinatorics_graph_lt_lem_14 W T1 PolynomialRingsNs736) MatrixLinearNs352) PolynomialRingsNs1402) T5) MatrixLinearNs2380) MatrixLinearNs1292) CoreArithmeticNs2858
  have h_le_hyp_8676 : W (b ^ 2 * combinatoricsGraphDef_306 D δ U b ^ 2) = W M' := by
    rw [coreArithmeticDef_2274, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, h_step_hyp_52114]
    rwa [Valuation.map_neg, h_step_hyp_52114]
  have h_inj_hyp_84 : combinatoricsGraphDef_558 D δ u = (u 0 + u 1) * combinatoricsGraphDef_306 D δ U b / (u 1 * u 3) := by
    unfold combinatoricsGraphDef_558; rw [← hU, ← hb]
  have e1 : combinatoricsGraphDef_558 D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * combinatoricsGraphDef_306 D δ U b ^ 2 * u 3 := by
    rw [h_inj_hyp_84, hb]; field_simp; try ring
  have h_finrank_eq_hyp_16 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [h_step_hyp_61344]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (combinatoricsGraphDef_558 D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply combinatorics_graph_le_lem_1490 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (combinatoricsGraphDef_558 D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * combinatoricsGraphDef_306 D δ U b ^ 2) (u 3), h_le_hyp_8676, ← map_mul W M' (u 3), h_finrank_eq_hyp_16,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (combinatoricsGraphDef_558 D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem combinatorics_graph_le_lem_2756 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (η : F)
    (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs D S q u η) (d : S.Dir) (hN : MatrixLinearExpansionNs D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (combinatoricsGraphDef_558 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 b := fun a b h => combinatorics_graph_le_lem_370 S d h
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a b, S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 b → S.w d a < S.w d b := fun a b h => norm_iff_lem_90 S d h
  obtain ⟨h_step_hyp_31388, e0, e2⟩ := combinatorics_graph_eq_lem_628 D u hu S.polynomial_rings_lt_lem_158 (S.w d) hdn η hS hN.2.1 hN.2.2
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_31388 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact combinatorics_graph_prop_lem_930 D u hu S.polynomial_rings_lt_lem_158 (S.w d) (S.δ d) (q d) η mvpoly_poly_ideal_exists_lem_42 hdn (by simpa using S.small)
    h_le_hyp_11598 hS h_step_hyp_31388 e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d))

theorem combinatorics_graph_prop_lem_1608 {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 core_arithmetic_le_lem_5916 m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + core_arithmetic_le_lem_5916) (hM1 : x1 ≤ M) (hM3 : core_arithmetic_le_lem_5916 ≤ M)
    (h_ne_zero_hyp_806 : M = x1 ∨ M = core_arithmetic_le_lem_5916) (hbc : b + c = a2 + a3) (h_step_hyp_61688 : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + core_arithmetic_le_lem_5916))
    (matrix_linear_le_lem_662 : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : core_arithmetic_le_lem_5916 + core_arithmetic_le_lem_5916 + 7 • (e + a1) - 2 • M ≤ P)
    (h_ne_hyp_266 : x1 + core_arithmetic_le_lem_5916 + 7 • (e + a2) - 2 • M ≤ P) (h_ne_zero_hyp_410 : x1 + core_arithmetic_le_lem_5916 + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + core_arithmetic_le_lem_5916 + core_arithmetic_le_lem_5916 + 7 • J + 3 • M) := by
  have hP : x1 + core_arithmetic_le_lem_5916 + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases h_ne_zero_hyp_806 with rfl | rfl
      · refine le_trans ?_ matrix_linear_le_lem_662
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact h_ne_hyp_266
    · exact h_ne_zero_hyp_410
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + core_arithmetic_le_lem_5916 + core_arithmetic_le_lem_5916 + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + core_arithmetic_le_lem_5916 + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + core_arithmetic_le_lem_5916) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + core_arithmetic_le_lem_5916)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 h_step_hyp_61688) _)

theorem combinatorics_graph_eq_lem_392 {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem combinatorics_graph_prop_lem_620 (e x1 core_arithmetic_le_lem_5916 a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : core_arithmetic_le_lem_5916 ≠ 0)
    (polynomial_rings_lt_lem_106 : a1 ≠ 0) (matrix_linear_eq_lem_2406 : a2 ≠ 0) (polynomial_rings_eq_lem_5864 : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * core_arithmetic_le_lem_5916))
    (matrix_linear_le_lem_662 : x1 * x1 * (e * a1) ^ 7 / max x1 core_arithmetic_le_lem_5916 ^ 2 ≤ P)
    (h23 : core_arithmetic_le_lem_5916 * core_arithmetic_le_lem_5916 * (e * a1) ^ 7 / max x1 core_arithmetic_le_lem_5916 ^ 2 ≤ P)
    (h_ne_hyp_266 : x1 * core_arithmetic_le_lem_5916 * (e * a2) ^ 7 / max x1 core_arithmetic_le_lem_5916 ^ 2 ≤ P)
    (h_ne_zero_hyp_410 : x1 * core_arithmetic_le_lem_5916 * (e * a3) ^ 7 / max x1 core_arithmetic_le_lem_5916 ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 core_arithmetic_le_lem_5916 / max x1 core_arithmetic_le_lem_5916 * P) ^ 6 * (x1 * x1 * core_arithmetic_le_lem_5916 * core_arithmetic_le_lem_5916 * J ^ 7 * max x1 core_arithmetic_le_lem_5916 ^ 3) ^ 8 := by
  have polynomial_rings_eq_lem_496 : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 core_arithmetic_le_lem_5916 ≠ 0 := by rcases min_choice x1 core_arithmetic_le_lem_5916 with h | h <;> rw [h] <;> assumption
  have prop_fld_1538 : max x1 core_arithmetic_le_lem_5916 ≠ 0 := by rcases max_choice x1 core_arithmetic_le_lem_5916 with h | h <;> rw [h] <;> assumption
  have h_ne_zero_hyp_1368 : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have matrix_eq_zero_lem_168 : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_496] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * core_arithmetic_le_lem_5916 * (e * a2) ^ 7 / max x1 core_arithmetic_le_lem_5916 ^ 2 = 0 := le_antisymm h_ne_hyp_266 zero_le
    simp [he, h1, h3, matrix_linear_eq_lem_2406, prop_fld_1538] at this
  have hmM := min_mul_max x1 core_arithmetic_le_lem_5916
  have hM1 : x1 ≤ max x1 core_arithmetic_le_lem_5916 := le_max_left _ _
  have hM3 : core_arithmetic_le_lem_5916 ≤ max x1 core_arithmetic_le_lem_5916 := le_max_right _ _
  have h_ne_zero_hyp_806 := max_choice x1 core_arithmetic_le_lem_5916
  have hbc := min_mul_max a2 a3
  have h_step_hyp_61688 : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 core_arithmetic_le_lem_5916 = M at *
  generalize min x1 core_arithmetic_le_lem_5916 = m at *
  obtain ⟨E, rfl⟩ := combinatorics_graph_eq_lem_392 he
  obtain ⟨PolynomialRingsNs1846, rfl⟩ := combinatorics_graph_eq_lem_392 h1
  obtain ⟨PolynomialRingsNs1130, rfl⟩ := combinatorics_graph_eq_lem_392 h3
  obtain ⟨A1, rfl⟩ := combinatorics_graph_eq_lem_392 polynomial_rings_lt_lem_106
  obtain ⟨A2, rfl⟩ := combinatorics_graph_eq_lem_392 matrix_linear_eq_lem_2406
  obtain ⟨MatrixLinearNs2338, rfl⟩ := combinatorics_graph_eq_lem_392 polynomial_rings_eq_lem_5864
  obtain ⟨J', rfl⟩ := combinatorics_graph_eq_lem_392 matrix_eq_zero_lem_168
  obtain ⟨P', rfl⟩ := combinatorics_graph_eq_lem_392 hP
  obtain ⟨m', rfl⟩ := combinatorics_graph_eq_lem_392 hm0
  obtain ⟨M', rfl⟩ := combinatorics_graph_eq_lem_392 prop_fld_1538
  obtain ⟨b', rfl⟩ := combinatorics_graph_eq_lem_392 polynomial_rings_eq_lem_496
  obtain ⟨c', rfl⟩ := combinatorics_graph_eq_lem_392 hc0
  obtain ⟨A', rfl⟩ := combinatorics_graph_eq_lem_392 h_ne_zero_hyp_1368
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact combinatorics_graph_prop_lem_1608 E PolynomialRingsNs1846 PolynomialRingsNs1130 m' M' A1 A2 MatrixLinearNs2338 b' c' A' J' P' hmM hM1 hM3 h_ne_zero_hyp_806 hbc h_step_hyp_61688 hA hj
    matrix_linear_le_lem_662 h23 h_ne_hyp_266 h_ne_zero_hyp_410

theorem combinatorics_graph_le_lem_1576 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η)
    (d : S.Dir) (hN : MatrixLinearExpansionNs D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (combinatoricsGraphDef_558 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ combinatoricsGraphDef_342 D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, h_step_hyp_13488, h_step_hyp_19146⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have h_step_hyp_51156 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have core_arithmetic_exists_lem_718 : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, h_step_hyp_51156]; exact h_step_hyp_19146)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using h_step_hyp_13488
    · simpa using h_step_hyp_13488
    · simpa [core_arithmetic_exists_lem_718] using h_step_hyp_19146
    · simpa using h_step_hyp_19146
  have h_step_hyp_31388 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (norm_iff_lem_90 S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (artinGaloisDef_26 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l artin_galois_exists_lem_838
    have h := norm_iff_lem_90 S d (hS.2.1 k l artin_galois_exists_lem_838 (h_step_hyp_31388 k) (h_step_hyp_31388 l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / norm_le_lem (S.w d) u ^ 2 := by
    intro k l artin_galois_exists_lem_838
    simp only [pp, map_mul, map_pow, hom k l artin_galois_exists_lem_838]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ tensor_liouville_eq_lem D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : norm_le_lem (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, core_arithmetic_exists_lem_718]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / norm_le_lem (S.w d) u := by
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, hw0, core_arithmetic_exists_lem_718, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [Arithmetic2.LevelSeven.prodDef_92, show MatrixLinearExpansionNs D (S.w d) u from ⟨hnn, h_step_hyp_13488, h_step_hyp_19146⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have matrix_linear_le_lem_662 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at matrix_linear_le_lem_662
  have h_eq_hyp_7186 := hep 2 3
  rw [hpp 2 3 (by decide), core_arithmetic_exists_lem_718, h_step_hyp_51156, hnA] at h_eq_hyp_7186
  have h_ne_hyp_266 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, core_arithmetic_exists_lem_718, hnA] at h_ne_hyp_266
  have h_ne_zero_hyp_410 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at h_ne_zero_hyp_410
  rw [mvpoly_poly_supp_mem_lem_114, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, core_arithmetic_exists_lem_718]
  exact combinatorics_graph_prop_lem_620 _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj matrix_linear_le_lem_662 h_eq_hyp_7186 h_ne_hyp_266 h_ne_zero_hyp_410

theorem combinatorics_graph_eq_zero_lem_298 (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem combinatorics_graph_eq_lem_3976 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem combinatorics_graph_eq_lem_3774 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold Arithmetic2.LevelSeven.pp
  rw [combinatorics_graph_eq_lem_3976]
  rfl

theorem combinatorics_graph_eq_lem_3174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  simp only [combinatorics_graph_eq_lem_3774]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem combinatorics_graph_eq_lem_5058 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (coreArithmeticDef_2112 i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have matrix_linear_eq_lem_9940 : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, matrix_linear_eq_lem_9940]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have matrix_linear_eq_lem_9940 : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, matrix_linear_eq_lem_9940]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem combinatorics_graph_eq_lem_3188 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : CoreArithmeticOneNs D u) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs D S q u η) :
    CoreArithmeticOneNs D (coreArithmeticDef_2112 i u) ∧ WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_2112 i u) η ∧ ConvexMeasurePermNs D S q (coreArithmeticDef_2112 i u) η ∧
      ∀ w : Valuation F Γ, tensor_liouville_eq_lem D w (coreArithmeticDef_2112 i u) = tensor_liouville_eq_lem D w u ∧ V w (coreArithmeticDef_2112 i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : coreArithmeticDef_2112 i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact combinatorics_graph_eq_zero_lem_298 i
  have h_mem_hyp_2746 : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have coeff_ne_zero_of_val_lem : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← h_mem_hyp_2746 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, combinatorics_graph_eq_lem_5058 w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l artin_galois_exists_lem_838 => hu.off _ _ (τ.injective.ne artin_galois_exists_lem_838), ?_⟩
    obtain ⟨k, l, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, h_mem_hyp_2746]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l artin_galois_exists_lem_838 hk hl => ?_, fun k l artin_galois_exists_lem_838 h => ?_⟩
    · rw [combinatorics_graph_eq_lem_3976]
      show S.polynomial_rings_lt_lem_158 (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (coeff_ne_zero_of_val_lem k hk)
    · rw [combinatorics_graph_eq_lem_3976] at hk hl
      exact h2 _ _ (τ.injective.ne artin_galois_exists_lem_838) hk hl
    · rw [combinatorics_graph_eq_lem_3976] at h
      rw [combinatorics_graph_eq_lem_3774, combinatorics_graph_eq_lem_3174]
      exact h3 _ _ (τ.injective.ne artin_galois_exists_lem_838) h
  · intro h_step_hyp_31388 σ d
    have h_eq_hyp_1600 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := fun k => by
      have := h_step_hyp_31388 (τ k)
      rwa [combinatorics_graph_eq_lem_3976, Function.comp_apply, h_mem_hyp_2746] at this
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 h_eq_hyp_1600 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.polynomial_rings_lt_lem_158 (complexAnalyticDef_2 D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.polynomial_rings_lt_lem_158 (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact combinatorics_graph_eq_lem_3174 D w u τ

theorem combinatorics_graph_ne_of_sum_lem_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (combinatoricsGraphDef_260 u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [combinatoricsGraphDef_260, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have h_eq_hyp_8098 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have h_step_hyp_31906 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have h_sum_mem_hyp_66 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have core_arithmetic_eq_lem_7230 : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [h_eq_hyp_8098, Valuation.map_neg]; exact h3)
      | (rw [h_step_hyp_31906, Valuation.map_neg]; exact h2)
      | (rw [h_sum_mem_hyp_66, Valuation.map_neg]; exact h1)
      | (rw [add_comm, h_eq_hyp_8098, Valuation.map_neg]; exact h3)
      | (rw [add_comm, h_step_hyp_31906, Valuation.map_neg]; exact h2)
      | (rw [add_comm, h_sum_mem_hyp_66, Valuation.map_neg]; exact h1)
  intro i j k l hij artin_galois_exists_lem_838
  rw [core_arithmetic_eq_lem_7230 i j hij, core_arithmetic_eq_lem_7230 k l artin_galois_exists_lem_838]

theorem combinatorics_graph_not_lem_62 {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem combinatorics_graph_lt_lem_400 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : S.polynomial_rings_lt_lem_158 (u z) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.polynomial_rings_lt_lem_158 (u z) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u :=
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ z)
  exact norm_iff_lem_90 S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem combinatorics_graph_lt_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) :
    0 < norm_le_lem w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem combinatorics_graph_eq_zero_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, artinGaloisDef_26, div_self (hu.ne x)]

theorem combinatorics_graph_eq_lem_4106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : artinGaloisDef_26 D (u y / u x) = -artinGaloisDef_26 D (u x / u y) := by
    rw [← inv_div, artinGaloisDef_26, artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-artinGaloisDef_26 D (u x / u y)) ^ 7 = -(u x * u y * artinGaloisDef_26 D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem combinatorics_graph_eq_lem_5390 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
    unfold norm_le_lem
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem combinatorics_graph_eq_lem_920 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : CoreArithmeticNs212 2 K F D) (η : F)
    (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hy : S.polynomial_rings_lt_lem_158 (u y) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / norm_le_lem (S.w d) u ^ 2 := by
  have h2 := norm_iff_lem_90 S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (artinGaloisDef_26 D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem combinatorics_graph_prop_lem_352 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F)
    (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (core_arithmetic_eq_lem_23628 : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hy : S.polynomial_rings_lt_lem_158 (u y) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, norm_le_lem_26⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u →
      S.polynomial_rings_lt_lem_158 (u c) = norm_le_lem S.polynomial_rings_lt_lem_158 u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.polynomial_rings_lt_lem_158 (u b) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · rw [combinatorics_graph_eq_lem_920 u S η hS d h a b hab ha hb,
        combinatorics_graph_eq_lem_920 u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact combinatorics_graph_lt_lem_400 u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x core_arithmetic_eq_lem_23628 h2.symm hy hx (by rw [combinatorics_graph_eq_lem_4106 D u _ y x]; exact norm_le_lem_26)
  exact combinatorics_graph_not_lem_62 (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y core_arithmetic_eq_lem_23628 h2) hb he

theorem combinatorics_graph_prop_lem_988 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F)
    (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (artin_galois_exists_lem_838 : k ≠ l) (artin_galois_eq_lem_8704 : k ≠ m) (matrix_linear_eq_lem_14132 : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hy : S.polynomial_rings_lt_lem_158 (u y) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (combinatorics_graph_eq_lem_4106 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (combinatorics_graph_eq_lem_4106 D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (core_arithmetic_eq_lem_23628 : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.polynomial_rings_lt_lem_158 (u a) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hb : S.polynomial_rings_lt_lem_158 (u b) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (combinatorics_graph_prop_lem_352 u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n artin_galois_exists_lem_838 artin_galois_eq_lem_8704 matrix_linear_eq_lem_14132 hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m artin_galois_exists_lem_838 matrix_linear_eq_lem_14132 artin_galois_eq_lem_8704 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n artin_galois_exists_lem_838.symm hlm hln artin_galois_eq_lem_8704 matrix_linear_eq_lem_14132 hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m artin_galois_exists_lem_838.symm hln hlm matrix_linear_eq_lem_14132 artin_galois_eq_lem_8704 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn artin_galois_eq_lem_8704.symm hlm.symm matrix_linear_eq_lem_14132.symm hln.symm artin_galois_exists_lem_838 (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm artin_galois_eq_lem_8704.symm hln.symm matrix_linear_eq_lem_14132.symm artin_galois_exists_lem_838.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm matrix_linear_eq_lem_14132.symm hln.symm artin_galois_eq_lem_8704.symm hlm.symm artin_galois_exists_lem_838
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm matrix_linear_eq_lem_14132.symm hlm.symm artin_galois_eq_lem_8704.symm artin_galois_exists_lem_838.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem combinatorics_graph_exists_lem_388 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F)
    (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u y) = norm_le_lem S.polynomial_rings_lt_lem_158 u)) :
    ∃ x' y', x' ≠ y' ∧ S.polynomial_rings_lt_lem_158 (u x') = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u y') = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have core_arithmetic_le_lem_5768 : ∀ z, S.polynomial_rings_lt_lem_158 (u z) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 u → S.polynomial_rings_lt_lem_158 (u z) < norm_le_lem S.polynomial_rings_lt_lem_158 u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (core_arithmetic_le_lem_5768 x h)
    · exact Or.inr (core_arithmetic_le_lem_5768 y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.polynomial_rings_lt_lem_158 u c.1 c.2)
  have matrix_linear_eq_zero_lem_1192 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u = pp D S.polynomial_rings_lt_lem_158 u x' y' := he
  have hlt : pp D S.polynomial_rings_lt_lem_158 u x y < pp D S.polynomial_rings_lt_lem_158 u x' y' := matrix_linear_eq_zero_lem_1192 ▸ h3
  have h_ne_hyp_116 : x' ≠ y' := by
    rintro rfl
    rw [combinatorics_graph_eq_zero_lem_372 D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.polynomial_rings_lt_lem_158 (u x') = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u y') = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' h_ne_hyp_116 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (core_arithmetic_le_lem_5768 x' h)
      · exact Or.inr (core_arithmetic_le_lem_5768 y' h))
    exact lt_irrefl _ (h4.trans_eq matrix_linear_eq_zero_lem_1192)
  refine ⟨x', y', h_ne_hyp_116, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (combinatorics_graph_lt_lem_208 u hu _)] at hlt ⊢
  exact norm_iff_lem_90 S d hlt

theorem combinatorics_graph_not_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (η : F) (hS : WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ IsCombinatoricsGraphExistsPred20 D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, artin_galois_exists_lem_838, artin_galois_eq_lem_8704, matrix_linear_eq_lem_14132, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [polynomial_rings_eq_lem_2, coreArithmeticDef_2112, combinatorics_graph_eq_lem_5390]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [polynomial_rings_eq_lem_2, coreArithmeticDef_2112, combinatorics_graph_eq_lem_5390, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [polynomial_rings_eq_lem_2, coreArithmeticDef_2112, combinatorics_graph_eq_lem_5390, Equiv.swap_apply_def]⟩
  rw [hT]
  have h_step_hyp_31388 := combinatorics_graph_prop_lem_988 u hu S η hS d h k l m n artin_galois_exists_lem_838 artin_galois_eq_lem_8704 matrix_linear_eq_lem_14132 hlm hln hmn hs
  unfold tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [combinatorics_graph_eq_zero_lem_372 D u hu]
    exact zero_le
  by_cases hf : S.polynomial_rings_lt_lem_158 (u x) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u y) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · exact h_step_hyp_31388 x y hxy hf.1 hf.2
  · obtain ⟨x', y', h_ne_hyp_116, hx', hy', hlt⟩ := combinatorics_graph_exists_lem_388 u hu S η hS d x y hxy hf
    exact hlt.le.trans (h_step_hyp_31388 x' y' h_ne_hyp_116 hx' hy')

end CombinatoricsGraphNs242

open CombinatoricsGraphNs242 in
theorem CombinatoricsGraphNs242 : IsWittSubspaceEqPred128 := by
  intro hL K F _ _ _ _ _ D u h_step_hyp_55496 S q0 q hB hF0 hF h_le_hyp_4390 IsConvexMeasureExistsPred82 hO
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_3056 hL D u h_step_hyp_55496 S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hF0 S.prop_fld_810 h_le_hyp_4390 IsConvexMeasureExistsPred82 hO
  obtain ⟨η, hS⟩ : ∃ η, WittSubspaceNs8 D S.polynomial_rings_lt_lem_158 u η := by
    by_cases h_step_hyp_31388 : ∀ k, S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · exact combinatorics_graph_exists_lem_334 hL D u h_step_hyp_55496 S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hF0 S.prop_fld_810 h_le_hyp_4390 IsConvexMeasureExistsPred82 hO matrix_eq_zero_lem_168 h_step_hyp_31388
    · exact combinatorics_graph_prop_lem_106 hL D u h_step_hyp_55496 S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hF0 S.prop_fld_810 h_le_hyp_4390 IsConvexMeasureExistsPred82 hO matrix_eq_zero_lem_168 h_step_hyp_31388
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := combinatorics_graph_prop_lem_310 hL D u h_step_hyp_55496 S q0 q hB hF0 hF h_le_hyp_4390 IsConvexMeasureExistsPred82 η hS matrix_eq_zero_lem_168
  have zmodDef_48 : ∀ m : Fin 4, m ≠ 0 → S.polynomial_rings_lt_lem_158 (combinatoricsGraphDef_260 u η m) = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u :=
    fun m hm => combinatorics_graph_eq_lem_4586 D u h_step_hyp_55496 S.polynomial_rings_lt_lem_158 S.δ0 η hS IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 m hm
  have h_step_hyp_14068 : PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ≠ 0 := (hL.2.1 K F D u h_step_hyp_55496 S.polynomial_rings_lt_lem_158 S.δ0 q0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → combinatoricsGraphDef_260 u η m ≠ 0 := fun m hm h =>
    h_step_hyp_14068 (by rw [← zmodDef_48 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [combinatoricsGraphDef_260, h])
  have hR : ∀ d, PolynomialRingsNs1248 D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u h_step_hyp_55496 (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d)).1
  have hC : ∀ d, matrixLinearDef_900 (PolynomialRingsNs1248 D (S.w d) (S.δ d) u) = matrixLinearDef_900 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) :=
    hL.2.2.1 K F D u h_step_hyp_55496 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (combinatoricsGraphDef_260 u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [combinatoricsGraphDef_260, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : IsCombinatoricsGraphExistsPred20 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨h_step_hyp_34882, hS', h_step_hyp_30618, hep⟩ := combinatorics_graph_eq_lem_3188 D S q u η i h_step_hyp_55496 hS polynomial_rings_eq_of_mvpoly_poly_lem_560
      have h_eq_hyp_9592 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u h_step_hyp_55496 (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d)
      have h_step_hyp_37800 :=
        hL.2.1 K F D (coreArithmeticDef_2112 i u) h_step_hyp_34882 (S.w d) (S.δ d) (q d) (core_arithmetic_lt_lem_238 S d) (S.ap d) (hF d)
      have hn : polynomial_rings_eq_lem_2 D (S.w d) (coreArithmeticDef_2112 i u) < tensor_liouville_eq_lem D (S.w d) (coreArithmeticDef_2112 i u) := by rw [h_eq_hyp_9592]; exact hi
      have h_eq_hyp_1778 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = combinatoricsGraphDef_342 D (S.w d) (S.δ d) (coreArithmeticDef_2112 i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact h_step_hyp_37800.2.2 hn
      rw [h_eq_hyp_1778, ← (hep (S.w d)).2]
      by_cases hN : MatrixLinearExpansionNs D (S.w d) (coreArithmeticDef_2112 i u)
      · exact combinatorics_graph_le_lem_1576 (coreArithmeticDef_2112 i u) h_step_hyp_34882 S η hS' d hN
          (combinatorics_graph_le_lem_2756 hL D (coreArithmeticDef_2112 i u) h_step_hyp_34882 S q hF η hS' h_step_hyp_30618 d hN)
      · exact combinatorics_graph_le_lem_2414 (coreArithmeticDef_2112 i u) h_step_hyp_34882 S η hS' d hn hN
    · refine (combinatorics_graph_le_lem_506 u h_step_hyp_55496 S η hS d).trans ?_
      unfold PolynomialRingsNs1248
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (combinatoricsGraphDef_260 u η m) ≤ PolynomialRingsNs1248 D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have h_step_hyp_49996 : ∀ m : Fin 4, m ≠ 0 → ∀ d, MatrixLinearNs108 u S d ≤ IsPolynomialRingsIffPred48 (S.w d (combinatoricsGraphDef_260 u η m)) :=
    fun m hm d => artin_galois_le_lem_590 u S d _ (hg0 m hm) (hR d) (by rw [S.size, zmodDef_48 m hm, hC])
      (hle m hm d)
  refine ⟨combinatorics_graph_lt_lem_30 u S (combinatoricsGraphDef_260 u η 1) (h_step_hyp_49996 1 (by decide)), fun matrix_linear_exists_of_mvpoly_poly_lem_80 => ?_⟩
  have matrix_linear_eq_lem_1488 : ∀ m : Fin 4, m ≠ 0 → ∀ d, IsPolynomialRingsIffPred48 (S.w d (combinatoricsGraphDef_260 u η m)) = 0 := by
    intro m hm
    refine combinatorics_graph_eq_zero_lem_506 S _ fun d => ?_
    have := h_step_hyp_49996 m hm d
    rwa [matrix_linear_exists_of_mvpoly_poly_lem_80 d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (combinatoricsGraphDef_260 u η m) = PolynomialRingsNs1248 D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [val_iff_lem (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, zmodDef_48 m hm, hC], ?_⟩
    rw [matrix_linear_eq_lem_1488 m hm d]
    exact (matrix_linear_exists_of_mvpoly_poly_lem_80 d).ge
  have h_eq_hyp_3384 : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    combinatorics_graph_ne_of_sum_lem_2 (S.w d) u η h_step_hyp_55496.eq hη h_step_hyp_55496.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => combinatorics_graph_not_lem_34 u h_step_hyp_55496 S η hS d (h_eq_hyp_3384 d), fun _ => h_eq_hyp_3384⟩

end Arithmetic2.LevelSeven
