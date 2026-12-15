import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CoreArithmeticNs1974

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  CoreArithmeticNs646 : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  IsAbelianHeightsLePred24 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end CoreArithmeticNs1974

namespace CoreArithmeticNs1974

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_9110 (p : ℝ × ℤ) : matrixLinearDef_900 (mk p) = p.1 := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (p : ℝ × ℤ) : IsPolynomialRingsIffPred48 (mk p) = -p.2 := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem artin_galois_ne_zero_lem_2 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_eq_lem_122 (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem artin_galois_ne_zero_lem_100 (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem polynomial_rings_eq_zero_lem_2 : mk 0 = 1 := by
  unfold mk; rfl

theorem artin_galois_eq_lem_10274 {a : Γ} (ha : a ≠ 0) : a = mk (matrixLinearDef_900 a, -IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem artin_galois_iff_lem_6 (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem combinatorics_graph_eq_zero_lem_506 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

theorem matrix_linear_eq_zero_lem_502 : matrixLinearDef_900 (0 : Γ) = 0 := by simp [matrixLinearDef_900]

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, artin_galois_eq_lem_122]
  simp only [artin_galois_ne_zero_lem_282, Prod.snd_add]; ring

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, artin_galois_eq_lem_122]
  simp only [artin_galois_eq_lem_9110, Prod.fst_add]

theorem polynomial_rings_eq_lem_1778 (a : Γ) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  by_cases ha : a = 0
  · simp [ha, combinatorics_graph_eq_zero_lem_506]
  · rw [artin_galois_eq_lem_10274 ha, artin_galois_ne_zero_lem_100]
    simp only [artin_galois_ne_zero_lem_282, Prod.snd_neg]

theorem log_le_lem_40 (a : Γ) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  by_cases ha : a = 0
  · simp [ha, matrix_linear_eq_zero_lem_502]
  · rw [artin_galois_eq_lem_10274 ha, artin_galois_ne_zero_lem_100]
    simp only [artin_galois_eq_lem_9110, Prod.fst_neg]

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← polynomial_rings_eq_zero_lem_2, artin_galois_ne_zero_lem_282]; simp

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by
  rw [← polynomial_rings_eq_zero_lem_2, artin_galois_eq_lem_9110]; simp

theorem abs_ne_zero_lem_230 (a : Γ) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, combinatorics_graph_eq_zero_lem_506]
    · rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem card_eq_lem_550 (a : Γ) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, matrix_linear_eq_zero_lem_502]
    · rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem abs_exists_lem_14 (a : Γ) (n : ℤ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, abs_ne_zero_lem_230]
  | negSucc k => rw [zpow_negSucc, polynomial_rings_eq_lem_1778, abs_ne_zero_lem_230, Int.negSucc_eq]; push_cast; ring

theorem log_iff_lem_4 (a : Γ) (n : ℤ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, card_eq_lem_550]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, log_le_lem_40, card_eq_lem_550, Int.negSucc_eq]; push_cast; ring

theorem combinatorics_graph_eq_lem_4784 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a / b) = IsPolynomialRingsIffPred48 a - IsPolynomialRingsIffPred48 b := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_252 ha (inv_ne_zero hb), polynomial_rings_eq_lem_1778]; ring

theorem core_arithmetic_eq_lem_24774 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) (ho : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) :
    a = b := by
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, hl, ho]

theorem mvpoly_poly_val_iff_lem {a : Γ} (ha : a ≠ 0) : a < 1 ↔ matrixLinearDef_900 a < 0 ∨ (matrixLinearDef_900 a = 0 ∧ 0 < IsPolynomialRingsIffPred48 a) := by
  conv_lhs => rw [artin_galois_eq_lem_10274 ha, ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_6, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem artin_galois_ne_zero_lem_406 {a : Γ} (ha : a ≠ 0) (h : matrixLinearDef_900 a < 0) : a < 1 :=
  (mvpoly_poly_val_iff_lem ha).mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_94 {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : IsPolynomialRingsIffPred48 a = 0) : matrixLinearDef_900 a < 0 := by
  rcases (mvpoly_poly_val_iff_lem ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem core_arithmetic_ne_zero_lem_776 {v : Valuation F Γ} (hP : ∀ g, matrixLinearDef_900 (v g) = 0) {t : F} (ht : IsPolynomialRingsIffPred48 (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, combinatorics_graph_eq_zero_lem_506] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (mvpoly_poly_val_iff_lem ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem core_arithmetic_eq_lem_20260 {v : Valuation F Γ} (hP : ∀ g, matrixLinearDef_900 (v g) = 0) {t : F} (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ IsPolynomialRingsIffPred48 (v g) := by
  have t0 := (core_arithmetic_ne_zero_lem_776 hP ht).1
  refine core_arithmetic_eq_lem_24774 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [log_iff_lem_4, hP, hP]; ring
  · rw [abs_exists_lem_14, ht]; ring

theorem core_arithmetic_iff_lem_566 {v : Valuation F Γ} (hP : ∀ g, matrixLinearDef_900 (v g) = 0) {t : F} (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ IsPolynomialRingsIffPred48 (v g) := by
  obtain ⟨t0, IsMatrixLinearExistsPred212⟩ := core_arithmetic_ne_zero_lem_776 hP ht
  have submoduleDef_184 : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [core_arithmetic_eq_lem_20260 hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ submoduleDef_184 IsMatrixLinearExistsPred212

theorem core_arithmetic_prop_lem_3048 {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : Place K v) (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧
      -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, IsMatrixLinearExistsPred212⟩ := core_arithmetic_ne_zero_lem_776 hP.1 ht
  have mkPlacedTensor : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, IsMatrixLinearExistsPred212, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases h_eq_hyp_986 : D g = 0
    · rw [h_eq_hyp_986, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact h_eq_hyp_986 (map_zero D)
    have h1 := (hD g h_eq_hyp_986).2
    have e : v g * (v t)⁻¹ = v t ^ (IsPolynomialRingsIffPred48 (v g) - 1) := by
      conv_lhs => rw [core_arithmetic_eq_lem_20260 hP.1 ht hg]
      rw [zpow_sub₀ mkPlacedTensor, zpow_one, div_eq_mul_inv]
    rw [e, core_arithmetic_iff_lem_566 hP.1 ht h_eq_hyp_986]; omega
  · by_cases h_eq_hyp_986 : D g = 0
    · rw [h_eq_hyp_986, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact h_eq_hyp_986 (map_zero D)
    have h0 : 0 ≤ IsPolynomialRingsIffPred48 (v g) := by
      rw [← core_arithmetic_iff_lem_566 hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g h_eq_hyp_986).1 h0
    rw [← zpow_zero (v t), core_arithmetic_iff_lem_566 hP.1 ht h_eq_hyp_986]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [core_arithmetic_eq_lem_20260 hP.1 ht hc', hP.2 c, zpow_zero]

def SchemesCurvesNs116 (w v : Valuation F Γ) (g : F) : Prop := IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g)

theorem SchemesCurvesNs116.mul {w v : Valuation F Γ} {g h : F} (h1 : SchemesCurvesNs116 w v g) (h2 : SchemesCurvesNs116 w v h) :
    SchemesCurvesNs116 w v (g * h) := by
  unfold SchemesCurvesNs116 at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem SchemesCurvesNs116.core_arithmetic_eq_lem_90 {w v : Valuation F Γ} {g : F} (h1 : SchemesCurvesNs116 w v g) : SchemesCurvesNs116 w v g⁻¹ := by
  unfold SchemesCurvesNs116 at *
  rw [map_inv₀, map_inv₀, polynomial_rings_eq_lem_1778, polynomial_rings_eq_lem_1778, h1]

theorem SchemesCurvesNs116.core_arithmetic_eq_lem_300 {w v : Valuation F Γ} {g h : F} (h1 : SchemesCurvesNs116 w v g) (h2 : SchemesCurvesNs116 w v h) :
    SchemesCurvesNs116 w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.core_arithmetic_eq_lem_90

theorem SchemesCurvesNs116.pow {w v : Valuation F Γ} {g : F} (h1 : SchemesCurvesNs116 w v g) (n : ℕ) : SchemesCurvesNs116 w v (g ^ n) := by
  unfold SchemesCurvesNs116 at *
  rw [map_pow, map_pow, abs_ne_zero_lem_230, abs_ne_zero_lem_230, h1]

theorem SchemesCurvesNs116.mvpoly_poly_eq_lem_14 {w v : Valuation F Γ} {g : F} (h1 : SchemesCurvesNs116 w v g) : SchemesCurvesNs116 w v (-g) := by
  unfold SchemesCurvesNs116 at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem SchemesCurvesNs116.mvpoly_poly_eq_lem {w v : Valuation F Γ} : SchemesCurvesNs116 w v (1 : F) := by
  unfold SchemesCurvesNs116; rw [map_one, map_one]

theorem SchemesCurvesNs116.IsAbelianHeightsLePred24 {w v : Valuation F Γ} (hw : ∀ c : K, IsPolynomialRingsIffPred48 (w (algebraMap K F c)) = 0)
    (core_arithmetic_eq_lem_15176 : ∀ c : K, IsPolynomialRingsIffPred48 (v (algebraMap K F c)) = 0) (c : K) : SchemesCurvesNs116 w v (algebraMap K F c) := by
  unfold SchemesCurvesNs116; rw [hw c, core_arithmetic_eq_lem_15176 c]

theorem SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 {w v : Valuation F Γ} (hw : ∀ c : K, IsPolynomialRingsIffPred48 (w (algebraMap K F c)) = 0)
    (core_arithmetic_eq_lem_15176 : ∀ c : K, IsPolynomialRingsIffPred48 (v (algebraMap K F c)) = 0) (n : ℕ) : SchemesCurvesNs116 w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact SchemesCurvesNs116.IsAbelianHeightsLePred24 hw core_arithmetic_eq_lem_15176 _

theorem SchemesCurvesNs116.linear_recurrence_eq_lem_8 {w v : Valuation F Γ} (hw : ∀ c : K, IsPolynomialRingsIffPred48 (w (algebraMap K F c)) = 0)
    (core_arithmetic_eq_lem_15176 : ∀ c : K, IsPolynomialRingsIffPred48 (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    SchemesCurvesNs116 w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact SchemesCurvesNs116.IsAbelianHeightsLePred24 hw core_arithmetic_eq_lem_15176 _

theorem core_arithmetic_mem_lem_662 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem combinatorics_graph_mem_lem_190 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def IsAnalyticExpNormExistsPred2 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  LevelSeven.complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    mvpolyPolyDef_1070 D δ (u ∘ σ) :: combinatoricsGraphDef_558 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [IsAbsPropPred2 D (u ∘ σ) c, absDef_186 D δ (u ∘ σ) c]

theorem core_arithmetic_eq_lem_16972 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    wittSubspaceDef_4 D δ u = IsPolynomialRingsLePred30 100 (IsAnalyticExpNormExistsPred2 D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem core_arithmetic_ne_zero_lem_146 {g : F} (hg : g ∈ IsAnalyticExpNormExistsPred2 D δ u) : g ∈ wittSubspaceDef_4 D δ u := by
  rw [core_arithmetic_eq_lem_16972]; exact core_arithmetic_mem_lem_662 hg (by norm_num)

theorem core_arithmetic_mem_lem_1262 {x y : F} (hx : x ∈ IsAnalyticExpNormExistsPred2 D δ u) (hy : y ∈ IsAnalyticExpNormExistsPred2 D δ u) (hy0 : y ≠ 0) :
    x / y ∈ wittSubspaceDef_4 D δ u := by
  rw [core_arithmetic_eq_lem_16972]; exact combinatorics_graph_mem_lem_190 hx hy hy0 (by norm_num)

theorem core_arithmetic_mem_lem_988 (i : Fin 4) : u i ∈ IsAnalyticExpNormExistsPred2 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem core_arithmetic_mem_lem_876 (i j : Fin 4) : u i + u j ∈ IsAnalyticExpNormExistsPred2 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem core_arithmetic_mem_lem_752 (i j : Fin 4) : artinGaloisDef_26 D (u i / u j) ∈ IsAnalyticExpNormExistsPred2 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem core_arithmetic_mem_lem_1074 (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ mvpolyPolyDef_1070 D δ (u ∘ σ) :: combinatoricsGraphDef_558 D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [IsAbsPropPred2 D (u ∘ σ) c, absDef_186 D δ (u ∘ σ) c]) : g ∈ IsAnalyticExpNormExistsPred2 D δ u := by
  unfold IsAnalyticExpNormExistsPred2
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem core_arithmetic_mem_lem_554 (σ : Perm (Fin 4)) : mvpolyPolyDef_1070 D δ (u ∘ σ) ∈ IsAnalyticExpNormExistsPred2 D δ u := core_arithmetic_mem_lem_1074 σ (by simp)

theorem core_arithmetic_eq_zero_lem_678 (σ : Perm (Fin 4)) : combinatoricsGraphDef_558 D δ (u ∘ σ) ∈ IsAnalyticExpNormExistsPred2 D δ u := core_arithmetic_mem_lem_1074 σ (by simp)

theorem core_arithmetic_mem_lem_846 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    IsAbsPropPred2 D (u ∘ σ) c ∈ IsAnalyticExpNormExistsPred2 D δ u :=
  core_arithmetic_mem_lem_1074 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem core_arithmetic_mem_lem_378 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    absDef_186 D δ (u ∘ σ) c ∈ IsAnalyticExpNormExistsPred2 D δ u :=
  core_arithmetic_mem_lem_1074 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end CoreArithmeticNs1974


namespace CoreArithmeticNs1974

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem core_arithmetic_ne_zero_lem_634 (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem submodule_abs_le_lem_10 {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem core_arithmetic_le_lem_1550 {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem core_arithmetic_ne_zero_lem_608 {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem core_arithmetic_eq_lem_17040 (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.IsAbelianHeightsLePred24 _ (fun h => hn (by rw [e, h, map_zero]))

theorem core_arithmetic_eq_lem_14352 [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := core_arithmetic_eq_lem_17040 H (n := 2) (by norm_num)
  simpa using h

theorem core_arithmetic_ne_zero_lem_80 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (artinGaloisDef_26 D g) ≤ (v t)⁻¹ := by
  have core_arithmetic_eq_lem_15176 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold artinGaloisDef_26
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ core_arithmetic_eq_lem_15176, one_mul]

theorem core_arithmetic_ne_zero_lem_594 (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (artinGaloisDef_26 D g) ≤ 1 := by
  unfold artinGaloisDef_26; rw [map_div₀, hg, div_one]; exact H.CoreArithmeticNs646 g hg.le

theorem core_arithmetic_ne_zero_lem_36 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have core_arithmetic_eq_lem_15176 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ core_arithmetic_eq_lem_15176

theorem core_arithmetic_eq_lem_3818 {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * artinGaloisDef_26 D G - δ G / G * artinGaloisDef_26 D g := by
  unfold symbol artinGaloisDef_26; field_simp

theorem core_arithmetic_le_lem_4696 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (artinGaloisDef_26 D (b 0 / b 1)) ≤ B) :
    v (mvpolyPolyDef_1070 D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold mvpolyPolyDef_1070 combinatoricsGraphDef_306
  rw [core_arithmetic_le_lem_1550 hl, core_arithmetic_le_lem_1550 (core_arithmetic_eq_lem_14352 H), core_arithmetic_eq_lem_3818 hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := submodule_abs_le_lem_10 (core_arithmetic_ne_zero_lem_36 H hg) (show v (artinGaloisDef_26 D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := submodule_abs_le_lem_10 (core_arithmetic_ne_zero_lem_36 H hG) hom
      _ = B := one_mul B

theorem core_arithmetic_le_lem_5778 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (artinGaloisDef_970 D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (IsAbsPropPred2 D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (core_arithmetic_ne_zero_lem_634 H).2
  unfold IsAbsPropPred2
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (artinGaloisDef_970 D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [core_arithmetic_le_lem_1550 hl]
    calc v (D (artinGaloisDef_970 D b)) ≤ v (artinGaloisDef_970 D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        submodule_abs_le_lem_10 hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem core_arithmetic_le_lem_5910 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (artinGaloisDef_970 D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (IsAbsPropPred2 D b c) ≤ 1 := by
  unfold IsAbsPropPred2
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [core_arithmetic_le_lem_1550 hl]; exact H.CoreArithmeticNs646 _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem core_arithmetic_eq_lem_3282 [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    absDef_186 D δ b c = δ (artinGaloisDef_970 D b) - δ (b 1 / b 3) / (b 1 / b 3) * (IsAbsPropPred2 D b c - artinGaloisDef_970 D b) +
      c * artinGaloisDef_970 D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have polynomial_rings_eq_lem_496 := hb 0
  have hb1 := hb 1
  have h_mem_hyp_4052 := hb 3
  have e1 : artinGaloisDef_26 D (b 1 / b 3) = lam D b := rfl
  have e2 : artinGaloisDef_26 D (b 0 / b 1) = artinGaloisDef_970 D b * lam D b := by
    show artinGaloisDef_26 D (b 0 / b 1) = artinGaloisDef_26 D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold absDef_186 IsAbsPropPred2 mvpolyPolyDef_1070 combinatoricsGraphDef_306
  rw [core_arithmetic_eq_lem_3818 hg hG, e1, e2]
  generalize δ (artinGaloisDef_970 D b) = PolynomialRingsNs1846
  generalize D (artinGaloisDef_970 D b) = PolynomialRingsNs1210
  generalize artinGaloisDef_970 D b = T
  field_simp
  ring

theorem core_arithmetic_le_lem_4962 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (artinGaloisDef_970 D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (absDef_186 D δ b c) ≤ max (v (IsAbsPropPred2 D b c)) B := by
  have h_ne_zero_hyp_608 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [core_arithmetic_eq_lem_3282 b hb h_ne_zero_hyp_608 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (IsAbsPropPred2 D b c)) B :=
        submodule_abs_le_lem_10 (core_arithmetic_ne_zero_lem_36 H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := submodule_abs_le_lem_10 (submodule_abs_le_lem_10 hc htA) (core_arithmetic_ne_zero_lem_36 H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem core_arithmetic_le_lem_4294 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (IsAbsPropPred2 D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := core_arithmetic_ne_zero_lem_634 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have matrix_linear_exists_lem_1318 := H.t0
  have polynomial_rings_exists_lem_126 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h_ne_zero_hyp_608 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have h_step_hyp_46954 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [h_step_hyp_46954]; exact one_ne_zero)
  have h_step_hyp_58762 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : artinGaloisDef_26 D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold artinGaloisDef_26
    rw [h_step_hyp_58762, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have prop_fld_2140 : D (artinGaloisDef_26 D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have deriv_card_coeff_prop_lem : IsAbsPropPred2 D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : artinGaloisDef_970 D b = artinGaloisDef_26 D (b 0 / b 1) / lam D b := rfl
    unfold IsAbsPropPred2
    rw [htA, Derivation.leibniz_div, prop_fld_2140, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [deriv_card_coeff_prop_lem]
  have h_step_hyp_24056 : v (D t) ≤ 1 := H.CoreArithmeticNs646 t H.lt.le
  have h_step_hyp_49546 : v (D (D t)) ≤ 1 := H.CoreArithmeticNs646 _ h_step_hyp_24056
  have h_le_hyp_2972 : v β ≤ 1 := by rw [hβ, map_div₀, h_step_hyp_46954, div_one]; exact H.CoreArithmeticNs646 h h_step_hyp_46954.le
  have h_step_hyp_32568 : v (D β) ≤ 1 := H.CoreArithmeticNs646 _ h_le_hyp_2972
  have hvm : v (m : F) = 1 := core_arithmetic_eq_lem_17040 H polynomial_rings_exists_lem_126
  have h_step_hyp_37896 : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact core_arithmetic_ne_zero_lem_80 H hg
  have h_discr_eq_hyp_4 : v (D (lam D b)) ≤ 1 := H.CoreArithmeticNs646 _ hl.le
  have h_log_le_hyp_540 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [core_arithmetic_le_lem_1550 hl]; exact h_step_hyp_37896
  · rw [core_arithmetic_le_lem_1550 h_log_le_hyp_540]
    calc _ ≤ (v t)⁻¹ * 1 := submodule_abs_le_lem_10 h_step_hyp_37896 h_discr_eq_hyp_4
      _ = _ := mul_one _
  · rw [core_arithmetic_le_lem_1550 polynomial_rings_mem_of_mvpoly_poly_lem_170]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply core_arithmetic_ne_zero_lem_608
      calc _ ≤ 1 * 1 := submodule_abs_le_lem_10 hvm.le h_step_hyp_49546
        _ = 1 := one_mul 1
    · apply core_arithmetic_ne_zero_lem_608
      calc _ ≤ 1 * 1 * 1 := submodule_abs_le_lem_10 (submodule_abs_le_lem_10 (core_arithmetic_eq_lem_14352 H).le h_step_hyp_24056) h_le_hyp_2972
        _ = 1 := by rw [one_mul, one_mul]
    · exact h_step_hyp_32568.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' h_le_hyp_2972 2).trans hP

theorem core_arithmetic_eq_zero_lem_276 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (h_step_hyp_24558 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (artinGaloisDef_970 D b) ≤ (v t)⁻¹ ∧ v (mvpolyPolyDef_1070 D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (IsAbsPropPred2 D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (absDef_186 D δ b c) ≤ max (v (IsAbsPropPred2 D b c)) (v t)⁻¹) ∧
    (m = 0 → v (artinGaloisDef_970 D b) ≤ 1 ∧ v (mvpolyPolyDef_1070 D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (IsAbsPropPred2 D b c) ≤ 1 ∧ v (absDef_186 D δ b c) ≤ 1) ∧
    (0 < m → v (IsAbsPropPred2 D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := core_arithmetic_ne_zero_lem_634 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (artinGaloisDef_970 D b) ≤ (v t)⁻¹ := by
    show v (artinGaloisDef_26 D (b 0 / b 1) / lam D b) ≤ _
    rw [core_arithmetic_le_lem_1550 hl]; exact core_arithmetic_ne_zero_lem_80 H hg
  refine ⟨htA, core_arithmetic_le_lem_4696 H b hb hl _ hP (core_arithmetic_ne_zero_lem_80 H hg), fun c hc => ?_,
    fun c hc => core_arithmetic_le_lem_4962 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => core_arithmetic_le_lem_4294 H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact core_arithmetic_le_lem_5778 H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (artinGaloisDef_26 D (b 0 / b 1)) ≤ 1 := core_arithmetic_ne_zero_lem_594 H hm1
    have h_step_hyp_52056 : v (artinGaloisDef_970 D b) ≤ 1 := by
      show v (artinGaloisDef_26 D (b 0 / b 1) / lam D b) ≤ _
      rw [core_arithmetic_le_lem_1550 hl]; exact hom
    refine ⟨h_step_hyp_52056, core_arithmetic_le_lem_4696 H b hb hl 1 le_rfl hom, fun c hc => ⟨core_arithmetic_le_lem_5910 H b hl h_step_hyp_52056 c hc, ?_⟩⟩
    exact (core_arithmetic_le_lem_4962 H b hb hl 1 le_rfl h_step_hyp_52056 c hc).trans (max_le (core_arithmetic_le_lem_5910 H b hl h_step_hyp_52056 c hc) le_rfl)

end

end CoreArithmeticNs1974

namespace CoreArithmeticNs1974

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem nat_deg_exists_lem_2 {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem witt_subspace_eq_of_prime_spectrum_lem_4 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsPolynomialRingsIffPred48 (v (x * y)) = IsPolynomialRingsIffPred48 (v x) + IsPolynomialRingsIffPred48 (v y) := by
  rw [map_mul]; exact artin_galois_ne_zero_lem_252 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem val_ne_zero_lem_90 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsPolynomialRingsIffPred48 (v (x / y)) = IsPolynomialRingsIffPred48 (v x) - IsPolynomialRingsIffPred48 (v y) := by
  rw [map_div₀]; exact combinatorics_graph_eq_lem_4784 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem witt_subspace_eq_of_prime_spectrum_lem_18 (v : Valuation F Γ) (x : F) (n : ℕ) : IsPolynomialRingsIffPred48 (v (x ^ n)) = n * IsPolynomialRingsIffPred48 (v x) := by
  rw [map_pow]; exact abs_ne_zero_lem_230 _ n


def coreArithmeticDef_2748 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem combinatorics_graph_lt_lem_516 (f : Fin 4 → F) : core_arithmetic_prop_lem_170 f = f ∘ coreArithmeticDef_2748 := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_lt_lem_60 (f : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 f) = f := by
  funext i; fin_cases i <;> rfl

theorem core_arithmetic_le_lem_1818 (u : Fin 4 → F) (τ : Perm (Fin 4)) : core_arithmetic_prop_lem_170 (u ∘ τ) = u ∘ ⇑(τ * coreArithmeticDef_2748) := by
  rw [combinatorics_graph_lt_lem_516, Perm.coe_mul]; rfl

theorem combinatorics_graph_le_lem_174 (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ norm_le_lem w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem core_arithmetic_exists_lem_574 (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, norm_le_lem w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem combinatorics_graph_eq_lem_4110 (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    norm_le_lem w (f ∘ τ) = norm_le_lem w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => combinatorics_graph_le_lem_174 w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := combinatorics_graph_le_lem_174 w (f ∘ τ) (τ.symm i)
    simpa using this

theorem core_arithmetic_eq_lem_5400 {w : Valuation F Γ} {b : Fin 4 → F} (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : norm_le_lem w b = w (b 1) ∨ norm_le_lem w b = w (b 3) := by
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_574 w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le matrix_linear_le_lem_662) (combinatorics_graph_le_lem_174 w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (combinatorics_graph_le_lem_174 w b 3))
  | 3, hi => exact Or.inr hi

theorem combinatorics_graph_eq_lem_6172 {g : F} (hg : g ≠ 0) : artinGaloisDef_26 D g⁻¹ = -artinGaloisDef_26 D g := by
  simp only [artinGaloisDef_26, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure TensorLiouvilleTellNs (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  coreArithmeticDef_2466 : ∀ g, matrixLinearDef_900 (v g) = 0
  witt_subspace_prop_lem_328 : IsPolynomialRingsIffPred48 (v t) = 1
  tr : ∀ g ∈ wittSubspaceDef_4 D δ u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  cont_eq_lem_72 : ∀ c : K, IsPolynomialRingsIffPred48 (w (algebraMap K F c)) = 0
  polynomialRingsDef_562 : ∀ c : K, IsPolynomialRingsIffPred48 (v (algebraMap K F c)) = 0
  core_arithmetic_eq_lem_9966 : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  core_arithmetic_eq_lem_4396 : ∀ i, IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (norm_le_lem v u) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (norm_le_lem v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_8908 (E : TensorLiouvilleTellNs D w v δ t u) {g : F} (hg : g ∈ IsAnalyticExpNormExistsPred2 D δ u) : SchemesCurvesNs116 w v g :=
  (E.tr g (core_arithmetic_ne_zero_lem_146 hg)).1

theorem TensorLiouvilleTellNs.matrix_linear_exists_lem_1406 (E : TensorLiouvilleTellNs D w v δ t u) (n : ℕ) : SchemesCurvesNs116 w v (n : F) := by
  have := SchemesCurvesNs116.IsAbelianHeightsLePred24 E.cont_eq_lem_72 E.polynomialRingsDef_562 (n : K); simpa using this

theorem TensorLiouvilleTellNs.val_le_lem_4 (E : TensorLiouvilleTellNs D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ IsPolynomialRingsIffPred48 (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [core_arithmetic_iff_lem_566 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem TensorLiouvilleTellNs.core_arithmetic_ne_zero_lem_750 (E : TensorLiouvilleTellNs D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ IsPolynomialRingsIffPred48 (v x) :=
  (E.val_le_lem_4 0).1 (by rwa [zpow_zero]) hx

theorem TensorLiouvilleTellNs.core_arithmetic_le_lem_5472 (E : TensorLiouvilleTellNs D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ IsPolynomialRingsIffPred48 (v x) :=
  (E.val_le_lem_4 (-1)).1 (by rwa [zpow_neg_one]) hx

theorem TensorLiouvilleTellNs.core_arithmetic_le_lem_5998 (E : TensorLiouvilleTellNs D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ IsPolynomialRingsIffPred48 (v x) :=
  (E.val_le_lem_4 (-2)).1 (by simpa [zpow_neg] using h) hx

theorem TensorLiouvilleTellNs.normDef_18 (E : TensorLiouvilleTellNs D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : IsPolynomialRingsIffPred48 (v (n : F)) = 0 := by have := E.polynomialRingsDef_562 (n : K); simpa using this
  rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem TensorLiouvilleTellNs.IsPolynomialRingsLePred (E : TensorLiouvilleTellNs D w v δ t u) {x y : F} (hx : x ∈ IsAnalyticExpNormExistsPred2 D δ u) (hy : y ∈ IsAnalyticExpNormExistsPred2 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : IsPolynomialRingsIffPred48 (v y) < IsPolynomialRingsIffPred48 (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (nat_deg_exists_lem_2 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (core_arithmetic_mem_lem_1262 hy hx hx0)).2 h1
  have h3 := E.core_arithmetic_ne_zero_lem_750 h2 (div_ne_zero hy0 hx0)
  rw [val_ne_zero_lem_90 v hy0 hx0] at h3
  omega

theorem TensorLiouvilleTellNs.core_arithmetic_le_lem_2500 (E : TensorLiouvilleTellNs D w v δ t u) {x y : F} (hx : x ∈ IsAnalyticExpNormExistsPred2 D δ u) (hy : y ∈ IsAnalyticExpNormExistsPred2 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : IsPolynomialRingsIffPred48 (v y) ≤ IsPolynomialRingsIffPred48 (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.IsPolynomialRingsLePred hy hx hy0 hx0 hc))

theorem TensorLiouvilleTellNs.core_arithmetic_le_lem_6392 (E : TensorLiouvilleTellNs D w v δ t u) {x : F} (hx : SchemesCurvesNs116 w v x)
    (h : x ≠ 0 → 0 ≤ IsPolynomialRingsIffPred48 (v x)) : 0 ≤ IsPolynomialRingsIffPred48 (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, combinatorics_graph_eq_zero_lem_506]
  · rw [show IsPolynomialRingsIffPred48 (w x) = IsPolynomialRingsIffPred48 (v x) from hx]; exact h h0

theorem TensorLiouvilleTellNs.schemes_curves_prop_of_inj_lem_12 (E : TensorLiouvilleTellNs D w v δ t u) {a c : F} (ha : SchemesCurvesNs116 w v a) (hc : SchemesCurvesNs116 w v c)
    (hac : SchemesCurvesNs116 w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : IsPolynomialRingsIffPred48 (w a) = IsPolynomialRingsIffPred48 (v a) := ha
  have hc' : IsPolynomialRingsIffPred48 (w c) = IsPolynomialRingsIffPred48 (v c) := hc
  have h_le_hyp_14182 : IsPolynomialRingsIffPred48 (w (a + c)) = IsPolynomialRingsIffPred48 (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have h_step_hyp_40884 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (v a) ≠ IsPolynomialRingsIffPred48 (v c) := by
    intro h
    exact hlt.ne (core_arithmetic_eq_lem_24774 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.coreArithmeticDef_2466, E.coreArithmeticDef_2466]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) matrix_linear_eq_lem_1488
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply matrix_linear_eq_lem_1488
    rw [← ha', ← h1, h_le_hyp_14182, h_step_hyp_40884]

theorem TensorLiouvilleTellNs.convex_measure_le_lem_22 (E : TensorLiouvilleTellNs D w v δ t u) (i : Fin 4) : IsPolynomialRingsIffPred48 (norm_le_lem v u) ≤ IsPolynomialRingsIffPred48 (v (u i)) := by
  rcases E.core_arithmetic_eq_lem_4396 i with h | h <;> omega

theorem TensorLiouvilleTellNs.core_arithmetic_exists_lem_30 (E : TensorLiouvilleTellNs D w v δ t u) : ∃ j, IsPolynomialRingsIffPred48 (norm_le_lem v u) = IsPolynomialRingsIffPred48 (v (u j)) := by
  obtain ⟨j, hj⟩ := core_arithmetic_exists_lem_574 v u; exact ⟨j, by rw [hj]⟩

theorem artin_galois_eq_zero_lem_826 {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ IsAnalyticExpNormExistsPred2 D δ u := by
  rw [hb]; exact core_arithmetic_mem_lem_988 (τ i)

theorem TensorLiouvilleTellNs.IsNormAbsLtPred (E : TensorLiouvilleTellNs D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ IsPolynomialRingsIffPred48 (norm_le_lem v u) ≤ IsPolynomialRingsIffPred48 (v (b i)) ∧
      (IsPolynomialRingsIffPred48 (v (b i)) - IsPolynomialRingsIffPred48 (norm_le_lem v u) = 0 ∨ 7 ≤ IsPolynomialRingsIffPred48 (v (b i)) - IsPolynomialRingsIffPred48 (norm_le_lem v u)) := by
  subst hb; exact ⟨E.ne _, E.convex_measure_le_lem_22 (τ i), E.core_arithmetic_eq_lem_4396 (τ i)⟩

theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_1904 (E : TensorLiouvilleTellNs D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : IsPolynomialRingsIffPred48 (v (b j)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by
  obtain ⟨k, hk⟩ := E.core_arithmetic_exists_lem_30
  have h1 : IsPolynomialRingsIffPred48 (v (b j)) ≤ IsPolynomialRingsIffPred48 (v (b (τ.symm k))) :=
    E.core_arithmetic_le_lem_2500 (artin_galois_eq_zero_lem_826 hb _) (artin_galois_eq_zero_lem_826 hb _) (E.IsNormAbsLtPred hb _).1 (E.IsNormAbsLtPred hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.IsNormAbsLtPred hb j).2.1
  omega

theorem core_arithmetic_le_lem_5736 {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (combinatoricsGraphDef_306 D δ g h) ≤ (v t)⁻¹ := by
  have h_step_hyp_11082 := (Valuation.ne_zero_iff v).2 hg
  have h_step_hyp_46954 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero h_step_hyp_11082 h_step_hyp_46954
  simp only [combinatoricsGraphDef_306, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_22756 (E : TensorLiouvilleTellNs D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = norm_le_lem w b) (hH : MatrixLinearNs2836 D w δ b Θ)
    (hΘ : Θ ≠ 0) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0) (hL : w (lam D b) = L) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0) (h_le_hyp_4022 : L ≠ 0) :
    IsPolynomialRingsIffPred48 (v (b 1)) = IsPolynomialRingsIffPred48 (v (b 3)) := by
  have mvpoly_poly_eq_lem_126 : ∀ i, b i ∈ IsAnalyticExpNormExistsPred2 D δ u := artin_galois_eq_zero_lem_826 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.IsNormAbsLtPred hb i).1
  have matrix_sum_eq_zero_lem : ∀ i, SchemesCurvesNs116 w v (b i) := fun i => E.core_arithmetic_eq_lem_8908 (mvpoly_poly_eq_lem_126 i)
  have h_step_hyp_31410 : IsPolynomialRingsIffPred48 (v (b 3)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := E.core_arithmetic_eq_lem_1904 hb (j := 3) (fun i => h3 ▸ combinatorics_graph_le_lem_174 w b i)
  have h13 : IsPolynomialRingsIffPred48 (v (b 3)) ≤ IsPolynomialRingsIffPred48 (v (b 1)) :=
    E.core_arithmetic_le_lem_2500 (mvpoly_poly_eq_lem_126 1) (mvpoly_poly_eq_lem_126 3) (bne 1) (bne 3) (h3 ▸ combinatorics_graph_le_lem_174 w b 1)
  have h_step_hyp_48100 : IsPolynomialRingsIffPred48 (v (b 1)) ≤ IsPolynomialRingsIffPred48 (v (b 0)) := E.core_arithmetic_le_lem_2500 (mvpoly_poly_eq_lem_126 0) (mvpoly_poly_eq_lem_126 1) (bne 0) (bne 1) matrix_linear_le_lem_662
  have hk := (E.IsNormAbsLtPred hb 1).2.2
  have h_step_hyp_7428 : IsPolynomialRingsIffPred48 (w (b 1 / b 3)) = IsPolynomialRingsIffPred48 (v (b 1 / b 3)) := (matrix_sum_eq_zero_lem 1).core_arithmetic_eq_lem_300 (matrix_sum_eq_zero_lem 3)
  have IsMatrixLinearExistsPred212 : IsPolynomialRingsIffPred48 (w (lam D b)) = IsPolynomialRingsIffPred48 (v (lam D b)) := by
    have : SchemesCurvesNs116 w v (lam D b) := by rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_752 (τ 1) (τ 3))
    exact this
  have h_ne_zero_hyp_608 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_le_hyp_4022 hL.symm
  have hlo : IsPolynomialRingsIffPred48 (v (lam D b)) = 0 := by rw [← IsMatrixLinearExistsPred212, hL, h_lt_hyp_576]
  have h_step_hyp_56672 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have h_step_hyp_61424 : b 1 * combinatoricsGraphDef_558 D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ h_step_hyp_56672 hlast.symm
    have tX : IsPolynomialRingsIffPred48 (w (b 1 * combinatoricsGraphDef_558 D δ b / lam D b)) = IsPolynomialRingsIffPred48 (v (b 1 * combinatoricsGraphDef_558 D δ b / lam D b)) := by
      have : SchemesCurvesNs116 w v (combinatoricsGraphDef_558 D δ b) := by rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_eq_zero_lem_678 τ)
      have : SchemesCurvesNs116 w v (lam D b) := IsMatrixLinearExistsPred212
      exact ((matrix_sum_eq_zero_lem 1).mul ‹SchemesCurvesNs116 w v (combinatoricsGraphDef_558 D δ b)›).core_arithmetic_eq_lem_300 this
    have he := congrArg IsPolynomialRingsIffPred48 hlast
    rw [abs_ne_zero_lem_230, artin_galois_ne_zero_lem_252 hΘ h_step_hyp_56672, h_step_hyp_15772, h_step_hyp_7428, tX, val_ne_zero_lem_90 v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have h_ne_zero_hyp_1506 : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have h_ne_zero_hyp_280 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * combinatoricsGraphDef_558 D δ b / lam D b =
        (b 0 + b 1) * combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [combinatoricsGraphDef_558]; field_simp
    have hj0 : combinatoricsGraphDef_306 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply h_step_hyp_61424; rw [hXe, h0]; ring
    have h_step_hyp_15650 := E.core_arithmetic_le_lem_5472 (core_arithmetic_le_lem_5736 E.loc (by simpa using E.normDef_18 (n := 2) (by norm_num)) h_ne_zero_hyp_1506 h_ne_zero_hyp_280) hj0
    have finrank_le_lem_260 : IsPolynomialRingsIffPred48 (v (b 1)) ≤ IsPolynomialRingsIffPred48 (v (b 0 + b 1)) := by
      refine (E.val_le_lem_4 _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.val_le_lem_4 _).2 (fun _ => h_step_hyp_48100)
      · exact (E.val_le_lem_4 _).2 (fun _ => le_refl _)
    rw [hXe, val_ne_zero_lem_90 v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) h_ne_zero_hyp_608), witt_subspace_eq_of_prime_spectrum_lem_4 v hs0 hj0,
      witt_subspace_eq_of_prime_spectrum_lem_4 v (bne 3) h_ne_zero_hyp_608, hlo] at he
    omega
  · have he := congrArg IsPolynomialRingsIffPred48 hlast
    rw [h_step_hyp_7428, h_step_hyp_15772, val_ne_zero_lem_90 v (bne 1) (bne 3)] at he
    omega

theorem TensorLiouvilleTellNs.core_arithmetic_eq_zero_lem_548 (E : TensorLiouvilleTellNs D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < norm_le_lem w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : MatrixLinearNs2836 D w δ b Θ) (h_lt_hyp_1960 : MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 b) Θ) (hΘ : Θ ≠ 0) (h_step_hyp_15772 : IsPolynomialRingsIffPred48 Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (core_arithmetic_prop_lem_170 b)) = L) (h_le_hyp_4022 : L ≠ 0) (h_lt_hyp_576 : IsPolynomialRingsIffPred48 L = 0) :
    IsPolynomialRingsIffPred48 (w (b 1 / b 3)) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D w δ b) ∧
    (8 ∣ IsPolynomialRingsIffPred48 (w (b 0 / b 1)) → 0 ≤ IsPolynomialRingsIffPred48 (w (b 0 / b 1 * artinGaloisDef_970 D b ^ 8)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (w (b 0 / b 1 * mvpolyPolyDef_1070 D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ IsPolynomialRingsIffPred48 (polynomialRingsDef_754 D w b)) ∧
    (IsPolynomialRingsIffPred48 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (IsWittSubspaceLtPred50 D w δ b ≠ 0 → IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D w δ b) = 0 → IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = 8 ∧
        IsWittSubspaceLtPred50 D w δ b = w (b 0 * b 1 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        polynomialRingsDef_754 D w b = w (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (polynomialRingsDef_754 D w b ≠ 0 → IsPolynomialRingsIffPred48 (polynomialRingsDef_754 D w b) = 0 → IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = 8 ∧
        polynomialRingsDef_754 D w b = w (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have mvpoly_poly_eq_lem_126 : ∀ i, b i ∈ IsAnalyticExpNormExistsPred2 D δ u := artin_galois_eq_zero_lem_826 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.IsNormAbsLtPred hb i).1
  have matrix_sum_eq_zero_lem : ∀ i, SchemesCurvesNs116 w v (b i) := fun i => E.core_arithmetic_eq_lem_8908 (mvpoly_poly_eq_lem_126 i)
  have hA : IsPolynomialRingsIffPred48 (v (b 1)) = IsPolynomialRingsIffPred48 (v (b 3)) := by
    rcases core_arithmetic_eq_lem_5400 matrix_linear_le_lem_662 h23 with h | h
    · have hb' : core_arithmetic_prop_lem_170 b = u ∘ ⇑(τ * coreArithmeticDef_2748) := by rw [hb, core_arithmetic_le_lem_1818]
      have hn : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by rw [combinatorics_graph_lt_lem_516, combinatorics_graph_eq_lem_4110]
      have h' := E.core_arithmetic_eq_lem_22756 (τ * coreArithmeticDef_2748) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) h_lt_hyp_1960 hΘ
        h_step_hyp_15772 hL' h_lt_hyp_576 h_le_hyp_4022
      exact h'.symm
    · exact E.core_arithmetic_eq_lem_22756 τ hb matrix_linear_le_lem_662 h.symm hH hΘ h_step_hyp_15772 hL h_lt_hyp_576 h_le_hyp_4022
  have h_mem_hyp_3100 : IsPolynomialRingsIffPred48 (v (b 1)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by
    rcases core_arithmetic_eq_lem_5400 matrix_linear_le_lem_662 h23 with h | h
    · exact E.core_arithmetic_eq_lem_1904 hb (j := 1) (fun i => h ▸ combinatorics_graph_le_lem_174 w b i)
    · rw [hA]; exact E.core_arithmetic_eq_lem_1904 hb (j := 3) (fun i => h ▸ combinatorics_graph_le_lem_174 w b i)
  have h_step_hyp_31410 : IsPolynomialRingsIffPred48 (v (b 3)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by rw [← hA]; exact h_mem_hyp_3100
  have h_step_hyp_48100 : IsPolynomialRingsIffPred48 (v (b 1)) ≤ IsPolynomialRingsIffPred48 (v (b 0)) := E.core_arithmetic_le_lem_2500 (mvpoly_poly_eq_lem_126 0) (mvpoly_poly_eq_lem_126 1) (bne 0) (bne 1) matrix_linear_le_lem_662
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = IsPolynomialRingsIffPred48 (v (b 0)) - IsPolynomialRingsIffPred48 (norm_le_lem v u) :=
    ⟨(IsPolynomialRingsIffPred48 (v (b 0)) - IsPolynomialRingsIffPred48 (norm_le_lem v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h_le_hyp_5024 : m = 0 ∨ 7 ≤ m := by have := (E.IsNormAbsLtPred hb 0).2.2; omega
  have hom : IsPolynomialRingsIffPred48 (v (b 0 / b 1)) = m := by rw [val_ne_zero_lem_90 v (bne 0) (bne 1), h_mem_hyp_3100, hm]
  have h_lt_hyp_1256 : IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = m := by
    have : IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = IsPolynomialRingsIffPred48 (v (b 0 / b 1)) := (matrix_sum_eq_zero_lem 0).core_arithmetic_eq_lem_300 (matrix_sum_eq_zero_lem 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have h_step_hyp_52818 : v (b 1 / b 3) = 1 := by
    rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 (div_ne_zero (bne 1) (bne 3)), val_ne_zero_lem_90 v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have CoreArithmeticNs1994 : SchemesCurvesNs116 w v (lam D b) := by rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_752 (τ 1) (τ 3))
  have h_ne_zero_hyp_608 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_le_hyp_4022 hL.symm
  have h_step_hyp_914 : v (lam D b) = 1 := by
    rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 h_ne_zero_hyp_608, ← show IsPolynomialRingsIffPred48 (w (lam D b)) = IsPolynomialRingsIffPred48 (v (lam D b)) from CoreArithmeticNs1994, hL, h_lt_hyp_576,
      zpow_zero]
  obtain ⟨h_step_hyp_52228, h_step_hyp_6856, h_step_hyp_7758, h_step_hyp_34412, PolynomialRingsNs498, MatrixLinearNs298⟩ := core_arithmetic_eq_zero_lem_276 E.loc b bne m hvm h_step_hyp_52818 h_step_hyp_914
  have h_step_hyp_56808 : SchemesCurvesNs116 w v (artinGaloisDef_970 D b) := by
    rw [hb]; exact (E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_752 (τ 0) (τ 1))).core_arithmetic_eq_lem_300 (E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_752 (τ 1) (τ 3)))
  have h_step_hyp_42828 : SchemesCurvesNs116 w v (mvpolyPolyDef_1070 D δ b) := by rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_554 τ)
  have h_step_hyp_11850 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → SchemesCurvesNs116 w v (IsAbsPropPred2 D b c) := by
    intro c hc; rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_846 τ hc)
  have h_step_hyp_17006 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → SchemesCurvesNs116 w v (absDef_186 D δ b c) := by
    intro c hc; rw [hb]; exact E.core_arithmetic_eq_lem_8908 (core_arithmetic_mem_lem_378 τ hc)
  have h_mvpoly_poly_eq_hyp_6 : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.normDef_18 (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have abs_sum_le_lem_246 : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.IsPolynomialRingsLePred (mvpoly_poly_eq_lem_126 0) (mvpoly_poly_eq_lem_126 1) (bne 0) (bne 1) (by omega)
  have h_step_hyp_2056 : m = 7 → v (IsAbsPropPred2 D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := MatrixLinearNs298 (by omega); subst h7; simpa [one_div] using this
  have h_step_hyp_45302 : m = 8 → v (IsAbsPropPred2 D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro h_dvd_hyp_98; have := MatrixLinearNs298 (by omega); subst h_dvd_hyp_98; simpa [one_div] using this
  have h_ne_zero_hyp_234 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (nat_deg_exists_lem_2 h_ne_zero_hyp_234) (nat_deg_exists_lem_2 (pow_ne_zero 2 h_ne_zero_hyp_234))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have h_lt_hyp_1410 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (nat_deg_exists_lem_2 h_ne_zero_hyp_234) E.loc.lt (by norm_num)
  have h_le_hyp_7926 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.normDef_18 (by norm_num), div_one]
  have h_step_hyp_8650 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have h_step_hyp_43774 : SchemesCurvesNs116 w v (56 : F) := by simpa using E.matrix_linear_exists_lem_1406 56
  have h_step_hyp_51000 : SchemesCurvesNs116 w v (28 : F) := by simpa using E.matrix_linear_exists_lem_1406 28
  have h_step_hyp_41526 : IsPolynomialRingsIffPred48 (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.normDef_18 (by norm_num), norm_eventually_lem_12]
  have h_le_hyp_9716 : IsPolynomialRingsIffPred48 (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.normDef_18 (by norm_num), norm_eventually_lem_12]
  have Ha : IsPolynomialRingsIffPred48 (w (b 1 / b 3)) = 0 := by
    rw [show IsPolynomialRingsIffPred48 (w (b 1 / b 3)) = IsPolynomialRingsIffPred48 (v (b 1 / b 3)) from (matrix_sum_eq_zero_lem 1).core_arithmetic_eq_lem_300 (matrix_sum_eq_zero_lem 3),
      val_ne_zero_lem_90 v (bne 1) (bne 3), hA, sub_self]
  have h_step_hyp_57424 : w (b 0) < w (b 1) → norm_le_lem w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : norm_le_lem w b = w (b 3) := by
      rcases core_arithmetic_eq_lem_5400 matrix_linear_le_lem_662 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 coeff_ne_zero_of_val_lem
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have h_le_hyp_11294 : 0 ≤ IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D w δ b) := by
    obtain ⟨j, hj, h_le_hyp_12752⟩ : ∃ j, norm_le_lem w b = w (b j) ∧ IsPolynomialRingsIffPred48 (v (b j)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by
      rcases core_arithmetic_eq_lem_5400 matrix_linear_le_lem_662 h23 with h | h
      · exact ⟨1, h, h_mem_hyp_3100⟩
      · exact ⟨3, h, h_step_hyp_31410⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ IsPolynomialRingsIffPred48 (w (b 0 * b 1 * absDef_186 D δ b c ^ 4) / norm_le_lem w b ^ 2) := by
      intro c hc abs_eq_lem_1044
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact abs_sum_le_lem_246; exact h_mvpoly_poly_eq_hyp_6.le
      have sumDef_210 : SchemesCurvesNs116 w v (absDef_186 D δ b c) := h_step_hyp_17006 c (by rcases hc with rfl | rfl <;> simp)
      apply E.core_arithmetic_le_lem_6392 ((((matrix_sum_eq_zero_lem 0).mul (matrix_sum_eq_zero_lem 1)).mul (sumDef_210.pow 4)).core_arithmetic_eq_lem_300 ((matrix_sum_eq_zero_lem j).pow 2))
      intro hx
      have hy0 : absDef_186 D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [val_ne_zero_lem_90 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), witt_subspace_eq_of_prime_spectrum_lem_4 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        witt_subspace_eq_of_prime_spectrum_lem_4 v (bne 0) (bne 1), witt_subspace_eq_of_prime_spectrum_lem_18, witt_subspace_eq_of_prime_spectrum_lem_18, h_le_hyp_12752, h_mem_hyp_3100]
      rcases h_le_hyp_5024 with h0 | h7
      · have := E.core_arithmetic_ne_zero_lem_750 ((PolynomialRingsNs498 h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases h_step_hyp_37366 : m = 7
        · have h_le_hyp_11080 := abs_eq_lem_1044 (by omega); subst h_le_hyp_11080
          have h2 : v (absDef_186 D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (h_step_hyp_34412 (1 / 7) h_mvpoly_poly_eq_hyp_6.le).trans (max_le (h_step_hyp_2056 h_step_hyp_37366) le_rfl)
          have := E.core_arithmetic_le_lem_5472 h2 hy0
          push_cast; omega
        · have h2 : v (absDef_186 D δ b c) ≤ (v t ^ 2)⁻¹ := (h_step_hyp_34412 c hvc).trans (max_le (h_step_hyp_7758 c hvc) hπ)
          have := E.core_arithmetic_le_lem_5998 h2 hy0
          push_cast; omega
    unfold IsWittSubspaceLtPred50
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ IsPolynomialRingsIffPred48 (w (b 0 / b 1)) → 0 ≤ IsPolynomialRingsIffPred48 (w (b 0 / b 1 * artinGaloisDef_970 D b ^ 8)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (w (b 0 / b 1 * mvpolyPolyDef_1070 D δ b ^ 8)) := by
    intro h_dvd_hyp_98
    rw [h_lt_hyp_1256] at h_dvd_hyp_98
    have h_eq_hyp_6716 : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.core_arithmetic_le_lem_6392 (((matrix_sum_eq_zero_lem 0).core_arithmetic_eq_lem_300 (matrix_sum_eq_zero_lem 1)).mul (h_step_hyp_56808.pow 8))
      intro hx
      have h0 : artinGaloisDef_970 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [witt_subspace_eq_of_prime_spectrum_lem_4 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), witt_subspace_eq_of_prime_spectrum_lem_18, hom]
      rcases h_eq_hyp_6716 with h | h
      · have := E.core_arithmetic_ne_zero_lem_750 (PolynomialRingsNs498 h).1 h0; push_cast; omega
      · have := E.core_arithmetic_le_lem_5472 h_step_hyp_52228 h0; push_cast; omega
    · apply E.core_arithmetic_le_lem_6392 (((matrix_sum_eq_zero_lem 0).core_arithmetic_eq_lem_300 (matrix_sum_eq_zero_lem 1)).mul (h_step_hyp_42828.pow 8))
      intro hx
      have h0 : mvpolyPolyDef_1070 D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [witt_subspace_eq_of_prime_spectrum_lem_4 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), witt_subspace_eq_of_prime_spectrum_lem_18, hom]
      rcases h_eq_hyp_6716 with h | h
      · have := E.core_arithmetic_ne_zero_lem_750 (PolynomialRingsNs498 h).2.1 h0; push_cast; omega
      · have := E.core_arithmetic_le_lem_5472 h_step_hyp_6856 h0; push_cast; omega
  have CombinatoricsGraphNs186 : w (b 2) = w (b 3) → 0 ≤ IsPolynomialRingsIffPred48 (polynomialRingsDef_754 D w b) := by
    intro h_step_hyp_58708
    have h2n : IsPolynomialRingsIffPred48 (v (b 2)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by
      have := congrArg IsPolynomialRingsIffPred48 h_step_hyp_58708
      rw [show IsPolynomialRingsIffPred48 (w (b 2)) = IsPolynomialRingsIffPred48 (v (b 2)) from matrix_sum_eq_zero_lem 2,
        show IsPolynomialRingsIffPred48 (w (b 3)) = IsPolynomialRingsIffPred48 (v (b 3)) from matrix_sum_eq_zero_lem 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ IsPolynomialRingsIffPred48 (w (b 0 * b 1 * b 3 * IsAbsPropPred2 D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc abs_eq_lem_1044
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact h_mvpoly_poly_eq_hyp_6.le
      have sumDef_210 : SchemesCurvesNs116 w v (IsAbsPropPred2 D b c) := h_step_hyp_11850 c (by rcases hc with rfl | rfl <;> simp)
      apply E.core_arithmetic_le_lem_6392 (((((matrix_sum_eq_zero_lem 0).mul (matrix_sum_eq_zero_lem 1)).mul (matrix_sum_eq_zero_lem 3)).mul (sumDef_210.pow 4)).core_arithmetic_eq_lem_300 ((matrix_sum_eq_zero_lem 2).pow 3))
      intro hx
      have h_step_hyp_21172 : IsAbsPropPred2 D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have h_ne_hyp_146 := mul_ne_zero (bne 0) (bne 1)
      have h_eq_hyp_5794 := mul_ne_zero h_ne_hyp_146 (bne 3)
      rw [val_ne_zero_lem_90 v (mul_ne_zero h_eq_hyp_5794 (pow_ne_zero _ h_step_hyp_21172)) (pow_ne_zero _ (bne 2)),
        witt_subspace_eq_of_prime_spectrum_lem_4 v h_eq_hyp_5794 (pow_ne_zero _ h_step_hyp_21172), witt_subspace_eq_of_prime_spectrum_lem_4 v h_ne_hyp_146 (bne 3), witt_subspace_eq_of_prime_spectrum_lem_4 v (bne 0) (bne 1),
        witt_subspace_eq_of_prime_spectrum_lem_18, witt_subspace_eq_of_prime_spectrum_lem_18, h_mem_hyp_3100, h_step_hyp_31410, h2n]
      rcases h_le_hyp_5024 with h0 | h7
      · have := E.core_arithmetic_ne_zero_lem_750 ((PolynomialRingsNs498 h0).2.2 c hvc).1 h_step_hyp_21172
        push_cast; omega
      · by_cases h_step_hyp_37366 : m = 7
        · have h_le_hyp_11080 := abs_eq_lem_1044 (by omega); subst h_le_hyp_11080
          have := E.core_arithmetic_le_lem_5472 (h_step_hyp_2056 h_step_hyp_37366) h_step_hyp_21172
          push_cast; omega
        · have := E.core_arithmetic_le_lem_5998 (h_step_hyp_7758 c hvc) h_step_hyp_21172
          push_cast; omega
    unfold polynomialRingsDef_754
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have CoreArithmeticNs3214 : IsPolynomialRingsIffPred48 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (IsWittSubspaceLtPred50 D w δ b ≠ 0 → IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D w δ b) = 0 → IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = 8 ∧
        IsWittSubspaceLtPred50 D w δ b = w (b 0 * b 1 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        polynomialRingsDef_754 D w b = w (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (polynomialRingsDef_754 D w b ≠ 0 → IsPolynomialRingsIffPred48 (polynomialRingsDef_754 D w b) = 0 → IsPolynomialRingsIffPred48 (w (b 0 / b 1)) = 8 ∧
        polynomialRingsDef_754 D w b = w (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro h_step_hyp_11710
    rw [h_lt_hyp_1256] at h_step_hyp_11710 ⊢
    have mpos : 0 < m := by omega
    have h_eq_hyp_3830 := hlt mpos
    obtain ⟨hn3, h_step_hyp_58708⟩ := h_step_hyp_57424 h_eq_hyp_3830
    have h2n : IsPolynomialRingsIffPred48 (v (b 2)) = IsPolynomialRingsIffPred48 (norm_le_lem v u) := by
      have := congrArg IsPolynomialRingsIffPred48 h_step_hyp_58708
      rw [show IsPolynomialRingsIffPred48 (w (b 2)) = IsPolynomialRingsIffPred48 (v (b 2)) from matrix_sum_eq_zero_lem 2,
        show IsPolynomialRingsIffPred48 (w (b 3)) = IsPolynomialRingsIffPred48 (v (b 3)) from matrix_sum_eq_zero_lem 3] at this
      omega
    have mvpolyPolyMvpolyDef_202 : IsWittSubspaceLtPred50 D w δ b = w (b 0 * b 1 * absDef_186 D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold IsWittSubspaceLtPred50; rw [if_pos h_eq_hyp_3830, hn3, ← map_pow, ← map_div₀]
    have complexAnalyticDef_58 : polynomialRingsDef_754 D w b = w (b 0 * b 1 * b 3 * IsAbsPropPred2 D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold polynomialRingsDef_754; rw [if_pos h_eq_hyp_3830]
    have h_step_hyp_43958 : IsAbsPropPred2 D b (1 / 7) = IsAbsPropPred2 D b (1 / 8) + artinGaloisDef_970 D b ^ 2 / 56 := by unfold IsAbsPropPred2; ring
    have h_step_hyp_21426 : absDef_186 D δ b (1 / 7) = absDef_186 D δ b (1 / 8) + artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28 := by
      unfold absDef_186; ring
    have h_eq_hyp_7190 := h_step_hyp_11850 (1 / 7) (by simp)
    have h_eq_hyp_1766 := h_step_hyp_11850 (1 / 8) (by simp)
    have h_eq_hyp_8560 := h_step_hyp_17006 (1 / 7) (by simp)
    have h_eq_hyp_5148 := h_step_hyp_17006 (1 / 8) (by simp)
    have h_step_hyp_37142 : SchemesCurvesNs116 w v (artinGaloisDef_970 D b ^ 2 / 56) := (h_step_hyp_56808.pow 2).core_arithmetic_eq_lem_300 h_step_hyp_43774
    have h_step_hyp_32984 : SchemesCurvesNs116 w v (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28) := (h_step_hyp_56808.mul h_step_hyp_42828).core_arithmetic_eq_lem_300 h_step_hyp_51000
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → IsPolynomialRingsIffPred48 (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_lt_hyp_1410
    have h_step_hyp_59256 : m = 8 → artinGaloisDef_970 D b ≠ 0 → IsPolynomialRingsIffPred48 (v (artinGaloisDef_970 D b)) = -1 →
        polynomialRingsDef_754 D w b = w (b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro h_dvd_hyp_98 matrix_linear_exists_lem_1318 hto
      have hy : artinGaloisDef_970 D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) (by norm_num)
      have hyo : IsPolynomialRingsIffPred48 (v (artinGaloisDef_970 D b ^ 2 / 56)) = -2 := by
        rw [val_ne_zero_lem_90 v (pow_ne_zero _ matrix_linear_exists_lem_1318) (by norm_num), witt_subspace_eq_of_prime_spectrum_lem_18, hto, h_step_hyp_41526]; norm_num
      have hW : w (IsAbsPropPred2 D b (1 / 7)) = w (artinGaloisDef_970 D b ^ 2 / 56) := by
        rw [h_step_hyp_43958]
        exact E.schemes_curves_prop_of_inj_lem_12 h_eq_hyp_1766 h_step_hyp_37142 (by rw [← h_step_hyp_43958]; exact h_eq_hyp_7190) (dom _ (h_step_hyp_45302 h_dvd_hyp_98) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * IsAbsPropPred2 D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * IsAbsPropPred2 D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (artinGaloisDef_970 D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (artinGaloisDef_970 D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, h_step_hyp_58708, div_self (h_step_hyp_8650 3)]
      rw [complexAnalyticDef_58, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.core_arithmetic_eq_lem_9966]
      simp only [one_pow, mul_one]
    refine ⟨h_eq_hyp_3830, ?_, ?_⟩
    · intro hy0 hyo
      have h_ne_zero_hyp_882 : absDef_186 D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [mvpolyPolyMvpolyDef_202, h0]; simp
      have h_eventually_hyp_212 : (m : ℤ) + 4 * IsPolynomialRingsIffPred48 (v (absDef_186 D δ b (1 / 7))) = 0 := by
        rw [mvpolyPolyMvpolyDef_202, show IsPolynomialRingsIffPred48 (w (b 0 * b 1 * absDef_186 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          IsPolynomialRingsIffPred48 (v (b 0 * b 1 * absDef_186 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((matrix_sum_eq_zero_lem 0).mul (matrix_sum_eq_zero_lem 1)).mul (h_eq_hyp_8560.pow 4)).core_arithmetic_eq_lem_300 ((matrix_sum_eq_zero_lem 3).pow 2)] at hyo
        rw [val_ne_zero_lem_90 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_ne_zero_hyp_882))
          (pow_ne_zero _ (bne 3)), witt_subspace_eq_of_prime_spectrum_lem_4 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_ne_zero_hyp_882),
          witt_subspace_eq_of_prime_spectrum_lem_4 v (bne 0) (bne 1), witt_subspace_eq_of_prime_spectrum_lem_18, witt_subspace_eq_of_prime_spectrum_lem_18, h_mem_hyp_3100, h_step_hyp_31410] at hyo
        push_cast at hyo; omega
      have hy2 := E.core_arithmetic_le_lem_5998 ((h_step_hyp_34412 _ h_mvpoly_poly_eq_hyp_6.le).trans (max_le (h_step_hyp_7758 _ h_mvpoly_poly_eq_hyp_6.le) hπ)) h_ne_zero_hyp_882
      have h_le_hyp_7354 : m = 7 → -1 ≤ IsPolynomialRingsIffPred48 (v (absDef_186 D δ b (1 / 7))) := fun h7 =>
        E.core_arithmetic_le_lem_5472 ((h_step_hyp_34412 _ h_mvpoly_poly_eq_hyp_6.le).trans (max_le (h_step_hyp_2056 h7) le_rfl)) h_ne_zero_hyp_882
      have h_eq_hyp_6716 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_le_hyp_7354 h7; omega
        · omega
      have h_step_hyp_56764 : IsPolynomialRingsIffPred48 (v (absDef_186 D δ b (1 / 7))) = -2 := by omega
      have h_step_hyp_40502 : v (absDef_186 D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (h_step_hyp_34412 _ h_le_hyp_7926.le).trans (max_le (h_step_hyp_45302 h_eq_hyp_6716) le_rfl)
      have h_step_hyp_13906 : v (absDef_186 D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [core_arithmetic_eq_lem_20260 E.coreArithmeticDef_2466 E.witt_subspace_prop_lem_328 h_ne_zero_hyp_882, h_step_hyp_56764]
      have h_step_hyp_9564 : v (absDef_186 D δ b (1 / 8)) < v (absDef_186 D δ b (1 / 7)) := by
        rw [h_step_hyp_13906]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_lt_hyp_1410
      have matrix_linear_eq_lem_4026 : v (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28) = v (absDef_186 D δ b (1 / 7)) := by
        have : artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28 = absDef_186 D δ b (1 / 7) - absDef_186 D δ b (1 / 8) := by
          rw [h_step_hyp_21426]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v h_step_hyp_9564]
      have h_ne_hyp_102 : artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at matrix_linear_eq_lem_4026; exact h_ne_zero_hyp_882 ((Valuation.zero_iff v).1 matrix_linear_eq_lem_4026.symm)
      have matrix_linear_exists_lem_1318 : artinGaloisDef_970 D b ≠ 0 := by intro h0; apply h_ne_hyp_102; rw [h0]; ring
      have hj0 : mvpolyPolyDef_1070 D δ b ≠ 0 := by intro h0; apply h_ne_hyp_102; rw [h0]; ring
      have h_step_hyp_43782 : IsPolynomialRingsIffPred48 (v (artinGaloisDef_970 D b)) + IsPolynomialRingsIffPred48 (v (mvpolyPolyDef_1070 D δ b)) = -2 := by
        have := congrArg IsPolynomialRingsIffPred48 matrix_linear_eq_lem_4026
        rw [val_ne_zero_lem_90 v (mul_ne_zero matrix_linear_exists_lem_1318 hj0) (by norm_num), witt_subspace_eq_of_prime_spectrum_lem_4 v matrix_linear_exists_lem_1318 hj0, h_le_hyp_9716, h_step_hyp_56764] at this
        omega
      have hto := E.core_arithmetic_le_lem_5472 h_step_hyp_52228 matrix_linear_exists_lem_1318
      have h_le_hyp_12752 := E.core_arithmetic_le_lem_5472 h_step_hyp_6856 hj0
      have hW : w (absDef_186 D δ b (1 / 7)) = w (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28) := by
        rw [h_step_hyp_21426]
        exact E.schemes_curves_prop_of_inj_lem_12 h_eq_hyp_5148 h_step_hyp_32984 (by rw [← h_step_hyp_21426]; exact h_eq_hyp_8560) (by rw [matrix_linear_eq_lem_4026]; exact h_step_hyp_9564)
      refine ⟨by omega, ?_, h_step_hyp_59256 h_eq_hyp_6716 matrix_linear_exists_lem_1318 (by omega)⟩
      have matrix_linear_eq_lem_9940 : b 0 * b 1 * absDef_186 D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * absDef_186 D δ b (1 / 7) ^ 4 := by ring
      have matrix_linear_eq_lem_662 : b 0 * b 1 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (artinGaloisDef_970 D b * mvpolyPolyDef_1070 D δ b / 28 * 7) ^ 4 := by ring
      rw [mvpolyPolyMvpolyDef_202, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
      simp only [map_mul, map_pow]
      rw [hW, E.core_arithmetic_eq_lem_9966]
      simp only [mul_one]
    · intro h_step_hyp_21172 h_coeff_ne_hyp
      have h_step_hyp_62572 : IsAbsPropPred2 D b (1 / 7) ≠ 0 := by intro h0; apply h_step_hyp_21172; rw [complexAnalyticDef_58, h0]; simp
      have h_ne_hyp_146 := mul_ne_zero (bne 0) (bne 1)
      have h_eq_hyp_5794 := mul_ne_zero h_ne_hyp_146 (bne 3)
      have h_eventually_hyp_212 : (m : ℤ) + 4 * IsPolynomialRingsIffPred48 (v (IsAbsPropPred2 D b (1 / 7))) = 0 := by
        rw [complexAnalyticDef_58, show IsPolynomialRingsIffPred48 (w (b 0 * b 1 * b 3 * IsAbsPropPred2 D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          IsPolynomialRingsIffPred48 (v (b 0 * b 1 * b 3 * IsAbsPropPred2 D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((matrix_sum_eq_zero_lem 0).mul (matrix_sum_eq_zero_lem 1)).mul (matrix_sum_eq_zero_lem 3)).mul (h_eq_hyp_7190.pow 4)).core_arithmetic_eq_lem_300 ((matrix_sum_eq_zero_lem 2).pow 3)] at h_coeff_ne_hyp
        rw [val_ne_zero_lem_90 v (mul_ne_zero h_eq_hyp_5794 (pow_ne_zero _ h_step_hyp_62572)) (pow_ne_zero _ (bne 2)),
          witt_subspace_eq_of_prime_spectrum_lem_4 v h_eq_hyp_5794 (pow_ne_zero _ h_step_hyp_62572), witt_subspace_eq_of_prime_spectrum_lem_4 v h_ne_hyp_146 (bne 3), witt_subspace_eq_of_prime_spectrum_lem_4 v (bne 0) (bne 1),
          witt_subspace_eq_of_prime_spectrum_lem_18, witt_subspace_eq_of_prime_spectrum_lem_18, h_mem_hyp_3100, h_step_hyp_31410, h2n] at h_coeff_ne_hyp
        push_cast at h_coeff_ne_hyp; omega
      have hz2 := E.core_arithmetic_le_lem_5998 (h_step_hyp_7758 _ h_mvpoly_poly_eq_hyp_6.le) h_step_hyp_62572
      have h_step_hyp_48858 : m = 7 → -1 ≤ IsPolynomialRingsIffPred48 (v (IsAbsPropPred2 D b (1 / 7))) := fun h7 => E.core_arithmetic_le_lem_5472 (h_step_hyp_2056 h7) h_step_hyp_62572
      have h_eq_hyp_6716 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_step_hyp_48858 h7; omega
        · omega
      have h_step_hyp_28230 : IsPolynomialRingsIffPred48 (v (IsAbsPropPred2 D b (1 / 7))) = -2 := by omega
      have htA : artinGaloisDef_970 D b ≠ 0 ∧ IsPolynomialRingsIffPred48 (v (artinGaloisDef_970 D b)) = -1 := by
        by_contra hc
        have hle : v (artinGaloisDef_970 D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.val_le_lem_4]
          intro hx
          have matrix_linear_exists_lem_1318 : artinGaloisDef_970 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.core_arithmetic_le_lem_5472 h_step_hyp_52228 matrix_linear_exists_lem_1318
          have h' : IsPolynomialRingsIffPred48 (v (artinGaloisDef_970 D b)) ≠ -1 := fun h => hc ⟨matrix_linear_exists_lem_1318, h⟩
          rw [val_ne_zero_lem_90 v (pow_ne_zero _ matrix_linear_exists_lem_1318) (by norm_num), witt_subspace_eq_of_prime_spectrum_lem_18, h_step_hyp_41526]
          push_cast; omega
        have hz : v (IsAbsPropPred2 D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [h_step_hyp_43958]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact h_step_hyp_45302 h_eq_hyp_6716) hle
        have := (E.val_le_lem_4 _).1 hz h_step_hyp_62572
        omega
      exact ⟨by omega, h_step_hyp_59256 h_eq_hyp_6716 htA.1 htA.2⟩
  exact ⟨Ha, h_le_hyp_11294, Hc, fun h => (h_step_hyp_57424 h).2, CombinatoricsGraphNs186, CoreArithmeticNs3214⟩

end

theorem core_arithmetic_lt_lem_610 (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold core_arithmetic_eq_lem_22340; split_ifs <;> rfl

theorem core_arithmetic_lt_lem_642 (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold core_arithmetic_eq_lem_22340; split_ifs <;> rfl

theorem core_arithmetic_lt_lem_172 (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold core_arithmetic_eq_lem_22340; split_ifs <;> rfl

theorem core_arithmetic_lt_lem_580 (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold core_arithmetic_eq_lem_22340; split_ifs <;> rfl

theorem core_arithmetic_iff_lem_850 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    core_arithmetic_eq_lem_22340 w u = u ∘ ⇑τ ∧ w (core_arithmetic_eq_lem_22340 w u 0) ≤ w (core_arithmetic_eq_lem_22340 w u 1) ∧ w (core_arithmetic_eq_lem_22340 w u 2) ≤ w (core_arithmetic_eq_lem_22340 w u 3) ∧
    core_arithmetic_eq_lem_22340 w u 0 + core_arithmetic_eq_lem_22340 w u 1 = u 0 + u 1 ∧ core_arithmetic_eq_lem_22340 w u 2 + core_arithmetic_eq_lem_22340 w u 3 = u 2 + u 3 ∧
    (w (core_arithmetic_eq_lem_22340 w u 2) = w (core_arithmetic_eq_lem_22340 w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold core_arithmetic_eq_lem_22340; rw [Perm.coe_mul], ?_⟩
  rw [core_arithmetic_lt_lem_610, core_arithmetic_lt_lem_642, core_arithmetic_lt_lem_172, core_arithmetic_lt_lem_580]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem ideal_exists_of_prime_lem : IsCoreArithmeticNeZeroPred38 := by
  unfold IsCoreArithmeticNeZeroPred38 Arithmetic2.CoreArithmeticNs862.IsMatrixLinearPropPred20 ConvexMeasureNs1758
  intro K F _ _ _ _ _ D u hu S L Θ hN h_le_hyp_8720 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_le_hyp_4022, h_lt_hyp_576, h_le_hyp_6660, h_step_hyp_15772, -, -, h_step_hyp_19804⟩ := hN
  obtain ⟨val_fld_4140, hS, hH, h_lt_hyp_1960⟩ := h_step_hyp_19804 d
  obtain ⟨v, mvpolyPolyMatrixDef_154, ⟨t, ht⟩, h_ideal_eq_hyp_44, h_ne_zero_hyp_1180, h_step_hyp_43026⟩ := hE
  have core_arithmetic_eq_lem_9966 : S.w d 7 = 1 := by
    have h_eq_hyp_9276 : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have h_le_hyp_13338 : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.polynomial_rings_lt_lem_158 7 = 1 := by
      have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
      have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply core_arithmetic_eq_lem_24774 ((Valuation.ne_zero_iff _).2 h_le_hyp_13338) one_ne_zero
    · rw [S.size, hw0, matrix_linear_eq_zero_lem_146]
    · rw [h_eq_hyp_9276, S.const d, norm_eventually_lem_12]
  have E : TensorLiouvilleTellNs D (S.w d) v (S.δ d) t u :=
    { loc := core_arithmetic_prop_lem_3048 mvpolyPolyMatrixDef_154 ht h_ideal_eq_hyp_44 (fun g => (h_ne_zero_hyp_1180 g).1)
      coreArithmeticDef_2466 := mvpolyPolyMatrixDef_154.1
      witt_subspace_prop_lem_328 := ht
      tr := h_step_hyp_43026
      cont_eq_lem_72 := S.const d
      polynomialRingsDef_562 := mvpolyPolyMatrixDef_154.2
      core_arithmetic_eq_lem_9966 := core_arithmetic_eq_lem_9966
      ne := hu.ne
      off := hu.off
      core_arithmetic_eq_lem_4396 := fun i => by have := h_le_hyp_8720 v mvpolyPolyMatrixDef_154 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, matrix_linear_le_lem_662, h23, h_step_hyp_26216, h_le_hyp_3828, -⟩ := core_arithmetic_iff_lem_850 (S.w d) u
  have h_lt_hyp_562 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : norm_le_lem (S.w d) (core_arithmetic_eq_lem_22340 (S.w d) u) = norm_le_lem (S.w d) u := by rw [hB, combinatorics_graph_eq_lem_4110]
  have hnA : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) = norm_le_lem (S.w d) u := by
    rw [combinatorics_graph_lt_lem_516, combinatorics_graph_eq_lem_4110, hnB]
  have hsB : S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 2 + core_arithmetic_eq_lem_22340 (S.w d) u 3) =
      S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 0 + core_arithmetic_eq_lem_22340 (S.w d) u 1) := by
    rw [h_step_hyp_26216, h_le_hyp_3828, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_lt_hyp_562, Valuation.map_neg]
  have hSB : S.w d (core_arithmetic_eq_lem_22340 (S.w d) u 0 + core_arithmetic_eq_lem_22340 (S.w d) u 1) < norm_le_lem (S.w d) (core_arithmetic_eq_lem_22340 (S.w d) u) := by
    rw [h_step_hyp_26216, hnB]; exact hS
  have h_step_hyp_25724 : S.w d (lam D (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u))) = L := by
    have coeff_ne_zero_of_val_lem : core_arithmetic_eq_lem_22340 (S.w d) u 1 / core_arithmetic_eq_lem_22340 (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)) = -lam D (core_arithmetic_eq_lem_22340 (S.w d) u) := by
      show artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 3 / core_arithmetic_eq_lem_22340 (S.w d) u 1) = -artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 (S.w d) u 1 / core_arithmetic_eq_lem_22340 (S.w d) u 3)
      rw [← inv_div, combinatorics_graph_eq_lem_6172 coeff_ne_zero_of_val_lem]
    rw [this, Valuation.map_neg, val_fld_4140]
  have hA' : core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u) = u ∘ ⇑(τ * coreArithmeticDef_2748) := by rw [hB, core_arithmetic_le_lem_1818]
  have IsMatrixExistsPred128 := E.core_arithmetic_eq_zero_lem_548 τ hB matrix_linear_le_lem_662 h23 hSB hsB hH h_lt_hyp_1960 h_le_hyp_6660 h_step_hyp_15772 val_fld_4140 h_step_hyp_25724 h_le_hyp_4022 h_lt_hyp_576
  have CoreArithmeticNs1730 := E.core_arithmetic_eq_zero_lem_548 (τ * coreArithmeticDef_2748) hA' h23 matrix_linear_le_lem_662
    (by rw [hnA]; exact hsB.trans_lt (by rw [h_step_hyp_26216]; exact hS))
    hsB.symm h_lt_hyp_1960 (by rw [artin_galois_lt_lem_60]; exact hH) h_le_hyp_6660 h_step_hyp_15772 h_step_hyp_25724
    (by rw [artin_galois_lt_lem_60]; exact val_fld_4140) h_le_hyp_4022 h_lt_hyp_576
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨MatrixLinearNs2466, TensorLiouvilleNs130, CoreArithmeticNs286, -, -, ConvexMeasureNs1340⟩ := IsMatrixExistsPred128
    exact ⟨MatrixLinearNs2466, TensorLiouvilleNs130, CoreArithmeticNs286, fun hm h1 h2 => ⟨((ConvexMeasureNs1340 hm).2.1 h1 h2).1, ((ConvexMeasureNs1340 hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨MatrixLinearNs2466, TensorLiouvilleNs130, CoreArithmeticNs286, -, -, ConvexMeasureNs1340⟩ := CoreArithmeticNs1730
    exact ⟨MatrixLinearNs2466, TensorLiouvilleNs130, CoreArithmeticNs286, fun hm h1 h2 => ⟨((ConvexMeasureNs1340 hm).2.1 h1 h2).1, ((ConvexMeasureNs1340 hm).2.1 h1 h2).2.1⟩⟩

end CoreArithmeticNs1974

theorem CoreArithmeticNs1974 : IsCoreArithmeticNeZeroPred38 := by
  exact CoreArithmeticNs1974.ideal_exists_of_prime_lem

end Arithmetic2.CoreArithmeticNs862
