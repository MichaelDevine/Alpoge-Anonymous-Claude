import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs960

section

theorem combinatorics_graph_eq_lem_336 (γ : Γ) (h : γ ≠ 0) (h0 : matrixLinearDef_900 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem abs_ne_zero_lem_230 (γ : Γ) (n : ℕ) : IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, IsPolynomialRingsIffPred48]
      split_ifs with h
      · simp
      · exact rfl
    · simp [IsPolynomialRingsIffPred48]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem combinatorics_graph_eq_lem_4608 (γ : Γ) (h : γ ≠ 0) (h0 : matrixLinearDef_900 γ = 0) (h1 : IsPolynomialRingsIffPred48 γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [combinatorics_graph_eq_lem_336 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem artin_galois_exists_lem_106 (ht : IsPolynomialRingsIffPred48 (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [IsPolynomialRingsIffPred48] at ht

theorem combinatorics_graph_eq_zero_lem_152 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) (n : ℤ) : IsPolynomialRingsIffPred48 (v t ^ n) = n := by
  rw [combinatorics_graph_eq_lem_4608 _ (artin_galois_exists_lem_106 ht) (core_arithmetic_eq_lem_15176 t) ht n]
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_lt_lem_672 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) : v t < 1 := by
  have := combinatorics_graph_eq_lem_4608 _ (artin_galois_exists_lem_106 ht) (core_arithmetic_eq_lem_15176 t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem matrix_linear_eq_lem_226 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ IsPolynomialRingsIffPred48 (v g) := by
  rw [combinatorics_graph_eq_lem_4608 _ (artin_galois_exists_lem_106 ht) (core_arithmetic_eq_lem_15176 t) ht, ← combinatorics_graph_eq_lem_336 _ ((map_ne_zero v).mpr hg) (core_arithmetic_eq_lem_15176 g)]

theorem val_iff_lem (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ IsPolynomialRingsIffPred48 (v g) := by
  rw [matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (artin_galois_exists_lem_106 ht))
      (combinatorics_graph_lt_lem_672 core_arithmetic_eq_lem_15176 ht),
    ← matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure ConvexMeasureNs1330 (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  matrix_linear_eventually_lem_94 : ∀ g, matrixLinearDef_900 (v g) = 0
  ht : IsPolynomialRingsIffPred48 (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : IsPolynomialRingsIffPred48 (v t) = 1) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0)
include ht core_arithmetic_eq_lem_15176

theorem mvpoly_poly_le_lem_86 {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (artin_galois_exists_lem_106 ht)]; exact mul_le_mul' hx hy

theorem logFinPlaceDef {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (artin_galois_exists_lem_106 ht)) (combinatorics_graph_lt_lem_672 core_arithmetic_eq_lem_15176 ht).le hb)

theorem poly_prop_of_coeff_lem_4 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (logFinPlaceDef ht core_arithmetic_eq_lem_15176 hx ha) (logFinPlaceDef ht core_arithmetic_eq_lem_15176 hy hb)

theorem IsIdealAbsExistsPred {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (logFinPlaceDef ht core_arithmetic_eq_lem_15176 hx ha) (logFinPlaceDef ht core_arithmetic_eq_lem_15176 hy hb)

theorem artinGaloisDef_4 {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem combinatorics_graph_ne_zero_lem_446 {g : F} (hg : g ≠ 0) : v g ≤ v t ^ IsPolynomialRingsIffPred48 (v g) := le_of_eq (matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hg)

theorem combinatorics_graph_le_lem_144 {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-IsPolynomialRingsIffPred48 (v g)) := by
  rw [map_inv₀, matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hg, zpow_neg, combinatorics_graph_eq_zero_lem_152 core_arithmetic_eq_lem_15176 ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem discrDef_16 (e : ConvexMeasureNs1330 D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem abs_le_lem_890 (e : ConvexMeasureNs1330 D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem sumProdDef_16 (e : ConvexMeasureNs1330 D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem combinatorics_graph_le_lem_2772 (e : ConvexMeasureNs1330 D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ IsPolynomialRingsIffPred48 (v g) = 0)) :
    v (artinGaloisDef_26 D g) ≤ v t ^ (-n) := by
  unfold artinGaloisDef_26
  by_cases h_eq_hyp_986 : D g = 0
  · simp [h_eq_hyp_986]
  have h12 := e.hD g h_eq_hyp_986
  rw [map_div₀, matrix_linear_eq_lem_226 e.matrix_linear_eventually_lem_94 e.ht h_eq_hyp_986, matrix_linear_eq_lem_226 e.matrix_linear_eventually_lem_94 e.ht hg, ← zpow_sub₀ (artin_galois_exists_lem_106 e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (artin_galois_exists_lem_106 e.ht)) (combinatorics_graph_lt_lem_672 e.matrix_linear_eventually_lem_94 e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem combinatorics_graph_le_lem_540 (e : ConvexMeasureNs1330 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (artinGaloisDef_26 D g) ≤ v t ^ (-n)) (h2 : v (artinGaloisDef_26 D h) ≤ v t ^ (-n)) : v (combinatoricsGraphDef_306 D δ g h) ≤ v t ^
        (-n) := by
  have : combinatoricsGraphDef_306 D δ g h = (δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g) / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; field_simp
  rw [this]
  refine discrDef_16 e (IsIdealAbsExistsPred e.ht e.matrix_linear_eventually_lem_94 (mvpoly_poly_le_lem_86 e.ht e.matrix_linear_eventually_lem_94 (abs_le_lem_890 e g) h2) (mvpoly_poly_le_lem_86 e.ht e.matrix_linear_eventually_lem_94
      (abs_le_lem_890 e h) h1) ?_ ?_) <;> omega

theorem combinatorics_graph_le_lem_1372 (e : ConvexMeasureNs1330 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (artinGaloisDef_26 D g) ≤ v t ^ (-n)) (h2 : v (artinGaloisDef_26 D h) ≤ v t ^ (-n)) :
    v (sum_eq_lem_32 D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := combinatorics_graph_le_lem_540 e hg hh h1 h2
  unfold sum_eq_lem_32
  have ht := e.ht; have core_arithmetic_eq_lem_15176 := e.matrix_linear_eventually_lem_94
  refine poly_prop_of_coeff_lem_4 (c := -n + -n) ht core_arithmetic_eq_lem_15176 (poly_prop_of_coeff_lem_4 (c := -n + -n) ht core_arithmetic_eq_lem_15176 (poly_prop_of_coeff_lem_4 (c := -n + -n) ht core_arithmetic_eq_lem_15176 (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 hj 2)
    (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (sumProdDef_16 e g) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 h2 2)) ?_ ?_) (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (sumProdDef_16 e h) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 h1 2)) ?_ ?_)
    (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem sum_eq_lem_2514 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem tensor_liouville_eq_lem_570 {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem matrix_linear_eq_lem_2530 {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ IsPolynomialRingsLePred30 a L) (hh : h ∈ IsPolynomialRingsLePred30 b L)
    (matrixLinearDef_936 : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ IsPolynomialRingsLePred30 (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (matrix_linear_eq_zero_lem_1192 i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [tensor_liouville_eq_lem_570 e matrixLinearDef_936 i hi, tensor_liouville_eq_lem_570 e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem log_height_le_lem {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ IsPolynomialRingsLePred30 a L) : g ∈ IsPolynomialRingsLePred30 b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem matrix_linear_eq_lem_6920 {x : F} (hx : x ∈ L) : x ∈ IsPolynomialRingsLePred30 400 L := by
  have := sum_eq_lem_2514 hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem combinatorics_graph_eq_lem_4784 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsPolynomialRingsIffPred48 (v (x / y)) = IsPolynomialRingsIffPred48 (v x) - IsPolynomialRingsIffPred48 (v y) := by
  rw [map_div₀, matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hx, matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht hy, ← zpow_sub₀ (artin_galois_exists_lem_106 ht)]
  simp only [combinatorics_graph_eq_zero_lem_152 core_arithmetic_eq_lem_15176 ht]

theorem artin_galois_le_lem_1308 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) (hxy : w x ≤ w y) :
    IsPolynomialRingsIffPred48 (v y) ≤ IsPolynomialRingsIffPred48 (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ IsPolynomialRingsLePred30 400 L := by
    have := matrix_linear_eq_lem_2530 (sum_eq_lem_2514 hx (N := 1) 1 (by norm_num)) (sum_eq_lem_2514 hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ sumDef_200)
    rw [zpow_one] at this
    exact log_height_le_lem (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr sumDef_200))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr sumDef_200))] at hv1
  rwa [matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht sumDef_200, val_iff_lem core_arithmetic_eq_lem_15176 ht x0] at hv1

theorem card_exists_lem_116 (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : IsPolynomialRingsIffPred48 (v x) = IsPolynomialRingsIffPred48 (v y) := by
  rw [← (hT x (matrix_linear_eq_lem_6920 hx)).1, ← (hT y (matrix_linear_eq_lem_6920 hy)).1, hxy]

theorem artin_galois_iff_of_galois_val_lem (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ IsPolynomialRingsLePred30 400 L) (MatrixLinearNs766 : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ IsPolynomialRingsIffPred48 (w X) := by
  rw [(hT X hX).1]; exact (val_iff_lem core_arithmetic_eq_lem_15176 ht MatrixLinearNs766 N).mp hN

theorem combinatorics_graph_mem_lem_264 (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ IsPolynomialRingsLePred30 400 L := by
  have s := fun i (n : ℤ) => sum_eq_lem_2514 (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := matrix_linear_eq_lem_2530 (matrix_linear_eq_lem_2530 (matrix_linear_eq_lem_2530 (matrix_linear_eq_lem_2530 (matrix_linear_eq_lem_2530 (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (sum_eq_lem_2514 hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact log_height_le_lem (by simp; omega) h

theorem combinatorics_graph_dvd_lem_10 (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem combinatorics_graph_exists_lem_254 (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ mvpolyPolySumDef_62, (m 0 = mvpolyPolySumDef_62 ∨ mvpolyPolySumDef_62 + 7 ≤ m 0) ∧ (m 1 = mvpolyPolySumDef_62 ∨ mvpolyPolySumDef_62 + 7 ≤ m 1) ∧ (m 2 = mvpolyPolySumDef_62 ∨ mvpolyPolySumDef_62 + 7 ≤ m 2) ∧
      (m 3 = mvpolyPolySumDef_62 ∨ mvpolyPolySumDef_62 + 7 ≤ m 3) ∧ (m 0 = mvpolyPolySumDef_62 ∨ m 1 = mvpolyPolySumDef_62 ∨ m 2 = mvpolyPolySumDef_62 ∨ m 3 = mvpolyPolySumDef_62) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem combinatorics_graph_eq_lem_6156 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (ht : IsPolynomialRingsIffPred48 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsPolynomialRingsIffPred48 (v (-x / y)) = IsPolynomialRingsIffPred48 (v x) - IsPolynomialRingsIffPred48 (v y) := by
  rw [neg_div, Valuation.map_neg, combinatorics_graph_eq_lem_4784 core_arithmetic_eq_lem_15176 ht hx hy]

theorem combinatorics_graph_le_lem_648 (e : ConvexMeasureNs1330 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (artinGaloisDef_26 D (x / y)) ≤ v t ^ (-(if IsPolynomialRingsIffPred48 (v x) = IsPolynomialRingsIffPred48 (v y) then 0 else 1 : ℤ)) := by
  apply combinatorics_graph_le_lem_2772 e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [combinatorics_graph_eq_lem_4784 e.matrix_linear_eventually_lem_94 e.ht hx hy]; omega
  · left; rfl

theorem combinatorics_graph_le_lem_2160 (e : ConvexMeasureNs1330 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (artinGaloisDef_26 D (-x / y)) ≤ v t ^ (-(if IsPolynomialRingsIffPred48 (v x) = IsPolynomialRingsIffPred48 (v y) then 0 else 1 : ℤ)) := by
  have : artinGaloisDef_26 D (-x / y) = artinGaloisDef_26 D (x / y) := by
    unfold artinGaloisDef_26; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact combinatorics_graph_le_lem_648 e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem prod_le_lem_180 (e : ConvexMeasureNs1330 D δ q v t) (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : complexAnalyticDef_2 D δ q u ∈ L)
    (hmax : w (u 0) = norm_le_lem w u)
    (h_le_hyp_8720 : ∃ j, ∀ i, IsPolynomialRingsIffPred48 (v (u i)) = IsPolynomialRingsIffPred48 (v (u j)) ∨ IsPolynomialRingsIffPred48 (v (u j)) + 7 ≤ IsPolynomialRingsIffPred48 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0)) ∧
    (IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (v (u j))) := by
  have core_arithmetic_eq_lem_15176 := e.matrix_linear_eventually_lem_94; have ht := e.ht
  have prop_fld_1538 : complexAnalyticDef_2 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * complexAnalyticDef_2 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * complexAnalyticDef_2 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (complexAnalyticDef_2 D δ q u / u 0) ^ 7 / u 0 ∈ IsPolynomialRingsLePred30 400 L := by
    rw [h1]; exact combinatorics_graph_mem_lem_264 u hL coeff_ne_zero_of_val_lem hM prop_fld_1538 8 (by norm_num)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j, IsPolynomialRingsIffPred48 (v (u 0)) ≤ IsPolynomialRingsIffPred48 (v (u j)) := fun j =>
    artin_galois_le_lem_1308 core_arithmetic_eq_lem_15176 ht hT (hL j) (hL 0) (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨mvpolyPolySumDef_62, a0, a1, a2, a3, matrix_linear_eq_lem_2192⟩ := combinatorics_graph_exists_lem_254 (fun i => IsPolynomialRingsIffPred48 (v (u i))) h_le_hyp_8720
  have m1 := artin_galois_exists_of_submodule_matrix_lem 1; have log_sum_prod_exists_lem := artin_galois_exists_of_submodule_matrix_lem 2; have abelian_heights_eq_lem_2914 := artin_galois_exists_of_submodule_matrix_lem 3
  set n : ℤ := if IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ IsPolynomialRingsIffPred48 (v (u 2)) = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ IsPolynomialRingsIffPred48 (v (u 2)) = IsPolynomialRingsIffPred48 (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (complexAnalyticDef_2 D δ q u) ≤ v t ^ (-n + -n) := by
    unfold complexAnalyticDef_2
    refine combinatorics_graph_le_lem_1372 e (div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3))
      (div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 2)) (coeff_ne_zero_of_val_lem 3))
      (logFinPlaceDef ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_2160 e (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) ?_) (logFinPlaceDef ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_2160 e (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 2)
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 1)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2)) 2))
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 3)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 hf 7)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_144 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 8)
  rw [← h2] at hb
  have hfin := artin_galois_iff_of_galois_val_lem core_arithmetic_eq_lem_15176 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => combinatorics_graph_dvd_lem_10 (fun i => IsPolynomialRingsIffPred48 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem combinatorics_graph_prop_of_prod_lem_6 (e : ConvexMeasureNs1330 D δ q v t) (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2 ∈ L)
    (h_eq_hyp_1844 : w (u 2) = norm_le_lem w u) (h_eq_hyp_792 : w (u 3) = norm_le_lem w u)
    (h_le_hyp_8720 : ∃ j, ∀ i, IsPolynomialRingsIffPred48 (v (u i)) = IsPolynomialRingsIffPred48 (v (u j)) ∨ IsPolynomialRingsIffPred48 (v (u j)) + 7 ≤ IsPolynomialRingsIffPred48 (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D
          (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 *
      (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D
          (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ^ 7 / u 0)) ∧
    (IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 *
      (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D
          (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (v (u j))) := by
  have core_arithmetic_eq_lem_15176 := e.matrix_linear_eventually_lem_94; have ht := e.ht
  set M := u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + artinGaloisDef_26 D
      (u 1 / u 3) * artinGaloisDef_1432 D u / u 2 with h_step_hyp_22732
  have prop_fld_1538 : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ IsPolynomialRingsLePred30 400 L := by
    rw [h1]; exact combinatorics_graph_mem_lem_264 u hL coeff_ne_zero_of_val_lem hM prop_fld_1538 1 (by norm_num)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ j, IsPolynomialRingsIffPred48 (v (u 2)) ≤ IsPolynomialRingsIffPred48 (v (u j)) := fun j =>
    artin_galois_le_lem_1308 core_arithmetic_eq_lem_15176 ht hT (hL j) (hL 2) (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem 2)
      (h_eq_hyp_1844 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have h_eventually_hyp_196 : ∀ j, IsPolynomialRingsIffPred48 (v (u 3)) ≤ IsPolynomialRingsIffPred48 (v (u j)) := fun j =>
    artin_galois_le_lem_1308 core_arithmetic_eq_lem_15176 ht hT (hL j) (hL 3) (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem 3)
      (h_eq_hyp_792 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨mvpolyPolySumDef_62, a0, a1, a2, a3, matrix_linear_eq_lem_2192⟩ := combinatorics_graph_exists_lem_254 (fun i => IsPolynomialRingsIffPred48 (v (u i))) h_le_hyp_8720
  have m0 := artin_galois_exists_of_submodule_matrix_lem 0; have m1 := artin_galois_exists_of_submodule_matrix_lem 1; have abelian_heights_eq_lem_2914 := artin_galois_exists_of_submodule_matrix_lem 3; have log_sum_prod_exists_lem := h_eventually_hyp_196 2
  have h_step_hyp_14074 : complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [complexAnalyticDef_2, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ IsPolynomialRingsIffPred48 (v (u 0)) = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with hn1
  have h_le_hyp_3954 : (n1 = 0 ∧ IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ IsPolynomialRingsIffPred48 (v (u 0)) = IsPolynomialRingsIffPred48 (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set polynomial_rings_not_lem_24 : ℤ := if IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with hn2
  have h_le_hyp_6596 : (polynomial_rings_not_lem_24 = 0 ∧ IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3))) ∨ polynomial_rings_not_lem_24 = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set convexMeasureDef_106 : ℤ := if IsPolynomialRingsIffPred48 (v (u 0)) = IsPolynomialRingsIffPred48 (v (u 1)) then 0 else 1 with hn3
  have h_eq_zero_hyp_112 : (convexMeasureDef_106 = 0 ∧ IsPolynomialRingsIffPred48 (v (u 0)) = IsPolynomialRingsIffPred48 (v (u 1))) ∨ convexMeasureDef_106 = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [h_step_hyp_14074]
    refine combinatorics_graph_le_lem_1372 e (div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3))
      (div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 0)) (coeff_ne_zero_of_val_lem 3))
      (logFinPlaceDef ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_2160 e (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) ?_) (logFinPlaceDef ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_2160 e (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have val_fld_5822 : v (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (IsPolynomialRingsIffPred48 (v (u 0)) + (-n1 + -n1) + 2 * -IsPolynomialRingsIffPred48 (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) hf) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_144 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2)) 2)
  have val_fld_1074 : v (artinGaloisDef_1432 D u) ≤ v t ^ (-convexMeasureDef_106) := by
    unfold artinGaloisDef_1432
    refine poly_prop_of_coeff_lem_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_648 e (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)) (combinatorics_graph_le_lem_648 e (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)) le_rfl ?_
    split_ifs <;> omega
  have val_fld_6406 : v (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) ≤ v t ^ (-polynomial_rings_not_lem_24 + -convexMeasureDef_106 + -IsPolynomialRingsIffPred48 (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_648 e (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) val_fld_1074) (combinatorics_graph_le_lem_144 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2))
  have hE := poly_prop_of_coeff_lem_4 ht core_arithmetic_eq_lem_15176 val_fld_5822 val_fld_6406 (min_le_left _ _) (min_le_right _ _)
  rw [← h_step_hyp_22732] at hE
  have hb := mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 2)
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 1)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2)) 2))
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 3)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 hE 7)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_144 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 1)
  rw [← h2] at hb
  have hfin := artin_galois_iff_of_galois_val_lem core_arithmetic_eq_lem_15176 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => combinatorics_graph_dvd_lem_10 (fun i => IsPolynomialRingsIffPred48 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem combinatorics_graph_le_of_sum_prod_lem_2 (e : ConvexMeasureNs1330 D δ q v t) (hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (h_step_hyp_30884 : u 0 + u 1 ∈ L) (hM : combinatoricsGraphDef_90 D δ q u ∈ L) (hN : MatrixLinearExpansionNs D w u)
    (h_le_hyp_8720 : ∃ j, ∀ i, IsPolynomialRingsIffPred48 (v (u i)) = IsPolynomialRingsIffPred48 (v (u j)) ∨ IsPolynomialRingsIffPred48 (v (u j)) + 7 ≤ IsPolynomialRingsIffPred48 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0)) ∧
    (IsPolynomialRingsIffPred48 (w ((∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (v (u j))) := by
  have core_arithmetic_eq_lem_15176 := e.matrix_linear_eventually_lem_94; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have prop_fld_1538 : combinatoricsGraphDef_90 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * combinatoricsGraphDef_90 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * combinatoricsGraphDef_90 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 ∈ IsPolynomialRingsLePred30 400 L := by
    rw [h1]; exact combinatorics_graph_mem_lem_264 u hL coeff_ne_zero_of_val_lem hM prop_fld_1538 8 (by norm_num)
  obtain ⟨mvpolyPolySumDef_62, a0, a1, a2, a3, matrix_linear_eq_lem_2192⟩ := combinatorics_graph_exists_lem_254 (fun i => IsPolynomialRingsIffPred48 (v (u i))) h_le_hyp_8720
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have h_step_hyp_51156 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have h_eq_hyp_6922 := card_exists_lem_116 hT (hL 0) (hL 1) hw01
  have h_sum_mem_hyp_66 := card_exists_lem_116 hT (hL 2) (hL 3) h_step_hyp_51156
  have s1 := artin_galois_le_lem_1308 core_arithmetic_eq_lem_15176 ht hT h_step_hyp_30884 (hL 1) matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 1) hn1.le
  have witt_subspace_eq_lem_2272 := artin_galois_le_lem_1308 core_arithmetic_eq_lem_15176 ht hT h_step_hyp_30884 (hL 3) matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3) hn3.le
  set s := IsPolynomialRingsIffPred48 (v (u 0 + u 1))
  set wittSubspaceDef_592 : ℤ := if IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with h_ne_zero_hyp_902
  have h_eq_zero_hyp_62 : (wittSubspaceDef_592 = 0 ∧ IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3))) ∨ wittSubspaceDef_592 = 1 := by
    rw [h_ne_zero_hyp_902]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with hnb
  set h_step_hyp_52440 : ℤ := if IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ s = IsPolynomialRingsIffPred48 (v (u 3)) then 0 else 1 with h_ne_zero_hyp_980
  have h_step_hyp_2256 : (h_step_hyp_52440 = 0 ∧ IsPolynomialRingsIffPred48 (v (u 1)) = IsPolynomialRingsIffPred48 (v (u 3)) ∧ s = IsPolynomialRingsIffPred48 (v (u 3))) ∨ h_step_hyp_52440 = 1 := by
    rw [h_ne_zero_hyp_980]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have polynomial_rings_eq_lem_496 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)
  have h_le_hyp_6554 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 1)) (coeff_ne_zero_of_val_lem 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - IsPolynomialRingsIffPred48 (v (u 3))) := by
    have := combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 polynomial_rings_eq_lem_496; rwa [combinatorics_graph_eq_lem_4784 core_arithmetic_eq_lem_15176 ht matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)] at this
  have h_step_hyp_12122 : v (artinGaloisDef_26 D (-u 1 / u 3)) ≤ v t ^ (-wittSubspaceDef_592) := combinatorics_graph_le_lem_2160 e (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_35784 : v (artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := combinatorics_graph_le_lem_648 e matrix_linear_le_lem_662 (coeff_ne_zero_of_val_lem 3)
  have hf : v (sum_eq_lem_32 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-h_step_hyp_52440 + -h_step_hyp_52440) := by
    refine combinatorics_graph_le_lem_1372 e h_le_hyp_6554 polynomial_rings_eq_lem_496 (logFinPlaceDef ht core_arithmetic_eq_lem_15176 h_step_hyp_12122 ?_) (logFinPlaceDef ht core_arithmetic_eq_lem_15176 h_step_hyp_35784 ?_)
    · simp only [h_ne_zero_hyp_980, h_ne_zero_hyp_902]; split_ifs <;> omega
    · simp only [h_ne_zero_hyp_980, hnb]; split_ifs <;> omega
  have hnum := poly_prop_of_coeff_lem_4 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 hvb 2) hf)
    (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 hvb h_step_hyp_12122) (IsIdealAbsExistsPred ht core_arithmetic_eq_lem_15176 h_step_hyp_35784 h_step_hyp_12122 (c := -h_step_hyp_52440)
             (by simp only [h_ne_zero_hyp_980, hnb]; split_ifs <;> omega)
      (by simp only [h_ne_zero_hyp_980, h_ne_zero_hyp_902]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (coeff_ne_zero_of_val_lem 3), add_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 3)]; linear_combination hsum
  have h_step_hyp_30162 : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, matrix_linear_eq_lem_226 core_arithmetic_eq_lem_15176 ht (div_ne_zero (neg_ne_zero.mpr (coeff_ne_zero_of_val_lem 2)) (coeff_ne_zero_of_val_lem 3)),
      combinatorics_graph_eq_lem_6156 core_arithmetic_eq_lem_15176 ht (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), h_sum_mem_hyp_66, sub_self, zpow_zero]
  have hA : v (combinatoricsGraphDef_90 D δ q u) ≤ v t ^ (min (2 * (s - IsPolynomialRingsIffPred48 (v (u 3))) + (-h_step_hyp_52440 + -h_step_hyp_52440))
      (s - IsPolynomialRingsIffPred48 (v (u 3)) + -wittSubspaceDef_592 + -h_step_hyp_52440)) := by
    unfold combinatoricsGraphDef_90
    simp only
    rw [map_div₀, map_pow, h_step_hyp_30162, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (mvpoly_poly_le_lem_86 ht core_arithmetic_eq_lem_15176 (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 2)
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 1)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 2)) 2))
    (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_ne_zero_lem_446 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 3)) 2)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 hA 7)) (artinGaloisDef_4 ht core_arithmetic_eq_lem_15176 (combinatorics_graph_le_lem_144 ht core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem 0)) 8)
  rw [← h2] at hb
  have hfin := artin_galois_iff_of_galois_val_lem core_arithmetic_eq_lem_15176 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => combinatorics_graph_dvd_lem_10 (fun i => IsPolynomialRingsIffPred48 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end CombinatoricsGraphNs960

theorem CombinatoricsGraphNs960 : IsWittSubspaceNeZeroPred52 := by
  intro K F _ _ _ _ _ D u h_step_hyp_55496 S q0 q hB hF0 hF h_le_hyp_8720 d k h_step_hyp_21592 h_eq_hyp_8556
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, h_le_hyp_8056, h_le_hyp_5486⟩ := h_step_hyp_21592
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : CombinatoricsGraphNs960.ConvexMeasureNs1330 D (S.δ d) (q d) v t :=
    { matrix_linear_eventually_lem_94 := hPl.1, ht := ht, hD := hD, hδ := fun g => (h_le_hyp_8056 g).1, hq := fun g => (h_le_hyp_8056 g).2,
      two := by
        rw [CombinatoricsGraphNs960.matrix_linear_eq_lem_226 hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := complex_analytic_eq_lem_98 D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => combinatoricsGraphDef_6 D (S.δ d) (q d) (u ∘ σ) with h_log_abs_hyp_20
  have hT : ∀ g ∈ IsPolynomialRingsLePred30 400 L, IsPolynomialRingsIffPred48 (S.w d g) = IsPolynomialRingsIffPred48 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := h_le_hyp_5486
  have h_step_hyp_10218 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have val_fld_4420 : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ combinatoricsGraphDef_6 D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have h_eq_hyp_4978 := h_le_hyp_8720 v hPl ⟨t, ht⟩
  obtain ⟨mvpolyPolyDef_950, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have h_step_hyp_21344 : ∀ i, IsPolynomialRingsIffPred48 (v (u i)) = IsPolynomialRingsIffPred48 (v (u mvpolyPolyDef_950)) ∨ IsPolynomialRingsIffPred48 (v (u mvpolyPolyDef_950)) + 7 ≤ IsPolynomialRingsIffPred48 (v (u i)) := by
    intro i; have := h_eq_hyp_4978 i; simp only [nat_deg_exists_lem, norm_le_lem, hj1] at this; omega
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold matrixDef_726 at h_eq_hyp_8556 ⊢
  split_ifs at h_eq_hyp_8556 ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => h_step_hyp_55496.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => h_step_hyp_10218 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans h_step_hyp_55496.eq
    have h_step_hyp_50438 : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := h_step_hyp_55496.off _ _ (σ.injective.ne (by decide))
    have h_exists_hyp_246 : ∃ j, ∀ i, IsPolynomialRingsIffPred48 (v ((u ∘ σ) i)) = IsPolynomialRingsIffPred48 (v ((u ∘ σ) j)) ∨
        IsPolynomialRingsIffPred48 (v ((u ∘ σ) j)) + 7 ≤ IsPolynomialRingsIffPred48 (v ((u ∘ σ) i)) :=
      ⟨σ.symm mvpolyPolyDef_950, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact h_step_hyp_21344 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply h_eq_hyp_8556; simp only [nu_2]; rw [h]; simp
    have key : 0 ≤ IsPolynomialRingsIffPred48 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (IsPolynomialRingsIffPred48 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ IsPolynomialRingsIffPred48 (v ((u ∘ σ) i)) - IsPolynomialRingsIffPred48 (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, matrix_linear_eq_zero_lem_508, prop_fld_212, hE⟩⟩
      · rw [hE] at hX ⊢
        exact CombinatoricsGraphNs960.combinatorics_graph_le_of_sum_prod_lem_2 e hT _ hne' hsum' h_step_hyp_50438 hL' (hL2 _ _) (val_fld_4420 σ _
            (by simp [combinatoricsGraphDef_6])) hN h_exists_hyp_246 hX
      · rw [hE] at hX ⊢
        exact CombinatoricsGraphNs960.prod_le_lem_180 e hT _ hne' hL' (val_fld_4420 σ _ (by simp [combinatoricsGraphDef_6])) hmax h_exists_hyp_246 hX
      · rw [hE] at hX ⊢
        exact CombinatoricsGraphNs960.combinatorics_graph_prop_of_prod_lem_6 e hT _ hne' hL' (val_fld_4420 σ _ (by simp [combinatoricsGraphDef_6])) matrix_linear_eq_zero_lem_508 prop_fld_212 h_exists_hyp_246 hX
    have h_eq_hyp_2426 : IsPolynomialRingsIffPred48 (nu_2 (S.w d) (u ∘ σ) E) =
        7 * IsPolynomialRingsIffPred48 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold nu_2; rw [CombinatoricsGraphNs960.abs_ne_zero_lem_230]; push_cast; ring
    rw [h_eq_hyp_2426]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm ideal_zmod_eventually_lem)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold nat_deg_exists_lem norm_le_lem
    rw [hj0, (hT _ (CombinatoricsGraphNs960.matrix_linear_eq_lem_6920 (h_step_hyp_10218 i))).1, (hT _ (CombinatoricsGraphNs960.matrix_linear_eq_lem_6920 (h_step_hyp_10218 ideal_zmod_eventually_lem))).1]
    exact this
  · exact absurd rfl h_eq_hyp_8556

end Arithmetic2.LevelSeven
