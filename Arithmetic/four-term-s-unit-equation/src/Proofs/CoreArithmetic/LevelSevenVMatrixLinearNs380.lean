import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticVNs

def MatrixLinearNs380 (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ IsPolynomialRingsIffPred48 γ

theorem combinatorics_graph_eq_lem_802 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, combinatorics_graph_eq_lem_802]; simp

theorem polynomial_rings_eq_lem_1778 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  have h := artin_galois_ne_zero_lem_252 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, norm_eventually_lem_12] at h; linarith

theorem combinatorics_graph_eq_lem_4784 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_252 hx (inv_ne_zero hy), polynomial_rings_eq_lem_1778 hy]; ring

theorem abs_ne_zero_lem_230 {x : Γ} (hx : x ≠ 0) (k : ℕ) : IsPolynomialRingsIffPred48 (x ^ k) = k * IsPolynomialRingsIffPred48 x := by
  induction k with
  | zero => simp [norm_eventually_lem_12]
  | succ k ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem core_arithmetic_ne_zero_lem_752 {x y : Γ} (hx : x ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (h : x ≤ y) : IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [matrixLinearDef_900] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem MatrixLinearNs380.mul {b c : ℤ} {x y : Γ} (hx : MatrixLinearNs380 b x) (hy : MatrixLinearNs380 c y) : MatrixLinearNs380 (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [artin_galois_ne_zero_lem_252 h0 h1]; omega

theorem MatrixLinearNs380.pow {b : ℤ} {x : Γ} (hx : MatrixLinearNs380 b x) (k : ℕ) : MatrixLinearNs380 (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [norm_eventually_lem_12]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [abs_ne_zero_lem_230 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem MatrixLinearNs380.core_arithmetic_eq_lem_300 {b c : ℤ} {x y : Γ} (hx : MatrixLinearNs380 b x) (hy : y ≠ 0) (hc : IsPolynomialRingsIffPred48 y ≤ c) :
    MatrixLinearNs380 (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [combinatorics_graph_eq_lem_4784 h0 hy]; omega

theorem MatrixLinearNs380.max {b : ℤ} {x y : Γ} (hx : MatrixLinearNs380 b x) (hy : MatrixLinearNs380 b y) : MatrixLinearNs380 b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem MatrixLinearNs380.mono {b c : ℤ} {x : Γ} (hx : MatrixLinearNs380 b x) (h : c ≤ b) : MatrixLinearNs380 c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem MatrixLinearNs380.abs_eq_lem_14 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, MatrixLinearNs380 b (f i)) :
    MatrixLinearNs380 b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem MatrixLinearNs380.core_arithmetic_le_lem_78 {b : ℤ} {x y : Γ} (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (h : x ≤ y) (hy : MatrixLinearNs380 b y) : MatrixLinearNs380 b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := core_arithmetic_ne_zero_lem_752 hx hl h; omega

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by
  unfold matrixLinearDef_900; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem MatrixLinearNs380.add (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {b : ℤ} {x y : F} (hx : MatrixLinearNs380 b (v x)) (hy : MatrixLinearNs380 b (v y)) :
    MatrixLinearNs380 b (v (x + y)) := by
  have hm : matrixLinearDef_900 (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, core_arithmetic_eq_lem_15176]
  exact MatrixLinearNs380.core_arithmetic_le_lem_78 (by rw [core_arithmetic_eq_lem_15176, hm]) (v.map_add x y) (MatrixLinearNs380.max hx hy)

theorem MatrixLinearNs380.mvpoly_poly_eq_lem_14 {b : ℤ} {x : F} (hx : MatrixLinearNs380 b (v x)) : MatrixLinearNs380 b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem MatrixLinearNs380.core_arithmetic_prop_lem_12 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {b : ℤ} {x y : F} (hx : MatrixLinearNs380 b (v x)) (hy : MatrixLinearNs380 b (v y)) :
    MatrixLinearNs380 b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact MatrixLinearNs380.add v core_arithmetic_eq_lem_15176 hx (MatrixLinearNs380.mvpoly_poly_eq_lem_14 v hy)

theorem MatrixLinearNs380.self (x : Γ) : MatrixLinearNs380 (IsPolynomialRingsIffPred48 x) x := Or.inr le_rfl

theorem core_arithmetic_le_lem_4214 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ IsPolynomialRingsIffPred48 (v x) := by
  have := core_arithmetic_ne_zero_lem_752 ((v.ne_zero_iff).mpr hx) (by rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_146]) h
  rw [norm_eventually_lem_12] at this; exact this

theorem core_arithmetic_ne_zero_lem_200 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (v (x * y)) = IsPolynomialRingsIffPred48 (v x) + IsPolynomialRingsIffPred48 (v y) := by
  rw [v.map_mul, artin_galois_ne_zero_lem_252 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem core_arithmetic_ne_zero_lem_368 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (v (x / y)) = IsPolynomialRingsIffPred48 (v x) - IsPolynomialRingsIffPred48 (v y) := by
  rw [v.map_div, combinatorics_graph_eq_lem_4784 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem core_arithmetic_prop_lem_2672 (hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → n ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧
    n - e ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)) {x : F} (hx : x ≠ 0) :
    MatrixLinearNs380 (n - min e (max (IsPolynomialRingsIffPred48 (v x)) (-IsPolynomialRingsIffPred48 (v x)))) (v (artinGaloisDef_26 D x)) := by
  by_cases h0 : D x = 0; · left; simp [artinGaloisDef_26, h0]
  right
  have hom : IsPolynomialRingsIffPred48 (v (artinGaloisDef_26 D x)) = IsPolynomialRingsIffPred48 (v (D x)) - IsPolynomialRingsIffPred48 (v x) := core_arithmetic_ne_zero_lem_368 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (IsPolynomialRingsIffPred48 (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have h_le_hyp_12454 : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have h_integrable_hyp_64 : D x⁻¹ ≠ 0 := by rw [h_le_hyp_12454]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have h_eq_hyp_7176 : IsPolynomialRingsIffPred48 (v x⁻¹) = -IsPolynomialRingsIffPred48 (v x) := by
      rw [v.map_inv, polynomial_rings_eq_lem_1778 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ h_integrable_hyp_64).1 (by omega)
    rw [h_le_hyp_12454, Valuation.map_neg, v.map_div, v.map_pow,
      combinatorics_graph_eq_lem_4784 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      abs_ne_zero_lem_230 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def IsNormAbsLtPred (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem core_arithmetic_prop_lem_1720 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    MatrixLinearNs380 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [core_arithmetic_ne_zero_lem_368 v h0 hg]
  have := core_arithmetic_ne_zero_lem_752 ((v.ne_zero_iff).mpr h0) (by rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]) (hδ g); omega

theorem core_arithmetic_prop_lem_610 (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → n ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ n - e ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (h2 : (2 : F) ≠ 0) (val_fld_1784 : IsPolynomialRingsIffPred48 (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    MatrixLinearNs380 (min (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v g))) (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v h)))) (v (combinatoricsGraphDef_306 D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g := by
    simp only [symbol, artinGaloisDef_26]; field_simp
  have a1 : MatrixLinearNs380 (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v h))) (v (δ g / g * artinGaloisDef_26 D h)) := by
    rw [v.map_mul]; simpa [IsNormAbsLtPred] using MatrixLinearNs380.mul (core_arithmetic_prop_lem_1720 v δ core_arithmetic_eq_lem_15176 hδ hg) (core_arithmetic_prop_lem_2672 v D n e hD hh)
  have a2 : MatrixLinearNs380 (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v g))) (v (δ h / h * artinGaloisDef_26 D g)) := by
    rw [v.map_mul]; simpa [IsNormAbsLtPred] using MatrixLinearNs380.mul (core_arithmetic_prop_lem_1720 v δ core_arithmetic_eq_lem_15176 hδ hh) (core_arithmetic_prop_lem_2672 v D n e hD hg)
  have a3 := MatrixLinearNs380.core_arithmetic_prop_lem_12 v core_arithmetic_eq_lem_15176 (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := MatrixLinearNs380.core_arithmetic_eq_lem_300 a3 ((v.ne_zero_iff).mpr h2) (le_of_eq val_fld_1784)
  rw [← v.map_div] at this; simpa [combinatoricsGraphDef_306] using this

end J

section M
variable {F : Type} [Field F]

theorem core_arithmetic_lt_lem_210 (L : List F) (p : Fin L.length) : L.get p ∈ IsPolynomialRingsLePred30 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem artin_galois_mem_lem_1296 (L : List F) : (1 : F) ∈ IsPolynomialRingsLePred30 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem combinatorics_graph_mem_lem_190 (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ IsPolynomialRingsLePred30 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem core_arithmetic_mem_lem_662 {L : List F} {x : F} (hx : x ∈ L) : x ∈ IsPolynomialRingsLePred30 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact core_arithmetic_lt_lem_210 L p

theorem core_arithmetic_mem_lem_1042 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ IsPolynomialRingsLePred30 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact artin_galois_mem_lem_1296 L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact combinatorics_graph_mem_lem_190 L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem core_arithmetic_mem_lem_318 (i : Fin 4) : u i ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem core_arithmetic_mem_lem_32 (i j : Fin 4) : u i + u j ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem combinatorics_graph_mem_lem_328 (i j : Fin 4) : artinGaloisDef_26 D (u i / u j) ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem combinatorics_graph_mem_lem_270 (i j k : Fin 4) : combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k) ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem combinatorics_graph_mem_lem_322 (i : Fin 3) : combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure CoreArithmeticNs3170 (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0
  IsSubmoduleMatrixMatrixIffPred : CoreArithmeticOneNs D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → n ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ n - e ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  val_fld_1784 : IsPolynomialRingsIffPred48 (v 2) = 0
  t1 : ∀ i, IsPolynomialRingsIffPred48 (w (u i)) = IsPolynomialRingsIffPred48 (v (u i))
  t2 : ∀ i j, IsPolynomialRingsIffPred48 (w (u i + u j)) = IsPolynomialRingsIffPred48 (v (u i + u j))
  matrix_linear_le_lem_2088 : ∀ i j, IsPolynomialRingsIffPred48 (w (artinGaloisDef_26 D (u i / u j))) = IsPolynomialRingsIffPred48 (v (artinGaloisDef_26 D (u i / u j)))
  matrix_linear_lt_lem_352 : ∀ i j k, IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k))) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  core_arithmetic_le_lem_5742 : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : IsPolynomialRingsIffPred48 (norm_le_lem w u) = m0
  ord : ∀ i, IsPolynomialRingsIffPred48 (v (u i)) - m0 = 0 ∨ a ≤ IsPolynomialRingsIffPred48 (v (u i)) - m0

theorem combinatorics_graph_eq_lem_5604 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem core_arithmetic_prop_lem_2034 {D : Derivation K F F} {u : Fin 4 → F} (h : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) :
    CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem CoreArithmeticNs3170.combinatoricsGraphDef_24 {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    CoreArithmeticNs3170 v w D δ n e a m0 (u ∘ σ) where
  core_arithmetic_eq_lem_15176 := h.core_arithmetic_eq_lem_15176
  IsSubmoduleMatrixMatrixIffPred := core_arithmetic_prop_lem_2034 h.IsSubmoduleMatrixMatrixIffPred σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  val_fld_1784 := h.val_fld_1784
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  matrix_linear_le_lem_2088 i j := h.matrix_linear_le_lem_2088 (σ i) (σ j)
  matrix_linear_lt_lem_352 i j k := h.matrix_linear_lt_lem_352 (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  core_arithmetic_le_lem_5742 i j k := h.core_arithmetic_le_lem_5742 (σ i) (σ j) (σ k)
  hnA := by rw [combinatorics_graph_eq_lem_5604]; exact h.hnA
  ord i := h.ord (σ i)

theorem MatrixLinearNs380.mvpoly_poly_eq_lem_4 {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : IsPolynomialRingsIffPred48 (w x) = IsPolynomialRingsIffPred48 (v x)) (h : MatrixLinearNs380 b (v x)) :
    MatrixLinearNs380 b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem CoreArithmeticNs3170.core_arithmetic_ne_zero_lem_460 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : norm_le_lem w u ≠ 0 := by
  have : w (u 0) ≤ norm_le_lem w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.IsSubmoduleMatrixMatrixIffPred.ne 0))) this)

theorem CoreArithmeticNs3170.mvpoly_poly_eq_lem_20 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : ∃ j, IsPolynomialRingsIffPred48 (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold CoreArithmeticNs2070.norm_le_lem; rw [hj]

theorem CoreArithmeticNs3170.nat_deg_exists_lem_2 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ IsPolynomialRingsIffPred48 (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem CoreArithmeticNs3170.core_arithmetic_le_lem_584 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (IsPolynomialRingsIffPred48 (v x)) (IsPolynomialRingsIffPred48 (v y)) ≤ IsPolynomialRingsIffPred48 (v (x + y)) := by
  have := MatrixLinearNs380.add v h.core_arithmetic_eq_lem_15176 ((MatrixLinearNs380.self (v x)).mono (min_le_left _ _))
    ((MatrixLinearNs380.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem CoreArithmeticNs3170.core_arithmetic_le_lem_3362 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (IsPolynomialRingsIffPred48 (v (u i))) (IsPolynomialRingsIffPred48 (v (u j))) ≤ IsPolynomialRingsIffPred48 (v (u i + u j)) :=
  h.core_arithmetic_le_lem_584 (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j) (h.IsSubmoduleMatrixMatrixIffPred.off i j hij)

theorem CoreArithmeticNs3170.det_eq_lem_342 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (IsPolynomialRingsIffPred48 (v (u i + u j))) (IsPolynomialRingsIffPred48 (v (u j))) ≤ IsPolynomialRingsIffPred48 (v (u i)) := by
  have := h.core_arithmetic_le_lem_584 (h.IsSubmoduleMatrixMatrixIffPred.off i j hij) (neg_ne_zero.mpr (h.IsSubmoduleMatrixMatrixIffPred.ne j)) (by simpa using h.IsSubmoduleMatrixMatrixIffPred.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem CoreArithmeticNs3170.matrix_linear_eq_lem_3368 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.IsSubmoduleMatrixMatrixIffPred.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem CoreArithmeticNs3170.primeCardDef (h : CoreArithmeticNs3170 v w D δ n e a m0 u) :
    ¬ (0 < IsPolynomialRingsIffPred48 (v (u 0)) - m0 ∧ 0 < IsPolynomialRingsIffPred48 (v (u 1)) - m0 ∧ 0 < IsPolynomialRingsIffPred48 (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.IsSubmoduleMatrixMatrixIffPred.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < IsPolynomialRingsIffPred48 (v (u i)) - m0 → MatrixLinearNs380 (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := MatrixLinearNs380.mvpoly_poly_eq_lem_14 v (MatrixLinearNs380.add v h.core_arithmetic_eq_lem_15176 (MatrixLinearNs380.add v h.core_arithmetic_eq_lem_15176 (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.IsSubmoduleMatrixMatrixIffPred.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.mvpoly_poly_eq_lem_20
  have := h.nat_deg_exists_lem_2 0; have := h.nat_deg_exists_lem_2 1; have := h.nat_deg_exists_lem_2 2; have := h.nat_deg_exists_lem_2 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem CoreArithmeticNs3170.core_arithmetic_le_lem_4826 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (k : ℕ) : IsPolynomialRingsIffPred48 (norm_le_lem w u ^ k) ≤ k * m0 := by
  rw [abs_ne_zero_lem_230 h.core_arithmetic_ne_zero_lem_460, h.hnA]

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_11328 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i : Fin 4) : MatrixLinearNs380 (IsPolynomialRingsIffPred48 (v (u i))) (w (u i)) := by
  have := MatrixLinearNs380.self (w (u i)); rwa [h.t1] at this

theorem CoreArithmeticNs3170.core_arithmetic_prop_lem_980 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i j : Fin 4) :
    MatrixLinearNs380 (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (v (u j)))) (w (artinGaloisDef_26 D (u i / u j))) := by
  refine MatrixLinearNs380.mvpoly_poly_eq_lem_4 (h.matrix_linear_le_lem_2088 i j) ?_
  have := core_arithmetic_prop_lem_2672 v D n e h.hD (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j))
  rwa [core_arithmetic_ne_zero_lem_368 v (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j)] at this

theorem CoreArithmeticNs3170.pp (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i j : Fin 4) :
    MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (LevelSeven.pp D w u i j) := by
  unfold LevelSeven.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (MatrixLinearNs380.core_arithmetic_eq_lem_300 (((h.core_arithmetic_eq_lem_11328 i).mul (h.core_arithmetic_eq_lem_11328 j)).mul ((h.core_arithmetic_prop_lem_980 i j).pow 7)) (pow_ne_zero 2 h.core_arithmetic_ne_zero_lem_460)
    (h.core_arithmetic_le_lem_4826 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [IsNormAbsLtPred]; push_cast; omega

theorem CoreArithmeticNs3170.tensor_liouville_eq_lem (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (LevelSeven.tensor_liouville_eq_lem D w u) :=
  MatrixLinearNs380.abs_eq_lem_14 fun c => h.pp c.1 c.2

theorem CoreArithmeticNs3170.polynomial_rings_eq_lem_2 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (LevelSeven.polynomial_rings_eq_lem_2 D w u) :=
  MatrixLinearNs380.max (h.pp 0 1) (h.pp 2 3)

theorem CoreArithmeticNs3170.core_arithmetic_ne_zero_lem_486 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : LevelSeven.tensor_liouville_eq_lem D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.IsSubmoduleMatrixMatrixIffPred.core_arithmetic_exists_lem_1016
  have hp : LevelSeven.pp D w u i j ≠ 0 := by
    unfold LevelSeven.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.core_arithmetic_ne_zero_lem_460)
    exact mul_ne_zero (mul_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j))))
  have : LevelSeven.pp D w u i j ≤ LevelSeven.tensor_liouville_eq_lem D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem CoreArithmeticNs3170.prod_prop_lem_12 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) :
    MatrixLinearNs380 (IsPolynomialRingsIffPred48 (v (u 0)) + IsPolynomialRingsIffPred48 (v (u 1)) + IsPolynomialRingsIffPred48 (v (u 2)) + IsPolynomialRingsIffPred48 (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.core_arithmetic_eq_lem_11328 0).mul (h.core_arithmetic_eq_lem_11328 1)).mul (h.core_arithmetic_eq_lem_11328 2)).mul (h.core_arithmetic_eq_lem_11328 3)

theorem CoreArithmeticNs3170.core_arithmetic_prop_lem_3080 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i j k : Fin 4) :
    MatrixLinearNs380 (min (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v (u i)) - IsPolynomialRingsIffPred48 (v (u k)))) (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v (u j)) - IsPolynomialRingsIffPred48 (v (u k)))))
      (w (combinatoricsGraphDef_306 D δ (u i / u k) (u j / u k))) := by
  refine MatrixLinearNs380.mvpoly_poly_eq_lem_4 (h.matrix_linear_lt_lem_352 i j k) ?_
  have := core_arithmetic_prop_lem_610 v D δ n e h.core_arithmetic_eq_lem_15176 h.hδ h.hD h.h2 h.val_fld_1784 (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne k))
    (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne j) (h.IsSubmoduleMatrixMatrixIffPred.ne k))
  rwa [core_arithmetic_ne_zero_lem_368 v (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne k), core_arithmetic_ne_zero_lem_368 v (h.IsSubmoduleMatrixMatrixIffPred.ne j) (h.IsSubmoduleMatrixMatrixIffPred.ne k)] at this

theorem CoreArithmeticNs3170.det_deriv_eq_lem_6 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) :
    MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (LevelSeven.det_deriv_eq_lem_6 D w δ u) := by
  unfold LevelSeven.det_deriv_eq_lem_6
  rw [w.map_mul, w.map_pow]
  refine (MatrixLinearNs380.core_arithmetic_eq_lem_300 (h.prod_prop_lem_12.mul ((h.core_arithmetic_prop_lem_3080 1 2 3).pow 7)) (pow_ne_zero 4 h.core_arithmetic_ne_zero_lem_460) (h.core_arithmetic_le_lem_4826 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.nat_deg_exists_lem_2 0; have := h.nat_deg_exists_lem_2 1; have := h.nat_deg_exists_lem_2 2; have := h.nat_deg_exists_lem_2 3
  simp only [IsNormAbsLtPred]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_884 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (i j : Fin 4) :
    IsPolynomialRingsIffPred48 (Max.max (w (u i)) (w (u j))) = min (IsPolynomialRingsIffPred48 (v (u i))) (IsPolynomialRingsIffPred48 (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → IsPolynomialRingsIffPred48 (v (u j)) ≤ IsPolynomialRingsIffPred48 (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.IsSubmoduleMatrixMatrixIffPred.ne j)))]; exact hle
    have := core_arithmetic_le_lem_4214 v h.core_arithmetic_eq_lem_15176 (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j)) (h.x1 i j h1)
    rw [core_arithmetic_ne_zero_lem_368 v (h.IsSubmoduleMatrixMatrixIffPred.ne i) (h.IsSubmoduleMatrixMatrixIffPred.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem CoreArithmeticNs3170.matrix_linear_eq_of_mvpoly_poly_lem_4 (h : CoreArithmeticNs3170 v w D δ n e a m0 u) : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≠ 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) ∧
    IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w u) ≤ IsPolynomialRingsIffPred48 (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.IsSubmoduleMatrixMatrixIffPred.ne _)
  have s1 := h.core_arithmetic_le_lem_3362 (i := 0) (j := 1) (by decide)
  have s2 := h.core_arithmetic_le_lem_3362 (i := 2) (j := 3) (by decide)
  have h_sum_mem_hyp_66 : IsPolynomialRingsIffPred48 (v (u 0 + u 1)) = IsPolynomialRingsIffPred48 (v (u 2 + u 3)) := by rw [h.matrix_linear_eq_lem_3368, Valuation.map_neg]
  have := h.nat_deg_exists_lem_2 0; have := h.nat_deg_exists_lem_2 1; have := h.nat_deg_exists_lem_2 2; have := h.nat_deg_exists_lem_2 3
  unfold CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.core_arithmetic_ne_zero_lem_460, ?_⟩
    rw [combinatorics_graph_eq_lem_4784 (hm 0 1) h.core_arithmetic_ne_zero_lem_460, h.core_arithmetic_eq_lem_884, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.core_arithmetic_ne_zero_lem_460, ?_⟩
    rw [combinatorics_graph_eq_lem_4784 (hm 2 3) h.core_arithmetic_ne_zero_lem_460, h.core_arithmetic_eq_lem_884, h.hnA]; omega

theorem CoreArithmeticNs3170.sum_ne_zero_of_abs_lem (h : CoreArithmeticNs3170 v w D δ n e a m0 u) (hN : MatrixLinearExpansionNs D w u)
    (hj : IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_558 D δ u)) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ u))) :
    MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7) * norm_le_lem w u ^ 3) := by
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := h.IsSubmoduleMatrixMatrixIffPred.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → IsPolynomialRingsIffPred48 (v (u k)) ≤ IsPolynomialRingsIffPred48 (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.IsSubmoduleMatrixMatrixIffPred.ne k)))]
      exact le_of_lt hk
    have := core_arithmetic_le_lem_4214 v h.core_arithmetic_eq_lem_15176 (div_ne_zero matrix_linear_le_lem_662 (h.IsSubmoduleMatrixMatrixIffPred.ne k)) (h.core_arithmetic_le_lem_5742 0 1 k h1)
    rw [core_arithmetic_ne_zero_lem_368 v matrix_linear_le_lem_662 (h.IsSubmoduleMatrixMatrixIffPred.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have matrix_linear_eq_lem_12938 := cr 3 hN.2.2
  have h_ne_hyp_74 : MatrixLinearNs380 (IsPolynomialRingsIffPred48 (v (u 0 + u 1)) + min (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v (u 1)) - IsPolynomialRingsIffPred48 (v (u 3))))
      (IsNormAbsLtPred n e (IsPolynomialRingsIffPred48 (v (u 0 + u 1)) - IsPolynomialRingsIffPred48 (v (u 3)))) - (IsPolynomialRingsIffPred48 (v (u 1)) + IsPolynomialRingsIffPred48 (v (u 3))))
      (v (combinatoricsGraphDef_558 D δ u)) := by
    have := core_arithmetic_prop_lem_610 v D δ n e h.core_arithmetic_eq_lem_15176 h.hδ h.hD h.h2 h.val_fld_1784 (div_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne 1) (h.IsSubmoduleMatrixMatrixIffPred.ne 3))
      (div_ne_zero matrix_linear_le_lem_662 (h.IsSubmoduleMatrixMatrixIffPred.ne 3))
    rw [core_arithmetic_ne_zero_lem_368 v (h.IsSubmoduleMatrixMatrixIffPred.ne 1) (h.IsSubmoduleMatrixMatrixIffPred.ne 3), core_arithmetic_ne_zero_lem_368 v matrix_linear_le_lem_662 (h.IsSubmoduleMatrixMatrixIffPred.ne 3)] at this
    have hd := MatrixLinearNs380.core_arithmetic_eq_lem_300 ((MatrixLinearNs380.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.IsSubmoduleMatrixMatrixIffPred.ne 1) (h.IsSubmoduleMatrixMatrixIffPred.ne 3)))
      (le_of_eq (core_arithmetic_ne_zero_lem_200 v (h.IsSubmoduleMatrixMatrixIffPred.ne 1) (h.IsSubmoduleMatrixMatrixIffPred.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [combinatoricsGraphDef_558] using hd
  have hw := MatrixLinearNs380.mvpoly_poly_eq_lem_4 hj h_ne_hyp_74
  rw [w.map_mul, w.map_pow]
  refine ((h.prod_prop_lem_12.mul (hw.pow 7)).mul (MatrixLinearNs380.self (norm_le_lem w u ^ 3))).mono ?_
  rw [abs_ne_zero_lem_230 h.core_arithmetic_ne_zero_lem_460, h.hnA]
  have t := h.det_eq_lem_342 (i := 0) (j := 1) (by decide)
  have s := h.core_arithmetic_le_lem_3362 (i := 0) (j := 1) (by decide)
  have mvpolyPolyDef_720 := h.primeCardDef
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.nat_deg_exists_lem_2 0; have := h.nat_deg_exists_lem_2 1; have := h.nat_deg_exists_lem_2 2; have := h.nat_deg_exists_lem_2 3
  simp only [IsNormAbsLtPred]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem combinatorics_graph_lt_lem_516 (x : Fin 4 → F) :
    core_arithmetic_prop_lem_170 x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem CoreArithmeticNs3170.core_arithmetic_prop_lem_1886 (h : CoreArithmeticNs3170 v w D δ n e a m0 u)
    (hj : MatrixLinearExpansionNs D w u → IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_558 D δ u)) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ u)))
    (h_step_hyp_34094 : CoreArithmeticNs3170 v w D δ n e a m0 (core_arithmetic_prop_lem_170 u)) :
    MatrixLinearNs380 (7 * n + min (a - 7 * e) 0) (LevelSeven.prodDef_92 D w δ u) := by
  unfold LevelSeven.prodDef_92
  split_ifs with hN
  · exact h.sum_ne_zero_of_abs_lem hN (hj hN)
  · exact h.det_deriv_eq_lem_6
  · exact h_step_hyp_34094.det_deriv_eq_lem_6

theorem CoreArithmeticNs3170.core_arithmetic_ne_zero_lem_696 (h : CoreArithmeticNs3170 v w D δ n e a m0 u)
    (hj : MatrixLinearExpansionNs D w u → IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_558 D δ u)) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ u)))
    (h_step_hyp_34094 : CoreArithmeticNs3170 v w D δ n e a m0 (core_arithmetic_prop_lem_170 u)) :
    MatrixLinearNs380 (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven.combinatoricsGraphDef_342 D w δ u) ∧ LevelSeven.combinatoricsGraphDef_342 D w δ u ≠ 0 := by
  obtain ⟨core_arithmetic_eq_zero_of_matrix_lem_2, core_arithmetic_eq_lem_10570, core_arithmetic_eq_lem_23130⟩ := h.matrix_linear_eq_of_mvpoly_poly_lem_4
  have hjs := h.core_arithmetic_prop_lem_1886 hj h_step_hyp_34094
  have matrix_linear_le_lem_662 : u 0 + u 1 ≠ 0 := h.IsSubmoduleMatrixMatrixIffPred.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / norm_le_lem w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr matrix_linear_le_lem_662) h.core_arithmetic_ne_zero_lem_460
  have h_step_hyp_14392 : IsPolynomialRingsIffPred48 (w (u 0 + u 1) / norm_le_lem w u) = IsPolynomialRingsIffPred48 (v (u 0 + u 1)) - m0 := by
    rw [combinatorics_graph_eq_lem_4784 ((w.ne_zero_iff).mpr matrix_linear_le_lem_662) h.core_arithmetic_ne_zero_lem_460, h.t2, h.hnA]
  have h_step_hyp_22008 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * LevelSeven.tensor_liouville_eq_lem D w u ^ 2 / CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.core_arithmetic_ne_zero_lem_486))
      (pow_ne_zero _ core_arithmetic_eq_zero_of_matrix_lem_2))
  have he := h.he; have ha := h.ha
  unfold LevelSeven.combinatoricsGraphDef_342
  refine ⟨MatrixLinearNs380.max (MatrixLinearNs380.max ?_ ?_) (MatrixLinearNs380.max ?_ ?_), ?_⟩
  · exact ((h.tensor_liouville_eq_lem.mul h.polynomial_rings_eq_lem_2).pow 7).mono (by push_cast; omega)
  · refine ((MatrixLinearNs380.core_arithmetic_eq_lem_300 (((MatrixLinearNs380.self _).pow 7).mul (h.tensor_liouville_eq_lem.pow 2)) (pow_ne_zero 5 core_arithmetic_eq_zero_of_matrix_lem_2)
      (le_of_eq (abs_ne_zero_lem_230 core_arithmetic_eq_zero_of_matrix_lem_2 5))).pow 7).mono ?_
    rw [h_step_hyp_14392]; push_cast; omega
  · exact (((((MatrixLinearNs380.self (CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4 w u)).mono core_arithmetic_eq_lem_10570).mul h.tensor_liouville_eq_lem).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_hyp_22008) (le_max_of_le_left (le_max_right _ _)))

theorem CoreArithmeticNs3170.PolynomialRingsNs1248 (h : CoreArithmeticNs3170 v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, MatrixLinearExpansionNs D w (coreArithmeticDef_2112 t u) →
      IsPolynomialRingsIffPred48 (w (combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 t u))) = IsPolynomialRingsIffPred48 (v (combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 t u)))) :
    MatrixLinearNs380 (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven.PolynomialRingsNs1248 D w δ u) ∧ LevelSeven.PolynomialRingsNs1248 D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold LevelSeven.PolynomialRingsNs1248
  split_ifs with hz
  · have g : CoreArithmeticNs3170 v w D δ n e a m0 (coreArithmeticDef_2112 hz.choose u) := h.combinatoricsGraphDef_24 _
    have ga : CoreArithmeticNs3170 v w D δ n e a m0 (core_arithmetic_prop_lem_170 (coreArithmeticDef_2112 hz.choose u)) := by
      rw [combinatorics_graph_lt_lem_516]; exact g.combinatoricsGraphDef_24 _
    exact g.core_arithmetic_ne_zero_lem_696 (hj _) ga
  · refine ⟨((MatrixLinearNs380.max h.tensor_liouville_eq_lem (MatrixLinearNs380.abs_eq_lem_14 fun k => (h.combinatoricsGraphDef_24 (Equiv.swap 0 k)).det_deriv_eq_lem_6)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.core_arithmetic_ne_zero_lem_486)
      (le_max_left _ _)))⟩

end R

end CoreArithmeticVNs

theorem CoreArithmeticVNs : IsWittSubspaceNeZeroPred48 := by
  intro K F _ _ _ _ _ D u h_exists_hyp_20 w δ v n e a hP he ha hD hδ h_step_hyp_30152 h_le_hyp_2206
  have core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = 0 := hP.1
  have hmem : ∀ g ∈ complex_analytic_eq_lem_98 D δ u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) := fun g hg =>
    (h_le_hyp_2206 g (CoreArithmeticVNs.core_arithmetic_mem_lem_662 hg)).1
  have hx : ∀ x y, x ∈ complex_analytic_eq_lem_98 D δ u → y ∈ complex_analytic_eq_lem_98 D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (h_le_hyp_2206 _ (CoreArithmeticVNs.core_arithmetic_mem_lem_1042 hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have val_fld_1784 : IsPolynomialRingsIffPred48 (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨core_arithmetic_eq_lem_13294, -, h_step_hyp_29518⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨artinGaloisDef_1574, -, h_ne_hyp_74⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, IsPolynomialRingsIffPred48 (v (u core_arithmetic_eq_lem_13294)) ≤ IsPolynomialRingsIffPred48 (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u core_arithmetic_eq_lem_13294) := by
      rw [← h_step_hyp_29518]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u core_arithmetic_eq_lem_13294) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h_exists_hyp_20.ne core_arithmetic_eq_lem_13294)))]; exact hle
    have := CoreArithmeticVNs.core_arithmetic_le_lem_4214 v core_arithmetic_eq_lem_15176 (div_ne_zero (h_exists_hyp_20.ne i) (h_exists_hyp_20.ne core_arithmetic_eq_lem_13294))
      (hx _ _ (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u i) (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u core_arithmetic_eq_lem_13294) (h_exists_hyp_20.ne core_arithmetic_eq_lem_13294) h1)
    rw [CoreArithmeticVNs.core_arithmetic_ne_zero_lem_368 v (h_exists_hyp_20.ne i) (h_exists_hyp_20.ne core_arithmetic_eq_lem_13294)] at this; omega
  have lv : ∀ i, IsPolynomialRingsIffPred48 (v (u artinGaloisDef_1574)) ≤ IsPolynomialRingsIffPred48 (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u artinGaloisDef_1574) := by
      rw [← h_ne_hyp_74]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact CoreArithmeticVNs.core_arithmetic_ne_zero_lem_752 ((v.ne_zero_iff).mpr (h_exists_hyp_20.ne i)) (by rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]) hle
  have h_eq_hyp_8556 : IsPolynomialRingsIffPred48 (norm_le_lem v u) = IsPolynomialRingsIffPred48 (norm_le_lem w u) := by
    unfold CoreArithmeticNs2070.norm_le_lem; rw [h_step_hyp_29518, h_ne_hyp_74, hmem _ (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u core_arithmetic_eq_lem_13294)]
    have := lw artinGaloisDef_1574; have := lv core_arithmetic_eq_lem_13294; omega
  have G : CoreArithmeticVNs.CoreArithmeticNs3170 v w D δ n e a (IsPolynomialRingsIffPred48 (norm_le_lem w u)) u :=
    { core_arithmetic_eq_lem_15176 := core_arithmetic_eq_lem_15176, IsSubmoduleMatrixMatrixIffPred := h_exists_hyp_20, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, val_fld_1784 := val_fld_1784
      t1 := fun i => hmem _ (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u i)
      t2 := fun i j => hmem _ (CoreArithmeticVNs.core_arithmetic_mem_lem_32 D δ u i j)
      matrix_linear_le_lem_2088 := fun i j => hmem _ (CoreArithmeticVNs.combinatorics_graph_mem_lem_328 D δ u i j)
      matrix_linear_lt_lem_352 := fun i j k => hmem _ (CoreArithmeticVNs.combinatorics_graph_mem_lem_270 D δ u i j k)
      x1 := fun i j => hx _ _ (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u i) (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u j) (h_exists_hyp_20.ne j)
      core_arithmetic_le_lem_5742 := fun i j k =>
        hx _ _ (CoreArithmeticVNs.core_arithmetic_mem_lem_32 D δ u i j) (CoreArithmeticVNs.core_arithmetic_mem_lem_318 D δ u k) (h_exists_hyp_20.ne k)
      hnA := rfl
      ord := fun i => by have := h_step_hyp_30152 i; unfold LevelSeven.nat_deg_exists_lem at this; rwa [h_eq_hyp_8556] at this }
  obtain ⟨h1, h0⟩ := G.PolynomialRingsNs1248 (fun t _ => hmem _ (CoreArithmeticVNs.combinatorics_graph_mem_lem_322 D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end Arithmetic2.LevelSeven
