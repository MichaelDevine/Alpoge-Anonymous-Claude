import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs136

theorem combinatorics_graph_eq_lem_802 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem combinatorics_graph_eq_zero_lem_506 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, combinatorics_graph_eq_lem_802]; simp

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem polynomial_rings_eq_lem_1778 (a : Γ) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [combinatorics_graph_eq_zero_lem_506]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, combinatorics_graph_eq_lem_802, combinatorics_graph_eq_lem_802]
  simp

theorem abs_le_lem_2278 {a b : Γ} (ha : 0 ≤ IsPolynomialRingsIffPred48 a) (hb : 0 ≤ IsPolynomialRingsIffPred48 b) : 0 ≤ IsPolynomialRingsIffPred48 (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [combinatorics_graph_eq_zero_lem_506]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [combinatorics_graph_eq_zero_lem_506]
  rw [artin_galois_ne_zero_lem_252 h1 h2]; omega

theorem abs_le_lem_1958 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a ≤ 0) (hb : IsPolynomialRingsIffPred48 b ≤ 0) : IsPolynomialRingsIffPred48 (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [combinatorics_graph_eq_zero_lem_506]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [combinatorics_graph_eq_zero_lem_506]
  rw [artin_galois_ne_zero_lem_252 h1 h2]; omega

theorem abs_le_lem_1528 {a : Γ} (ha : 0 ≤ IsPolynomialRingsIffPred48 a) (n : ℕ) : 0 ≤ IsPolynomialRingsIffPred48 (a ^ n) := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ]; exact abs_le_lem_2278 ih ha

theorem abs_le_lem_2028 {a : Γ} (ha : IsPolynomialRingsIffPred48 a ≤ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ]; exact abs_le_lem_1958 ih ha

theorem combinatorics_graph_le_lem_2814 {a b : Γ} (ha : 0 ≤ IsPolynomialRingsIffPred48 a) (hb : IsPolynomialRingsIffPred48 b ≤ 0) : 0 ≤ IsPolynomialRingsIffPred48 (a / b) := by
  rw [div_eq_mul_inv]; exact abs_le_lem_2278 ha (by rw [polynomial_rings_eq_lem_1778]; omega)

theorem combinatorics_graph_le_lem_2832 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a ≤ 0) (hb : 0 ≤ IsPolynomialRingsIffPred48 b) : IsPolynomialRingsIffPred48 (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact abs_le_lem_1958 ha (by rw [polynomial_rings_eq_lem_1778]; omega)

theorem abs_le_lem_806 {a b : Γ} (ha : 0 ≤ IsPolynomialRingsIffPred48 a) (hb : 0 ≤ IsPolynomialRingsIffPred48 b) : 0 ≤ IsPolynomialRingsIffPred48 (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem abs_le_lem_988 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a ≤ 0) (hb : IsPolynomialRingsIffPred48 b ≤ 0) : IsPolynomialRingsIffPred48 (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem abs_le_lem_1188 {a b : Γ} (ha : 0 ≤ IsPolynomialRingsIffPred48 a) (hb : 0 ≤ IsPolynomialRingsIffPred48 b) : 0 ≤ IsPolynomialRingsIffPred48 (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem abs_eq_zero_lem_56 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a ≤ 0) (hb : IsPolynomialRingsIffPred48 b ≤ 0) : IsPolynomialRingsIffPred48 (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem combinatorics_graph_eq_zero_lem_22 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem combinatorics_graph_le_lem_954 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ IsPolynomialRingsIffPred48 (f i)) :
    0 ≤ IsPolynomialRingsIffPred48 (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ IsPolynomialRingsIffPred48 a) (by rw [combinatorics_graph_eq_zero_lem_22]; simp [combinatorics_graph_eq_zero_lem_506])
    (fun _ ha _ hb => abs_le_lem_806 ha hb) (fun i _ => h i)

theorem combinatorics_graph_le_lem_2396 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, IsPolynomialRingsIffPred48 (f i) ≤ 0) :
    IsPolynomialRingsIffPred48 (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => IsPolynomialRingsIffPred48 a ≤ 0) (by rw [combinatorics_graph_eq_zero_lem_22]; simp [combinatorics_graph_eq_zero_lem_506])
    (fun _ ha _ hb => abs_le_lem_988 ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem combinatorics_graph_eq_lem_2164 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem combinatorics_graph_eq_lem_2150 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem combinatorics_graph_eq_lem_1552 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact combinatorics_graph_eq_lem_2164 hx (combinatorics_graph_eq_lem_2150 hy)

theorem combinatorics_graph_eq_lem_4066 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem combinatorics_graph_eq_lem_2362 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem combinatorics_graph_eq_lem_4904 : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def CoreArithmeticNs4006 (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem combinatorics_graph_eq_lem_6008 {v : Fin 4 → F} (h : CoreArithmeticNs4006 R v) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticNs4006 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem combinatorics_graph_eq_lem_5374 {v : Fin 4 → F} (h : CoreArithmeticNs4006 R v) (i : Fin 3) : CoreArithmeticNs4006 R (coreArithmeticDef_2112 i v) :=
  combinatorics_graph_eq_lem_6008 h _

theorem combinatorics_graph_exists_lem_226 {v : Fin 4 → F} (h : CoreArithmeticNs4006 R v) : CoreArithmeticNs4006 R (core_arithmetic_prop_lem_170 v) := by
  have key : ∀ i, ∃ j, core_arithmetic_prop_lem_170 v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem combinatorics_graph_mem_lem_328 (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : Arithmetic2.LevelSeven.artinGaloisDef_26 D g ∈ R := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_26; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem combinatorics_graph_mem_lem_270 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : Arithmetic2.LevelSeven.combinatoricsGraphDef_306 D δ g h ∈ R := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_306 Arithmetic2.CoreArithmeticNs2070.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (combinatorics_graph_eq_lem_2164 hg hh).2) combinatorics_graph_eq_lem_4904.2

theorem coeff_mem_of_inj_lem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : Arithmetic2.LevelSeven.sum_eq_lem_32 D δ q g h ∈ R := by
  unfold Arithmetic2.LevelSeven.sum_eq_lem_32
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (combinatorics_graph_eq_lem_2362 hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (combinatorics_graph_eq_lem_2362 hh 2).2
  have a := combinatorics_graph_mem_lem_270 hD hδ hg hh
  have b := combinatorics_graph_mem_lem_328 hD hg
  have c := combinatorics_graph_mem_lem_328 hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem combinatorics_graph_eq_zero_lem_614 (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) {x : F} (hx : U R x) : IsPolynomialRingsIffPred48 (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, polynomial_rings_eq_lem_1778] at h2; omega

end

end CombinatoricsGraphNs136

namespace CombinatoricsGraphNs136

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem combinatorics_graph_eq_zero_lem_578 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem combinatorics_graph_eq_zero_lem_566 (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : IsPolynomialRingsIffPred48 (norm_le_lem w v) = 0 := by
  unfold Arithmetic2.CoreArithmeticNs2070.norm_le_lem
  have h1 := combinatorics_graph_le_lem_954 Finset.univ (fun i => w (v i)) fun i => (combinatorics_graph_eq_zero_lem_614 hw (core_arithmetic_eq_lem_15176 i i).1).ge
  have h2 := combinatorics_graph_le_lem_2396 Finset.univ (fun i => w (v i)) fun i => (combinatorics_graph_eq_zero_lem_614 hw (core_arithmetic_eq_lem_15176 i i).1).le
  omega

theorem combinatorics_graph_eq_zero_lem_138 (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) = 0 := by
  unfold Arithmetic2.CoreArithmeticNs2070.matrix_linear_eq_of_mvpoly_poly_lem_4
  have a : ∀ i, IsPolynomialRingsIffPred48 (w (v i)) = 0 := fun i => combinatorics_graph_eq_zero_lem_614 hw (core_arithmetic_eq_lem_15176 i i).1
  have n := combinatorics_graph_eq_zero_lem_566 hw core_arithmetic_eq_lem_15176
  have h1 := combinatorics_graph_le_lem_2814 (abs_le_lem_1188 (abs_le_lem_806 (a 0).ge (a 1).ge) (abs_le_lem_806 (a 2).ge (a 3).ge)) n.le
  have h2 := combinatorics_graph_le_lem_2832 (abs_eq_zero_lem_56 (abs_le_lem_988 (a 0).le (a 1).le) (abs_le_lem_988 (a 2).le (a 3).le)) n.ge
  omega

theorem combinatorics_graph_le_lem_3156 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) (i j : Fin 4) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.pp D w v i j) := by
  unfold Arithmetic2.LevelSeven.pp
  exact combinatorics_graph_le_lem_2814 (hw _ (mul_mem (mul_mem (core_arithmetic_eq_lem_15176 i i).1.1 (core_arithmetic_eq_lem_15176 j j).1.1)
    (pow_mem (combinatorics_graph_mem_lem_328 hD (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 i i).1 (core_arithmetic_eq_lem_15176 j j).1)) 7))) (abs_le_lem_2028 (combinatorics_graph_eq_zero_lem_566 hw core_arithmetic_eq_lem_15176).le 2)

theorem combinatorics_graph_le_lem_572 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.tensor_liouville_eq_lem D w v) := by
  unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
  exact combinatorics_graph_le_lem_954 _ _ fun c => combinatorics_graph_le_lem_3156 hD hw core_arithmetic_eq_lem_15176 c.1 c.2

theorem combinatorics_graph_le_lem_1686 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2 D w v) := by
  unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2
  exact abs_le_lem_806 (combinatorics_graph_le_lem_3156 hD hw core_arithmetic_eq_lem_15176 0 1) (combinatorics_graph_le_lem_3156 hD hw core_arithmetic_eq_lem_15176 2 3)

theorem combinatorics_graph_le_lem_1174 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g))
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.det_deriv_eq_lem_6 D w δ v) := by
  unfold Arithmetic2.LevelSeven.det_deriv_eq_lem_6
  exact combinatorics_graph_le_lem_2814 (hw _ (mul_mem (prod_mem fun i _ => (core_arithmetic_eq_lem_15176 i i).1.1)
    (pow_mem (combinatorics_graph_mem_lem_270 hD hδ (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 1 1).1 (core_arithmetic_eq_lem_15176 3 3).1) (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 2 2).1 (core_arithmetic_eq_lem_15176 3 3).1)) 7)))
    (abs_le_lem_2028 (combinatorics_graph_eq_zero_lem_566 hw core_arithmetic_eq_lem_15176).le 4)

theorem combinatorics_graph_mem_lem_322 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) :
    Arithmetic2.LevelSeven.combinatoricsGraphDef_558 D δ v ∈ R := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_558
  exact combinatorics_graph_eq_zero_lem_578 (mul_mem (core_arithmetic_eq_lem_15176 0 1).2.1
    (combinatorics_graph_mem_lem_270 hD hδ (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 1 1).1 (core_arithmetic_eq_lem_15176 3 3).1) (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 0 1).2 (core_arithmetic_eq_lem_15176 3 3).1)))
    (combinatorics_graph_eq_lem_2164 (core_arithmetic_eq_lem_15176 1 1).1 (core_arithmetic_eq_lem_15176 3 3).1)

theorem combinatorics_graph_le_lem_296 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g))
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.prodDef_92 D w δ v) := by
  unfold Arithmetic2.LevelSeven.prodDef_92
  split_ifs
  · exact abs_le_lem_2278 (hw _ (mul_mem (prod_mem fun i _ => (core_arithmetic_eq_lem_15176 i i).1.1)
      (pow_mem (combinatorics_graph_mem_lem_322 hD hδ core_arithmetic_eq_lem_15176) 7))) (abs_le_lem_1528 (combinatorics_graph_eq_zero_lem_566 hw core_arithmetic_eq_lem_15176).ge 3)
  · exact combinatorics_graph_le_lem_1174 hD hδ hw core_arithmetic_eq_lem_15176
  · exact combinatorics_graph_le_lem_1174 hD hδ hw (combinatorics_graph_exists_lem_226 core_arithmetic_eq_lem_15176)

theorem combinatorics_graph_le_lem_2642 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g))
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ v) := by
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342
  have e := combinatorics_graph_le_lem_572 hD hw core_arithmetic_eq_lem_15176
  have n := combinatorics_graph_le_lem_1686 hD hw core_arithmetic_eq_lem_15176
  have s := combinatorics_graph_eq_zero_lem_138 hw core_arithmetic_eq_lem_15176
  have j := combinatorics_graph_le_lem_296 hD hδ hw core_arithmetic_eq_lem_15176
  have a : IsPolynomialRingsIffPred48 (w (v 0 + v 1)) = 0 := combinatorics_graph_eq_zero_lem_614 hw (core_arithmetic_eq_lem_15176 0 1).2
  have m := combinatorics_graph_eq_zero_lem_566 hw core_arithmetic_eq_lem_15176
  exact abs_le_lem_806 (abs_le_lem_806 (abs_le_lem_1528 (abs_le_lem_2278 e n) 7)
    (abs_le_lem_1528 (combinatorics_graph_le_lem_2814 (abs_le_lem_2278 (abs_le_lem_1528 (combinatorics_graph_le_lem_2814 a.ge m.le) 7) (abs_le_lem_1528 e 2)) (abs_le_lem_2028 s.le 5)) 7))
    (abs_le_lem_806 (abs_le_lem_2278 (abs_le_lem_1528 (abs_le_lem_2278 s.ge e) 6) (abs_le_lem_1528 j 8)) (abs_le_lem_1528 j 14))

theorem combinatorics_graph_le_lem_2082 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g))
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ v) := by
  unfold Arithmetic2.LevelSeven.PolynomialRingsNs1248
  split_ifs
  · exact combinatorics_graph_le_lem_2642 hD hδ hw (combinatorics_graph_eq_lem_5374 core_arithmetic_eq_lem_15176 _)
  · exact abs_le_lem_1528 (abs_le_lem_806 (combinatorics_graph_le_lem_572 hD hw core_arithmetic_eq_lem_15176) (combinatorics_graph_le_lem_954 _ _ fun _ => combinatorics_graph_le_lem_1174 hD hδ hw (combinatorics_graph_eq_lem_6008 core_arithmetic_eq_lem_15176 _))) 14

theorem combinatorics_graph_mem_lem_292 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : Arithmetic2.LevelSeven.complexAnalyticDef_2 D δ q v ∈ R := by
  unfold Arithmetic2.LevelSeven.complexAnalyticDef_2
  exact coeff_mem_of_inj_lem hD hδ hq (combinatorics_graph_eq_lem_1552 (combinatorics_graph_eq_lem_4066 (core_arithmetic_eq_lem_15176 1 1).1) (core_arithmetic_eq_lem_15176 3 3).1)
    (combinatorics_graph_eq_lem_1552 (combinatorics_graph_eq_lem_4066 (core_arithmetic_eq_lem_15176 2 2).1) (core_arithmetic_eq_lem_15176 3 3).1)

theorem combinatorics_graph_mem_lem_182 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    Arithmetic2.LevelSeven.combinatoricsGraphDef_90 D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 0 1).2 (core_arithmetic_eq_lem_15176 3 3).1
  have hU : U R (-v 1 / v 3) := combinatorics_graph_eq_lem_1552 (combinatorics_graph_eq_lem_4066 (core_arithmetic_eq_lem_15176 1 1).1) (core_arithmetic_eq_lem_15176 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact combinatorics_graph_eq_lem_2362 (combinatorics_graph_eq_lem_4066 (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 2 2).1 (core_arithmetic_eq_lem_15176 3 3).1)) 2
  dsimp only [Arithmetic2.LevelSeven.combinatoricsGraphDef_90]
  exact combinatorics_graph_eq_zero_lem_578 (add_mem (mul_mem (pow_mem hb.1 2) (coeff_mem_of_inj_lem hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (combinatorics_graph_mem_lem_328 hD hU)) (sub_mem (combinatorics_graph_mem_lem_328 hD hb) (combinatorics_graph_mem_lem_328 hD hU)))) h1

theorem combinatorics_graph_ne_zero_lem_52 (hD : ∀ g ∈ R, D g ∈ R) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) : Arithmetic2.LevelSeven.artinGaloisDef_1432 D v ∈ R := by
  unfold Arithmetic2.LevelSeven.artinGaloisDef_1432
  exact add_mem (combinatorics_graph_mem_lem_328 hD (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 0 0).1 (core_arithmetic_eq_lem_15176 1 1).1)) (combinatorics_graph_mem_lem_328 hD (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 2 2).1 (core_arithmetic_eq_lem_15176 3 3).1))

theorem combinatorics_graph_mem_lem_170 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs4006 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : Arithmetic2.LevelSeven.IsCombinatoricsGraphLtPred2 D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact combinatorics_graph_eq_zero_lem_578 (combinatorics_graph_mem_lem_182 hD hδ hq core_arithmetic_eq_lem_15176 hs h3) (core_arithmetic_eq_lem_15176 0 0).1
  · exact combinatorics_graph_eq_zero_lem_578 (combinatorics_graph_mem_lem_292 hD hδ hq core_arithmetic_eq_lem_15176) (core_arithmetic_eq_lem_15176 0 0).1
  · exact add_mem (combinatorics_graph_eq_zero_lem_578 (mul_mem (core_arithmetic_eq_lem_15176 0 0).1.1 (combinatorics_graph_mem_lem_292 hD hδ hq (combinatorics_graph_eq_lem_6008 core_arithmetic_eq_lem_15176 _)))
      (combinatorics_graph_eq_lem_2362 (core_arithmetic_eq_lem_15176 2 2).1 2))
      (combinatorics_graph_eq_zero_lem_578 (mul_mem (combinatorics_graph_mem_lem_328 hD (combinatorics_graph_eq_lem_1552 (core_arithmetic_eq_lem_15176 1 1).1 (core_arithmetic_eq_lem_15176 3 3).1)) (combinatorics_graph_ne_zero_lem_52 hD core_arithmetic_eq_lem_15176)) (core_arithmetic_eq_lem_15176 2 2).1)

theorem combinatorics_graph_le_of_sum_lem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ IsPolynomialRingsIffPred48 (w g)) {u : Fin 4 → F} (hu : CoreArithmeticNs4006 R u) (hs : ∑ i, u i = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.matrixDef_726 D w δ q u k) := by
  unfold Arithmetic2.LevelSeven.matrixDef_726
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have core_arithmetic_eq_lem_15176 := combinatorics_graph_eq_lem_6008 hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := combinatorics_graph_mem_lem_170 hD hδ hq core_arithmetic_eq_lem_15176 hs' (coeff_ne_zero_of_val_lem _) hc
    unfold Arithmetic2.LevelSeven.nu_2
    exact abs_le_lem_1528 (hw _ (combinatorics_graph_eq_zero_lem_578 (mul_mem (pow_mem (prod_mem fun i _ => (core_arithmetic_eq_lem_15176 i i).1.1) 2)
      (pow_mem hE 7)) (core_arithmetic_eq_lem_15176 0 0).1)) 7
  · simp [combinatorics_graph_eq_zero_lem_506]

end

end CombinatoricsGraphNs136

theorem CombinatoricsGraphNs136 : IsWittSubspaceLePred176 := by
  intro K F _ _ _ _ _ D u h_exists_hyp_20 S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → CombinatoricsGraphNs136.CoreArithmeticNs4006 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, h_le_hyp_8554, hR⟩ := hF
    exact CombinatoricsGraphNs136.combinatorics_graph_le_lem_2082 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R h_le_hyp_8554)
  · obtain ⟨R, h_le_hyp_8554, hR⟩ := hF
    exact CombinatoricsGraphNs136.combinatorics_graph_le_of_sum_lem (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R h_le_hyp_8554) h_exists_hyp_20.eq h_exists_hyp_20.ne k

end Arithmetic2.LevelSeven
