import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs466

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem polynomial_rings_eq_lem_1168 {u : Valuation F Γ} (hu : Place K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem witt_subspace_le_of_prime_lem_50 [CharZero K] {u : Valuation F Γ} (hu : Place K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact polynomial_rings_eq_lem_1168 hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem artin_galois_eq_lem_10442 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem artin_galois_eq_lem_10548 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem artin_galois_eq_lem_1658 (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem sum_mem_lem_210 (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem complex_analytic_mem_of_analytic_deriv_lem (hF : IsDerivNormExistsPred D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [sum_mem_lem_210] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have matrix_linear_eq_lem_9940 : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * matrix_linear_eq_lem_9940
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem artin_galois_ne_zero_lem_254 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem artin_galois_le_lem_1122 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def val_exists_lem (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem artin_galois_eq_zero_lem_646 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := artin_galois_ne_zero_lem_254 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, artin_galois_eq_lem_10442, artin_galois_eq_lem_10442, artin_galois_eq_lem_10442, artin_galois_eq_lem_10548, artin_galois_eq_lem_10548, artin_galois_eq_lem_10548] at h1
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_dvd_hyp_98
  linear_combination h1

theorem artin_galois_eq_lem_3516 [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    val_exists_lem D γ x y z = val_exists_lem D α y z x := by
  have e1 := artin_galois_eq_zero_lem_646 D h
  unfold val_exists_lem
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem artin_galois_eq_zero_lem_656 {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem artin_galois_eq_lem_8922 (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    val_exists_lem D g (h * x) (h * y) (h * z) = val_exists_lem D g x y z / h ^ 5 := by
  unfold val_exists_lem
  rw [sum_mem_lem_210, sum_mem_lem_210]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem combinatorics_graph_le_lem_3150 {u : Valuation F Γ} (hu : Place K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (val_exists_lem D g x y 1) ≤ 1 := by
  unfold val_exists_lem
  rw [one_pow, mul_one, map_div₀, polynomial_rings_eq_lem_1168 hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem artin_galois_le_lem_884 {u : Valuation F Γ} (hu : Place K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (val_exists_lem D γ x y z * x ^ 5) ≤ 1 ∧ u (val_exists_lem D γ x y z * y ^ 5) ≤ 1 ∧
      u (val_exists_lem D γ x y z * z ^ 5) ≤ 1 := by
  have h_eq_hyp_7570 : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := artin_galois_le_lem_1122 h_eq_hyp_7570 (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := artin_galois_le_lem_1122 h_eq_hyp_7570 (by rw [← map_mul]; exact hyz)
  have tensor_liouville_eq_lem : val_exists_lem D γ (z * x') (z * y') z = val_exists_lem D γ x' y' 1 / z ^ 5 := by
    rw [← artin_galois_eq_lem_8922 D γ hz, mul_one]
  have hp := combinatorics_graph_le_lem_3150 D hu hreg hγ hx1 hy1
  have matrix_linear_eq_lem_8308 : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [tensor_liouville_eq_lem, matrix_linear_eq_lem_8308, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [tensor_liouville_eq_lem, matrix_linear_eq_lem_8308, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem artin_galois_le_lem_1186 [CharZero K] {u : Valuation F Γ} (hu : Place K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (val_exists_lem D γ x y z * x ^ 5) ≤ 1 ∧ u (val_exists_lem D γ x y z * y ^ 5) ≤ 1 ∧
      u (val_exists_lem D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := artin_galois_eq_lem_3516 D hα hγ hx hz h
  have c2 := artin_galois_eq_lem_3516 D hβ hα hy hx (artin_galois_eq_zero_lem_656 h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact artin_galois_le_lem_884 D hu hreg hγ hz hxz hyz
    · have := artin_galois_le_lem_884 D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := artin_galois_le_lem_884 D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := artin_galois_le_lem_884 D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem primeCardDef [CharZero K] (hF : IsDerivNormExistsPred D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := artin_galois_ne_zero_lem_254 (K := K) (F := F)
  have key : val_exists_lem D γ x y z = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272⟩ := hF.const (val_exists_lem D γ x y z * x ^ 5)
      (fun u hu => (artin_galois_le_lem_1186 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_1694⟩ := hF.const (val_exists_lem D γ x y z * y ^ 5)
      (fun u hu => (artin_galois_le_lem_1186 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F linear_recurrence_eq_lem_486 * y ^ 5 = algebraMap K F linear_recurrence_eq_lem_500 * x ^ 5 := by
      rw [← schemes_curves_mem_lem_272, ← core_arithmetic_eq_lem_1694]; ring
    have e' := congrArg D e
    rw [artin_galois_eq_lem_10442, artin_galois_eq_lem_10442, artin_galois_eq_lem_1658, artin_galois_eq_lem_1658] at e'
    have hk : algebraMap K F linear_recurrence_eq_lem_486 ≠ 0 := by
      rw [← schemes_curves_mem_lem_272]; exact mul_ne_zero coeff_ne_zero_of_val_lem (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F linear_recurrence_eq_lem_486 * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact coeff_ne_zero_of_val_lem (by unfold val_exists_lem; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → val_exists_lem D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold val_exists_lem at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← artin_galois_eq_lem_3516 D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem matrix_linear_prop_of_matrix_lem [CharZero K] (hF : IsDerivNormExistsPred D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D a i j = 0) :
    ∀ p q, mvpoly_poly_coeff_ne_zero_lem D a p q = 0 := by
  unfold mvpoly_poly_coeff_ne_zero_lem at matrix_linear_eq_lem_8968
  obtain ⟨r, hr⟩ := complex_analytic_mem_of_analytic_deriv_lem D hF (hc i).2 (sub_eq_zero.1 matrix_linear_eq_lem_8968)
  have coeff_ne_zero_of_val_lem : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := primeCardDef D hF coeff_ne_zero_of_val_lem (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := primeCardDef D hF (hc l).1 coeff_ne_zero_of_val_lem (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have core_arithmetic_eq_lem_7230 : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, artin_galois_eq_lem_10442]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold mvpoly_poly_coeff_ne_zero_lem
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * core_arithmetic_eq_lem_7230 q - a q * core_arithmetic_eq_lem_7230 p
  simpa [(hc i).2] using h5

theorem artin_galois_eq_zero_of_sum_lem_12 [CharZero K] (hF : IsDerivNormExistsPred D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D a i j = 0) :
    ∀ p q, mvpoly_poly_coeff_ne_zero_lem D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at matrix_linear_eq_lem_8968 hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968
    | exact matrix_linear_prop_of_matrix_lem D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) matrix_linear_eq_lem_8968

def deriv_dvd_lem (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def linear_recurrence_eq_lem_6 (t : F) : F := t * D t

def linear_recurrence_eq_lem_10 (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def euclid_norm_eq_lem_8 (x y z : F) : F :=
  x ^ 2 * (linear_recurrence_eq_lem_6 D y * linear_recurrence_eq_lem_10 D z - linear_recurrence_eq_lem_6 D z * linear_recurrence_eq_lem_10 D y) - y ^ 2 * (linear_recurrence_eq_lem_6 D x * linear_recurrence_eq_lem_10 D z - linear_recurrence_eq_lem_6 D z * linear_recurrence_eq_lem_10 D x) +
    z ^ 2 * (linear_recurrence_eq_lem_6 D x * linear_recurrence_eq_lem_10 D y - linear_recurrence_eq_lem_6 D y * linear_recurrence_eq_lem_10 D x)

theorem artin_galois_eq_lem_7518 (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem artin_galois_eq_lem_1758 (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [artin_galois_eq_lem_10442, artin_galois_eq_lem_10548, map_mul, map_ofNat]; ring

theorem artin_galois_eq_lem_2792 (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [artin_galois_eq_lem_10442, sum_mem_lem_210, artin_galois_eq_lem_7518]

theorem artin_galois_eq_lem_8604 (artinGaloisDef_132 ideal_norm_ideal_iff_lem submoduleDef_248 : K) (x y z : F) :
    deriv_dvd_lem D (algebraMap K F artinGaloisDef_132 * x ^ 8) (algebraMap K F ideal_norm_ideal_iff_lem * y ^ 8) (algebraMap K F submoduleDef_248 * z ^ 8) =
      64 * algebraMap K F (artinGaloisDef_132 * ideal_norm_ideal_iff_lem * submoduleDef_248) * (x * y * z) ^ 6 * euclid_norm_eq_lem_8 D x y z := by
  unfold deriv_dvd_lem euclid_norm_eq_lem_8 linear_recurrence_eq_lem_6 linear_recurrence_eq_lem_10
  rw [artin_galois_eq_lem_1758, artin_galois_eq_lem_1758, artin_galois_eq_lem_1758, artin_galois_eq_lem_2792, artin_galois_eq_lem_2792, artin_galois_eq_lem_2792]
  simp only [map_mul, map_ofNat]
  ring

theorem artin_galois_eq_lem_8606 (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 : F) (h : x0 + x1 + core_arithmetic_le_lem_5742 + core_arithmetic_le_lem_5916 = 0) :
    deriv_dvd_lem D x0 x1 core_arithmetic_le_lem_5916 = -deriv_dvd_lem D x0 x1 core_arithmetic_le_lem_5742 ∧ deriv_dvd_lem D x0 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 = deriv_dvd_lem D x0 x1 core_arithmetic_le_lem_5742 ∧
      deriv_dvd_lem D x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 = -deriv_dvd_lem D x0 x1 core_arithmetic_le_lem_5742 := by
  rw [show core_arithmetic_le_lem_5916 = -(x0 + x1 + core_arithmetic_le_lem_5742) by linear_combination h]
  unfold deriv_dvd_lem
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem artin_galois_eq_lem_2894 (h x y z : F) : euclid_norm_eq_lem_8 D (h * x) (h * y) (h * z) = h ^ 6 * euclid_norm_eq_lem_8 D x y z := by
  unfold euclid_norm_eq_lem_8 linear_recurrence_eq_lem_6 linear_recurrence_eq_lem_10
  simp only [sum_mem_lem_210, map_add]
  ring

theorem artin_galois_eq_lem_2784 (x y z : F) : euclid_norm_eq_lem_8 D x y z =
    x ^ 2 * (linear_recurrence_eq_lem_6 D y * linear_recurrence_eq_lem_10 D z) + -(x ^ 2 * (linear_recurrence_eq_lem_6 D z * linear_recurrence_eq_lem_10 D y)) + -(y ^ 2 * (linear_recurrence_eq_lem_6 D x * linear_recurrence_eq_lem_10 D z)) +
      y ^ 2 * (linear_recurrence_eq_lem_6 D z * linear_recurrence_eq_lem_10 D x) + z ^ 2 * (linear_recurrence_eq_lem_6 D x * linear_recurrence_eq_lem_10 D y) + -(z ^ 2 * (linear_recurrence_eq_lem_6 D y * linear_recurrence_eq_lem_10 D x)) := by
  unfold euclid_norm_eq_lem_8; ring

theorem artin_galois_le_lem_1904 (u : Valuation F Γ) {M : Γ} (t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u matrix_linear_le_lem_2088 ≤ M) (h4 : u matrix_linear_lt_lem_352 ≤ M) (h5 : u matrix_linear_eq_lem_12402 ≤ M) (core_arithmetic_eq_lem_23628 : u matrix_linear_prop_lem_1706 ≤ M) :
    u (t1 + -t2 + -matrix_linear_le_lem_2088 + matrix_linear_lt_lem_352 + matrix_linear_eq_lem_12402 + -matrix_linear_prop_lem_1706) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u matrix_linear_le_lem_2088, ← Valuation.map_neg u matrix_linear_prop_lem_1706] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) core_arithmetic_eq_lem_23628

theorem artin_galois_lt_lem_678 (u : Valuation F Γ) {M : Γ} (t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u matrix_linear_le_lem_2088 < M) (h4 : u matrix_linear_lt_lem_352 < M) (h5 : u matrix_linear_eq_lem_12402 < M) (core_arithmetic_eq_lem_23628 : u matrix_linear_prop_lem_1706 < M) :
    u (t1 + -t2 + -matrix_linear_le_lem_2088 + matrix_linear_lt_lem_352 + matrix_linear_eq_lem_12402 + -matrix_linear_prop_lem_1706) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u matrix_linear_le_lem_2088, ← Valuation.map_neg u matrix_linear_prop_lem_1706] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) core_arithmetic_eq_lem_23628

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 [CharZero K] {u : Valuation F Γ} (hu : Place K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (linear_recurrence_eq_lem_6 D q * linear_recurrence_eq_lem_10 D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (linear_recurrence_eq_lem_10 D r) ≤ 1 := by
    unfold linear_recurrence_eq_lem_10
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := witt_subspace_le_of_prime_lem_50 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold linear_recurrence_eq_lem_6
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (linear_recurrence_eq_lem_10 D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem artin_galois_le_lem_3598 [CharZero K] {u : Valuation F Γ} (hu : Place K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (core_arithmetic_eq_lem_23628 : u z * (u y * u (D y)) ≤ M) : u (euclid_norm_eq_lem_8 D x y z) ≤ M := by
  rw [artin_galois_eq_lem_2784]
  exact artin_galois_le_lem_1904 u _ _ _ _ _ _ ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hx hz).trans h1)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hx hy).trans h2) ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hy hz).trans h3)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hy hx).trans h4) ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hz hy).trans h5)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hz hx).trans core_arithmetic_eq_lem_23628)

theorem artin_galois_lt_lem_556 [CharZero K] {u : Valuation F Γ} (hu : Place K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (core_arithmetic_eq_lem_23628 : u z * (u y * u (D y)) < M) : u (euclid_norm_eq_lem_8 D x y z) < M := by
  rw [artin_galois_eq_lem_2784]
  exact artin_galois_lt_lem_678 u _ _ _ _ _ _ ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hx hz).trans_lt h1)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hx hy).trans_lt h2) ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hy hz).trans_lt h3)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hy hx).trans_lt h4) ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hz hy).trans_lt h5)
    ((supp_tot_deg_le_of_mvpoly_poly_lem_4 D hu hreg hz hx).trans_lt core_arithmetic_eq_lem_23628)

theorem artin_galois_lt_lem_894 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem artin_galois_lt_lem_210 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact artin_galois_lt_lem_894 hb ha

theorem combinatorics_graph_eq_lem_3616 (h x y z : F) : deriv_dvd_lem D (h * x) (h * y) (h * z) = h ^ 3 * deriv_dvd_lem D x y z := by
  unfold deriv_dvd_lem
  simp only [sum_mem_lem_210, map_add]
  ring

theorem matrix_linear_eq_of_finrank_lem (hF : IsDerivNormExistsPred D) {x y z : F} (hx : x ≠ 0) (hw : deriv_dvd_lem D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have mvpolyPolyMvpolyDef_202 : y = x * v1 := by simp only [v1]; field_simp
  have complexAnalyticDef_58 : z = x * v2 := by simp only [v2]; field_simp
  have core_arithmetic_exists_lem_718 : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := combinatorics_graph_eq_lem_3616 D x 1 v1 v2
    rw [mul_one, ← mvpolyPolyMvpolyDef_202, ← complexAnalyticDef_58, hw] at this
    unfold deriv_dvd_lem at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [mvpolyPolyMvpolyDef_202, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [sum_mem_lem_210] at e2
      have matrix_linear_eq_lem_9940 : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + core_arithmetic_exists_lem_718 - D (D v1) * matrix_linear_eq_lem_9940
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, artin_galois_eq_lem_10442, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [complexAnalyticDef_58, mvpolyPolyMvpolyDef_202, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  deriv_dvd_lem D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem artin_galois_eq_lem_7578 (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    deriv_dvd_lem D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * euclid_norm_eq_lem_8 D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [artin_galois_eq_lem_8604]
  have := artin_galois_eq_lem_2894 D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem artin_galois_ne_of_sum_lem [CharZero K] {u : Valuation F Γ} (hu : Place K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (euclid_norm_eq_lem_8 D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := artin_galois_eq_lem_8606 D _ _ _ _ hsum
  have zmodDef_48 : ∀ x y z : Fin 4, (deriv_dvd_lem D (U c a x) (U c a y) (U c a z) =
      deriv_dvd_lem D (U c a 0) (U c a 1) (U c a 2) ∨ deriv_dvd_lem D (U c a x) (U c a y) (U c a z) =
      -deriv_dvd_lem D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (euclid_norm_eq_lem_8 D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have h_le_hyp_118 : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := witt_subspace_le_of_prime_lem_50 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact polynomial_rings_eq_lem_1168 hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := artin_galois_eq_lem_7578 D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, h_le_hyp_118, one_mul]
    · rw [show deriv_dvd_lem D (U c a 0) (U c a 1) (U c a 2) = -deriv_dvd_lem D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, h_le_hyp_118, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, zmodDef_48 1 2 3 (Or.inr complexAnalyticDef_128) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, zmodDef_48 0 2 3 (Or.inl complexAnalyticDef_38) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, zmodDef_48 0 1 3 (Or.inr abelianHeightsDef_260) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, zmodDef_48 0 1 2 (Or.inl rfl) (by ring)⟩

theorem polynomial_rings_mem_lem_2 : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem artin_galois_eq_zero_lem_80 [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : mvpoly_poly_coeff_ne_zero_lem D a i j = 0 := by
  have := artin_galois_ne_zero_lem_254 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [artin_galois_eq_lem_1758, artin_galois_eq_lem_10442, artin_galois_eq_lem_1758] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a i j = 0 := by
    unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem artin_galois_ne_zero_lem_840 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  artin_galois_le_lem_1122 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem artin_galois_le_lem_2918 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end ArtinGaloisNs466

theorem ArtinGaloisNs466 : MatrixLinearNs758 := by
  intro K F _ _ _ _ D c a hF hca hsum hoff h_exists_hyp_124
  have h_sum_hyp_20 : ∑ i, ArtinGaloisNs466.U c a i = 0 := hsum
  have h_ne_zero_hyp_1150 : ∀ i j, i ≠ j → ArtinGaloisNs466.U c a i + ArtinGaloisNs466.U c a j ≠ 0 := hoff
  have matrix_linear_eq_lem_8968 : ∀ i j, i ≠ j → mvpoly_poly_coeff_ne_zero_lem D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := h_exists_hyp_124
    exact hpq (ArtinGaloisNs466.artin_galois_eq_zero_of_sum_lem_12 D hF c a hca h_ne_zero_hyp_1150 h_sum_hyp_20 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have h_step_hyp_51496 : ∀ u, Place K u → u (ArtinGaloisNs466.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, core_arithmetic_eq_lem_15176⟩ := ArtinGaloisNs466.artin_galois_ne_of_sum_lem D hu c a hca h_sum_hyp_20 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => ArtinGaloisNs466.artin_galois_ne_zero_lem_840 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [core_arithmetic_eq_lem_15176]
    exact ArtinGaloisNs466.artin_galois_le_lem_3598 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ h_step_hyp_51496
  have h_ne_zero_hyp_1506 : ArtinGaloisNs466.G D c a ≠ 0 := by
    intro h0
    have hw : ArtinGaloisNs466.deriv_dvd_lem D (ArtinGaloisNs466.U c a 0) (ArtinGaloisNs466.U c a 1)
        (ArtinGaloisNs466.U c a 2) = 0 := by
      unfold ArtinGaloisNs466.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have h_le_hyp_6554 : ArtinGaloisNs466.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases ArtinGaloisNs466.matrix_linear_eq_of_finrank_lem D hF h_le_hyp_6554 hw with ⟨l, hl⟩ | ⟨k, m, artin_galois_eq_lem_8704⟩
    · exact matrix_linear_eq_lem_8968 0 1 (by decide) (ArtinGaloisNs466.artin_galois_eq_zero_lem_80 D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at artin_galois_eq_lem_8704
        exact matrix_linear_eq_lem_8968 1 2 (by decide) (ArtinGaloisNs466.artin_galois_eq_zero_lem_80 D c a (hca 2).1 (hca 2).2 artin_galois_eq_lem_8704)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at artin_galois_eq_lem_8704
        exact matrix_linear_eq_lem_8968 0 2 (by decide) (ArtinGaloisNs466.artin_galois_eq_zero_lem_80 D c a (hca 2).1 (hca 2).2 artin_galois_eq_lem_8704)
      obtain ⟨t, -⟩ := ArtinGaloisNs466.primeCardDef D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold ArtinGaloisNs466.U at artin_galois_eq_lem_8704; simp only [map_mul, map_neg]; linear_combination -artin_galois_eq_lem_8704)
      exact matrix_linear_eq_lem_8968 0 1 (by decide) (by unfold mvpoly_poly_coeff_ne_zero_lem; rw [t, sub_self])
  have h_le_hyp_5262 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact h_ne_zero_hyp_1506 hκ
  have hu1 : ∀ u, Place K u → u (ArtinGaloisNs466.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact ArtinGaloisNs466.polynomial_rings_eq_lem_1168 hu h_le_hyp_5262
  refine ⟨matrix_linear_eq_lem_8968, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : norm_le_lem u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have core_arithmetic_eq_of_has_deriv_lem : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩, core_arithmetic_eq_lem_15176⟩ := ArtinGaloisNs466.artin_galois_ne_of_sum_lem D hu c a hca h_sum_hyp_20 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => ArtinGaloisNs466.artin_galois_ne_zero_lem_840 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact ArtinGaloisNs466.artin_galois_le_lem_2918 (hca m).2 hi.1
      · exact ArtinGaloisNs466.artin_galois_le_lem_2918 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact ArtinGaloisNs466.artin_galois_lt_lem_894 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact ArtinGaloisNs466.artin_galois_lt_lem_210 (hb p)
          (ArtinGaloisNs466.artin_galois_lt_lem_894 (hs q hq) (hr _ (hb q)))
    have h_lt_hyp_516 : u (ArtinGaloisNs466.euclid_norm_eq_lem_8 D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases ArtinGaloisNs466.polynomial_rings_mem_lem_2 x y z m i j h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 hij core_arithmetic_eq_of_has_deriv_lem hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact ArtinGaloisNs466.artin_galois_lt_lem_556 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact ArtinGaloisNs466.artin_galois_lt_lem_556 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact ArtinGaloisNs466.artin_galois_lt_lem_556 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← core_arithmetic_eq_lem_15176, hu1 u hu] at h_lt_hyp_516
    exact lt_irrefl _ h_lt_hyp_516
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, core_arithmetic_eq_lem_15176⟩ := ArtinGaloisNs466.artin_galois_ne_of_sum_lem D hu c a hca h_sum_hyp_20 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => ArtinGaloisNs466.artin_galois_ne_zero_lem_840 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      ArtinGaloisNs466.artin_galois_lt_lem_210 (hb p) (ArtinGaloisNs466.artin_galois_lt_lem_210 (hb q) (hD _ (hb q)))
    have h_lt_hyp_516 := ArtinGaloisNs466.artin_galois_lt_lem_556 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← core_arithmetic_eq_lem_15176, hu1 u hu] at h_lt_hyp_516
    exact lt_irrefl _ h_lt_hyp_516

end Arithmetic2.ArtinGaloisNs1284
