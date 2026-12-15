import Proofs.ArtinGalois.PolynomialRingsNsConvexMeasureEq
import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040

namespace PolynomialRingsNs
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def Place.norm (v : Place k Φ) (y : ι → Φ) : ι → Φ := v.deriv_norm_eventually_lem ^ (-v.artinGaloisDef_1198 y) • y
def Place.PolynomialRingsNs2168 (v : Place k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.ArtinGaloisNs3068 (aeval (v.norm y) A) n
def Place.CoreArithmeticNs2600 (v : Place k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.ArtinGaloisNs3068 (c * y i - algebraMap k Φ (x i)) 1

variable {v : Place k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem Place.polynomial_rings_iff_lem_130 {c u : Φ} (hc : c ≠ 0) : v.ArtinGaloisNs3068 (c * u) n ↔ v.ArtinGaloisNs3068 u (n - v.nat_deg_exists_lem c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.artin_galois_iff_lem_16 (mul_ne_zero hc hu), v.artin_galois_iff_lem_16 hu, v.artin_galois_ne_zero_lem_4 hc hu]; omega
theorem Place.polynomial_rings_eq_lem_3142 {i : ι} (h : ∀ j, v.ArtinGaloisNs3068 (y j) n) (hi : ¬ v.ArtinGaloisNs3068 (y i) (n + 1)) : v.artinGaloisDef_1198 y = n := by
  obtain ⟨j, h1, h2⟩ := v.artin_galois_exists_lem_832 (y := y) fun e => hi (by simp [e])
  have := (v.artin_galois_iff_lem_16 h1).1 (h j)
  have : ¬ n + 1 ≤ v.artinGaloisDef_1198 y := fun e => hi ((v.artin_galois_eq_lem_4280 y i).mono e)
  omega
theorem Place.mvpoly_poly_eq_lem_530 (v : Place k Φ) (y : ι → Φ) (i : ι) : v.ArtinGaloisNs3068 (v.norm y i) 0 :=
  (Place.polynomial_rings_iff_lem_130 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320)).2 (by simpa using v.artin_galois_eq_lem_4280 y i)
omit [Fintype ι] in
theorem Place.polynomial_rings_prop_of_mvpoly_poly_lem_972 {x : ι → k} (h : ∀ i, v.ArtinGaloisNs3068 (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.ArtinGaloisNs3068 (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.ArtinGaloisNs3068 (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.artin_galois_eq_lem_1500 (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_454 {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_640 {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem mvpoly_poly_eq_lem_2456 (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem prime_exists_of_mvpoly_poly_lem (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem Place.polynomial_rings_le_of_mvpoly_poly_lem_182 (v : Place k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.PolynomialRingsNs2168 y A 0 := Place.ArtinGaloisNs3068.aeval (v.mvpoly_poly_eq_lem_530 y) A
theorem Place.PolynomialRingsNs2168.mono (h : v.PolynomialRingsNs2168 y A n) (hm : m ≤ n) : v.PolynomialRingsNs2168 y A m := Place.ArtinGaloisNs3068.mono h hm
theorem Place.PolynomialRingsNs2168.mul (hA : v.PolynomialRingsNs2168 y A m) (hB : v.PolynomialRingsNs2168 y B n) : v.PolynomialRingsNs2168 y (A * B) (m + n) := by
  simpa only [Place.PolynomialRingsNs2168, map_mul] using Place.ArtinGaloisNs3068.mul hA hB
theorem Place.PolynomialRingsNs2168.polynomial_rings_eq_lem_88 (hA : v.PolynomialRingsNs2168 y A n) (h : A ∣ B) : v.PolynomialRingsNs2168 y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.polynomial_rings_le_of_mvpoly_poly_lem_182 y D)
theorem Place.PolynomialRingsNs2168.polynomial_rings_eq_lem_18 (h : v.PolynomialRingsNs2168 y (A * B) (m + n)) (hA : ¬ v.PolynomialRingsNs2168 y A (m + 1)) : v.PolynomialRingsNs2168 y B n := by
  rw [Place.PolynomialRingsNs2168, map_mul] at h
  exact h.polynomial_rings_eq_lem_18 hA
theorem Place.PolynomialRingsNs2168.abs_eq_lem_22 {r : ℕ} (h : v.PolynomialRingsNs2168 y (A ^ r) 1) : v.PolynomialRingsNs2168 y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [Place.PolynomialRingsNs2168, Place.artin_galois_iff_lem_442] at h
  | succ r ih => exact ih (Place.PolynomialRingsNs2168.polynomial_rings_eq_lem_18 (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem Place.polynomial_rings_iff_lem_258 {r : ℕ} (hA : A.IsHomogeneous r) : v.PolynomialRingsNs2168 y A n ↔ v.ArtinGaloisNs3068 (aeval y A) (r * v.artinGaloisDef_1198 y + n) := by
  rw [Place.PolynomialRingsNs2168, Place.norm, matrix_linear_eq_lem_5798 hA, Place.polynomial_rings_iff_lem_130 (pow_ne_zero _ (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320)),
    show n - _ = r * v.artinGaloisDef_1198 y + n by simp; ring]
theorem Place.CoreArithmeticNs2600.polynomial_rings_iff_lem_258 {x : ι → k} (h : v.CoreArithmeticNs2600 y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.PolynomialRingsNs2168 y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.ArtinGaloisNs3068 ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.artin_galois_eq_lem_1500 (x j))
  have h2 : ¬ v.ArtinGaloisNs3068 ((c • y) i) (0 + 1) := fun h =>
    hi (v.artin_galois_iff_lem_154.1 (by simpa using Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_12 (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.artin_galois_eq_lem_10102 h4 h3).symm.trans (Place.polynomial_rings_eq_lem_3142 h1 h2)
  have core_arithmetic_eq_lem_23628 := Place.polynomial_rings_prop_of_mvpoly_poly_lem_972 (y := c • y) hc A
  rw [Place.polynomial_rings_iff_lem_258 hA, show r * v.artinGaloisDef_1198 y + 1 = 1 - v.nat_deg_exists_lem (c ^ r) by rw [Place.artin_galois_eq_lem_18]; linear_combination r * h5,
    ← Place.polynomial_rings_iff_lem_130 (pow_ne_zero _ h3), ← matrix_linear_eq_lem_5798 hA, ← v.artin_galois_iff_lem_154]
  exact ⟨fun h => by simpa using h.core_arithmetic_prop_lem_12 core_arithmetic_eq_lem_23628, fun h => by simpa using core_arithmetic_eq_lem_23628.add h⟩
theorem Place.CoreArithmeticNs2600.convex_measure_mem_lem_14 {x x' : ι → k} (h : v.CoreArithmeticNs2600 y x) (h' : v.CoreArithmeticNs2600 y x') : ∃ c : k, x' = c • x := polynomial_rings_eq_of_mvpoly_poly_lem_454 h.1 fun _ hA h0 => (h'.polynomial_rings_iff_lem_258 hA).1 ((h.polynomial_rings_iff_lem_258 hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ]
theorem Place.polynomial_rings_exists_lem_780 (v : Place k Φ) (hy : y ≠ 0) : ∃ x, v.CoreArithmeticNs2600 y x := by
  choose x hx using fun i => v.abelian_heights_prop_of_mvpoly_poly_lem_34 (v.mvpoly_poly_eq_lem_530 y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.artin_galois_exists_lem_832 hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, Place.norm, Pi.smul_apply, smul_eq_mul,
    Place.polynomial_rings_iff_lem_130 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320), v.artin_galois_iff_lem_16 h1, h2] at h3
  simp at h3
theorem supp_sum_ne_zero_lem (y : ι → Φ) : (Function.support fun v : Place k Φ => -v.artinGaloisDef_1198 y).Finite :=
  (abs_ne_zero_lem_24 y).subset fun _ core_arithmetic_eq_lem_15176 => neg_ne_zero.1 core_arithmetic_eq_lem_15176
theorem sum_le_lem_1552 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (Place k Φ)) (n : Place k Φ → ℤ)
    (hS : ∀ v ∈ S, v.PolynomialRingsNs2168 y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : Place k Φ) (m : ℤ), v.PolynomialRingsNs2168 y A m → m ≤ v.nat_deg_exists_lem (aeval y A) + r * -v.artinGaloisDef_1198 y := fun v m h => by
    linarith [(v.artin_galois_iff_lem_16 h0).1 ((Place.polynomial_rings_iff_lem_258 hA).1 h)]
  have e1 := artin_galois_eq_zero_of_sum_lem_28 (k := k) (aeval y A)
  set T := S ∪ ((abs_ne_zero_lem_46 (k := k) (aeval y A)).toFinset ∪ (supp_sum_ne_zero_lem (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v core_arithmetic_eq_lem_15176 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 core_arithmetic_eq_lem_15176)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v core_arithmetic_eq_lem_15176 => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 core_arithmetic_eq_lem_15176))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => h1 v _ (hS v core_arithmetic_eq_lem_15176)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem polynomial_rings_eq_lem_3150 {N : ℕ} (f : ArtinGaloisNs82 k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : Place k Φ) :
    v.artinGaloisDef_1198 (f.matrix_linear_exists_lem_20 y) = f.d * v.artinGaloisDef_1198 y := by
  obtain ⟨x, hx⟩ := v.polynomial_rings_exists_lem_780 hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.prop_fld_1726 x h)
  exact Place.polynomial_rings_eq_lem_3142 (i := i) (fun j => ((Place.polynomial_rings_iff_lem_258 (f.hom j)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 y _)).mono (add_zero _).ge)
    fun h => hi ((hx.polynomial_rings_iff_lem_258 (f.hom i)).1 ((Place.polynomial_rings_iff_lem_258 (f.hom i)).2 h))
theorem polynomial_rings_eq_lem_2078 {L : Type} [Field L] [Algebra k L] [MatrixLinearNs232 k L] (φ : Φ →ₐ[k] L) (w : Place k L) (hy : y ≠ 0) :
    w.artinGaloisDef_1198 (fun i => φ (y i)) = IsArtinGaloisLtPred2 φ w * (tensor_liouville_le_lem_2 φ w).artinGaloisDef_1198 y := by
  obtain ⟨i, h1, h2⟩ := (tensor_liouville_le_lem_2 φ w).artin_galois_exists_lem_832 hy
  refine Place.polynomial_rings_eq_lem_3142 (i := i) (fun j => (artin_galois_iff_lem_328 φ w _ _).2 (Place.artin_galois_eq_lem_4280 _ y j)) fun h => ?_
  rw [w.artin_galois_iff_lem_16 ((map_ne_zero φ).2 h1), artin_galois_iff_lem_626, h2] at h
  omega
theorem card_le_lem_814 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (Place k Φ))
    (hS : ∀ v ∈ S, v.PolynomialRingsNs2168 y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using sum_le_lem_1552 hA h0 S (fun _ => 1) hS
theorem abs_eq_lem_1278 {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : Place k Φ | v.PolynomialRingsNs2168 y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := card_le_lem_814 hA h0 S fun v core_arithmetic_eq_lem_15176 => h1 core_arithmetic_eq_lem_15176
  omega
end

structure ArtinGaloisNs1088 (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] ArtinGaloisNs1088.field ArtinGaloisNs1088.algebra ArtinGaloisNs1088.polynomial_rings_mem_of_has_deriv_deriv_lem

theorem ArtinGaloisNs1088.polynomial_rings_ne_zero_lem_176 {N : ℕ} (P : ArtinGaloisNs1088 k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : ArtinGaloisNs82 k N) (P' P : ArtinGaloisNs1088 k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.matrix_linear_exists_lem_20 P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : ArtinGaloisNs82 k N} {P'' P' P : ArtinGaloisNs1088 k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.matrixLinearDef_6 g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.matrix_linear_exists_lem_20 P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, ArtinGaloisNs82.matrix_linear_exists_lem_20, polynomial_rings_eq_of_mvpoly_poly_lem_640, h, matrix_linear_eq_lem_5798 (g.hom i), ArtinGaloisNs82.matrix_linear_eq_lem_10810, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_ne_zero_lem_474 : (fun i => o.φ (P.y i)) = o.c • f.matrix_linear_exists_lem_20 P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_rings_iff_lem : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem polynomial_rings_iff_lem_24 {A : MatrixLinearNs2040 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place k P'.Φ) (n : ℤ) :
    w.PolynomialRingsNs2168 P'.y (f.pull A) n ↔ w.ArtinGaloisNs3068 (o.φ (aeval ((tensor_liouville_le_lem_2 o.φ w).norm P.y) A)) n := by
  have h1 := polynomial_rings_eq_lem_2078 o.φ w P.polynomial_rings_ne_zero_lem_176
  rw [o.polynomial_rings_ne_zero_lem_474, w.artin_galois_eq_lem_10102 (f.matrix_linear_ne_zero_lem_514 P'.polynomial_rings_ne_zero_lem_176) o.polynomial_rings_iff_lem, polynomial_rings_eq_lem_3150 f P'.polynomial_rings_ne_zero_lem_176] at h1
  rw [Place.polynomial_rings_iff_lem_258 (f.matrix_linear_eq_lem_4342 hA), f.matrix_linear_eq_lem_7390, Place.norm, matrix_linear_eq_lem_5798 hA, map_mul,
    Place.polynomial_rings_iff_lem_130 ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (Place.artin_galois_ne_zero_lem_320 _)))), polynomial_rings_eq_of_mvpoly_poly_lem_640, o.polynomial_rings_ne_zero_lem_474,
    matrix_linear_eq_lem_5798 hA, Place.polynomial_rings_iff_lem_130 (pow_ne_zero _ o.polynomial_rings_iff_lem), artin_galois_iff_lem_626]
  refine iff_of_eq (congrArg _ ?_)
  simp only [Place.artin_galois_eq_lem_18, Place.artin_galois_eq_zero_lem_668, Place.artin_galois_eq_zero_lem_734, Nat.cast_mul]
  linear_combination r * h1
theorem finrank_lt_lem_86 : artinGaloisDef_56 o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← linear_recurrence_eq_lem_410, o.polynomial_rings_ne_zero_lem_474, artin_galois_eq_zero_lem_886 _ o.polynomial_rings_iff_lem, ht, ht]
  simp only [polynomial_rings_eq_lem_3150 f P'.polynomial_rings_ne_zero_lem_176, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (supp_sum_ne_zero_lem P'.y)).symm
include o in
theorem polynomial_rings_iff_lem_186 {A : MatrixLinearNs2040 k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, polynomial_rings_eq_of_mvpoly_poly_lem_640, o.polynomial_rings_ne_zero_lem_474, matrix_linear_eq_lem_5798 hA, f.matrix_linear_eq_lem_7390,
    mul_eq_zero_iff_left (pow_ne_zero _ o.polynomial_rings_iff_lem)]
theorem polynomial_rings_iff_lem_258 {A : MatrixLinearNs2040 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place k P'.Φ) (n : ℤ) :
    w.PolynomialRingsNs2168 P'.y (f.pull A) (IsArtinGaloisLtPred2 o.φ w * n) ↔ (tensor_liouville_le_lem_2 o.φ w).PolynomialRingsNs2168 P.y A n := (o.polynomial_rings_iff_lem_24 hA w _).trans (artin_galois_iff_lem_328 _ _ _ _)
theorem polynomial_rings_iff_lem_550 {A : MatrixLinearNs2040 k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : Place k P'.Φ) :
    w.PolynomialRingsNs2168 P'.y (f.pull A) 1 ↔ (tensor_liouville_le_lem_2 o.φ w).PolynomialRingsNs2168 P.y A 1 := (o.polynomial_rings_iff_lem_24 hA w _).trans (artin_galois_iff_lem_674 _ _ _)
theorem polynomial_rings_prop_lem_22 {w : Place k P'.Φ} {x : Fin (N + 1) → k} (h : w.CoreArithmeticNs2600 P'.y x) :
    (tensor_liouville_le_lem_2 o.φ w).CoreArithmeticNs2600 P.y (f.matrix_linear_exists_lem_20 x) := by
  obtain ⟨z, hz⟩ := (tensor_liouville_le_lem_2 o.φ w).polynomial_rings_exists_lem_780 P.polynomial_rings_ne_zero_lem_176
  obtain ⟨c, hc⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_454 (x' := f.matrix_linear_exists_lem_20 x) hz.1 fun A hA h0 => (f.matrix_linear_eq_lem_7390 x A).symm.trans
    ((h.polynomial_rings_iff_lem_258 (f.matrix_linear_eq_lem_4342 hA)).1 ((o.polynomial_rings_iff_lem_550 hA w).2 ((hz.polynomial_rings_iff_lem_258 hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.matrix_linear_ne_zero_lem_514 h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace ArtinGaloisNs1088
theorem polynomial_rings_exists_lem_450 {N : ℕ} (P : ArtinGaloisNs1088 k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, PolynomialRingsNs.matrix_linear_ne_lem_2.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact PolynomialRingsNs.matrix_linear_ne_lem_2.1 ht c hc.symm
variable (P : ArtinGaloisNs1088 k 2)
theorem polynomial_rings_exists_of_tot_deg_lem {β : MatrixLinearNs2040 k 2} {e : ℕ} (he : ht k P.y = e) (hβ : PolynomialRingsNs232 β) (h : e < β.totalDegree) :
    ∃ (A : MatrixLinearNs2040 k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (Place k P.Φ) := by
    obtain ⟨i, hi⟩ := P.polynomial_rings_exists_lem_450
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := artin_galois_eq_of_sum_lem_4 (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (matrix_linear_lt_lem_2 hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := tot_deg_sum_eq_zero_lem_2 hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := sum_ne_zero_of_card_lem_4 (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.polynomial_rings_le_of_mvpoly_poly_lem_182 _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := sum_le_lem_1552 hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [Place.PolynomialRingsNs2168, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem tot_deg_le_lem_52 {H : MatrixLinearNs2040 k 2} (hH : PolynomialRingsNs232 H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := sum_eq_lem_936 (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : MatrixLinearNs2040 k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : MatrixLinearNs2040 k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : MatrixLinearNs2040 k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := PolynomialRingsNs.matrix_linear_ne_lem_2.2 fun a ha => by
    have h1 := artin_galois_eq_of_sum_lem_4 (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := matrix_linear_eq_of_lin_indep_lem_42 ht
  have h1 : ∀ j, ∃ a b : MatrixLinearNs2040 k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b matrix_linear_eq_lem_4104 hab using h1
  choose A a1 a2 using fun j => mvpoly_poly_eq_lem_2456 (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := sum_ne_zero_of_card_tot_deg_lem_2 hH (n + D)
    (fun p : Fin n × Fin (deg_ne_lem k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ deg_ne_lem k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => matrix_linear_eq_lem_4104 l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem prime_tot_deg_iff_lem : ∃ H : MatrixLinearNs2040 k 2, PolynomialRingsNs232 H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : MatrixLinearNs2040 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (log_height_le_lem_88 (k := k) P.y)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs232.tot_deg_eq_lem_24 (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.polynomial_rings_exists_of_tot_deg_lem he mvpoly_poly_eq_lem_1986 (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := prime_exists_of_mvpoly_poly_lem P.y A a0 a2
  have hH := (PolynomialRingsNs232.tot_deg_eq_lem_24 a1 a0).1.polynomial_rings_eq_lem_88 h2
  have key : ∀ (A : MatrixLinearNs2040 k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.polynomial_rings_exists_lem_450
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (PolynomialRingsNs232.tot_deg_eq_lem_24 hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.tot_deg_le_lem_52 hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.polynomial_rings_exists_of_tot_deg_lem he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : MatrixLinearNs2040 k 2 := P.prime_tot_deg_iff_lem.choose
def e : ℕ := P.H.totalDegree
theorem prime_eq_lem_116 : PolynomialRingsNs232 P.H := P.prime_tot_deg_iff_lem.choose_spec.1
theorem prime_eq_lem_242 : Prime P.H := P.prime_tot_deg_iff_lem.choose_spec.2.1
theorem polynomial_rings_iff_lem_178 : (P.e : ℤ) = ht k P.y := P.prime_tot_deg_iff_lem.choose_spec.2.2.1
theorem polynomial_rings_iff_lem_186 {A : MatrixLinearNs2040 k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.prime_tot_deg_iff_lem.choose_spec.2.2.2 A r hA
theorem polynomial_rings_lt_lem_40 : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.prime_eq_lem_242
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {A : MatrixLinearNs2040 k 2} (hA : PolynomialRingsNs232 A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.polynomial_rings_iff_lem_186 hA.2).1 h0) hA.1)
theorem polynomial_rings_eq_lem_5426 {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : Place k P.Φ, v.CoreArithmeticNs2600 P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : MatrixLinearNs2040 k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.polynomial_rings_iff_lem_186 hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_prop_of_mvpoly_poly_lem_222 ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.polynomial_rings_exists_lem_450
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := mvpoly_poly_eq_lem_2456 G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), matrix_linear_eq_lem_5798 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [matrix_linear_eq_lem_5798 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (core_arithmetic_eq_lem_15176 j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end ArtinGaloisNs1088

namespace Over
variable {f : ArtinGaloisNs82 k 2} {P' P : ArtinGaloisNs1088 k 2} (o : Over f P' P)
include o
theorem polynomial_rings_le_lem_750 : P'.H ∣ f.pull P.H := (P'.polynomial_rings_iff_lem_186 (f.matrix_linear_eq_lem_4342 P.prime_eq_lem_116.2)).1
  ((o.polynomial_rings_iff_lem_186 P.prime_eq_lem_116.2).2 ((P.polynomial_rings_iff_lem_186 P.prime_eq_lem_116.2).2 dvd_rfl))
theorem tot_deg_le_lem_36 : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.polynomial_rings_le_lem_750 (f.tot_deg_ne_zero_lem_4 P.prime_eq_lem_116).1.1).trans_eq (f.tot_deg_ne_zero_lem_4 P.prime_eq_lem_116).2
theorem polynomial_rings_eq_lem_7218 : artinGaloisDef_56 o.φ * P.e = f.d * P'.e := by
  have h := o.finrank_lt_lem_86
  rw [← P.polynomial_rings_iff_lem_178, ← P'.polynomial_rings_iff_lem_178] at h
  exact_mod_cast h
theorem finrank_le_lem_280 : artinGaloisDef_56 o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.polynomial_rings_eq_lem_7218.trans_le ((Nat.mul_le_mul_left _ o.tot_deg_le_lem_36).trans_eq (by ring))) P.polynomial_rings_lt_lem_40
end Over

end
end PolynomialRingsNs
