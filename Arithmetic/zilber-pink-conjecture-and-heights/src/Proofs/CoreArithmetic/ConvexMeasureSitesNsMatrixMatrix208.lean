import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {n M q : ℕ} {D : PolynomialRingsNs280} {α β δ S : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

abbrev matrixMatrixDef_208 (n : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev MatrixLinearNs2774 (n : ℕ) : Subring (CoreArithmeticNs1920 n ℚ) := (matrixMatrixDef_208 n).range
theorem matrix_linear_eq_of_matrix_lem_514 : Function.Injective (matrixMatrixDef_208 n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem core_arithmetic_iff_lem_728 {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 M A B ↔ ∃ S ∈ MatrixLinearNs2774 n, matrixMatrixDef_208 n A = matrixMatrixDef_208 n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := matrix_linear_eq_of_matrix_lem_514 (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem matrix_lt_lem_142 {A : CoreArithmeticNs1920 n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ MatrixLinearNs2774 n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem core_arithmetic_dvd_lem_56 {A : CoreArithmeticNs1920 n ℚ} (p : 0 < q) (h : q • A ∈ MatrixLinearNs2774 n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem matrix_linear_eq_lem_11028 {A B : CoreArithmeticNs1920 n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (matrix_linear_eq_of_ideal_lem p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem det_mem_lem_28 (h : D.MatrixLinearNs62 D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bij_subset_lem h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem det_card_eq_lem_12 (u : IsUnit α.det) (h : MatrixLinearNs2814 D.L α) (m : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y ∈ D.X) : D.MatrixLinearNs62 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem submodule_eq_lem_418 (α β : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D (α * β) y = matrix_linear_eq_lem_120 D α (matrix_linear_eq_lem_120 D β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec _ _ _).symm
theorem submodule_eq_lem_66 (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D 1 y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem matrix_linear_eq_lem_8040 (γ : matrixLinearDef_768 D.n) : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem core_arithmetic_mem_lem_614 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D (submoduleDef_162 γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (matrix_linear_eq_lem_8040 γ)
theorem core_arithmetic_mem_lem_602 (h : D.MatrixLinearNs62 D α) (m : y ∈ D.X) : matrix_linear_eq_lem_120 D α y ∈ D.X := h.2.2.2 y m
theorem core_arithmetic_eq_lem_15778 : D.MatrixLinearNs62 D 1 := det_card_eq_lem_12 (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (submodule_eq_lem_66 y) m
theorem det_eq_lem_328 (h : D.MatrixLinearNs62 D α) (h' : D.MatrixLinearNs62 D β) : D.MatrixLinearNs62 D (α * β) :=
  det_card_eq_lem_12 (by rw [det_mul]; exact (det_mem_lem_28 h).mul (det_mem_lem_28 h')) (MatrixLinearNs2814.mul h.2.2.1 h'.2.2.1) fun y m => by
    change matrix_linear_eq_lem_120 D _ y ∈ _
    rw [submodule_eq_lem_418]; exact core_arithmetic_mem_lem_602 h (core_arithmetic_mem_lem_602 h' m)
theorem det_eq_lem_346 (h : D.MatrixLinearNs62 D α) : D.MatrixLinearNs62 D α⁻¹ :=
  det_card_eq_lem_12 (isUnit_nonsing_inv_det _ (det_mem_lem_28 h)) (MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.2.2.1 (mul_nonsing_inv _ (det_mem_lem_28 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (bij_subset_lem h).2 m
    change matrix_linear_eq_lem_120 D _ (matrix_linear_eq_lem_120 D α z) ∈ _
    rwa [← submodule_eq_lem_418, nonsing_inv_mul _ (det_mem_lem_28 h), submodule_eq_lem_66]
theorem core_arithmetic_exists_lem_1358 (h : D.MatrixLinearNs62 D α) : αᵀ * matrix_linear_mem_lem_2370 D.L ℚ * α = matrix_linear_mem_lem_2370 D.L ℚ := MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.2.2.1 (mul_nonsing_inv _ (det_mem_lem_28 h))
theorem artin_galois_le_lem_2804 (h : D.MatrixLinearNs62 D δ) (s : S ∈ MatrixLinearNs2774 D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ MatrixLinearNs2774 D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (core_arithmetic_exists_lem_1358 h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : IsPolynomialRingsEqPred490 D.n ℤ, matrixMatrixDef_208 _ (ad D.L ℤ y) = ad D.L ℚ (submoduleDef_248 y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => matrix_linear_eq_of_matrix_lem_514 ?_, ?_⟩, core_arithmetic_iff_lem_728.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, matrix_linear_eq_of_matrix_lem_974]
    exact h.2.2.1 _
  · rw [← funext (core_arithmetic_mem_lem_614 γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (bij_subset_lem h).2
theorem core_arithmetic_mem_lem_410 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : D.MatrixLinearNs62 D (submoduleDef_162 γ) := (card_abs_eq_lem_4 D M).2 γ (((card_abs_eq_lem_4 D M).1 γ).1 h).1
theorem core_arithmetic_mem_lem_1012 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : MatrixLinearNs774 M γ.1 1 := (((card_abs_eq_lem_4 D M).1 γ).1 h).2
theorem core_arithmetic_exists_lem_1084 {N : ℕ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (c : MatrixLinearNs774 M γ.1 1) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.subset_closure ⟨(((card_abs_eq_lem_4 D N).1 γ).1 h).1, c⟩
theorem polynomial_rings_mem_lem_224 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := core_arithmetic_mem_lem_614 γ y ▸ core_arithmetic_mem_lem_602 (core_arithmetic_mem_lem_410 h) m
theorem core_arithmetic_exists_lem_1254 {A : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M A 1) : ∃ S ∈ MatrixLinearNs2774 n, matrixMatrixDef_208 n A = 1 + M • S := by simpa only [map_one] using core_arithmetic_iff_lem_728.1 h
theorem val_exists_lem_92 (h : D.MatrixLinearNs62 D α) (a : q • α ∈ MatrixLinearNs2774 D.n) (a' : q • α⁻¹ ∈ MatrixLinearNs2774 D.n) (d : 3 * q ^ 2 ∣ M) {A : CoreArithmeticNs1920 D.n ℤ} (c : MatrixLinearNs774 M A 1) :
    ∃ S ∈ MatrixLinearNs2774 D.n, α * matrixMatrixDef_208 _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := core_arithmetic_exists_lem_1254 c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (det_mem_lem_28 h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem core_arithmetic_eq_lem_18454 : PolySeparableInjStruct := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := core_arithmetic_exists_lem_184 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹
  have CoreArithmeticNs3418 := Nat.mul_pos d0 q0
  have linear_recurrence_eq_lem_486 : ∀ α, MatrixLinearNs2350 D q α → (d * q) • α ∈ MatrixLinearNs2774 D.n ∧ (d * q) • α⁻¹ ∈ MatrixLinearNs2774 D.n := fun α h => by
    obtain ⟨B, e⟩ := matrix_lt_lem_142 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (matrix_lt_lem_142 h.2) d, A * Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show matrixMatrixDef_208 _ A = d • (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show matrixMatrixDef_208 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show matrixMatrixDef_208 _ (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * αᵀ * matrix_linear_mem_lem_2370 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, core_arithmetic_exists_lem_1358 h.1, nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : MatrixLinearNs2350 D q 1 := ⟨core_arithmetic_eq_lem_15778, core_arithmetic_dvd_lem_56 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at CoreArithmeticNs3418 linear_recurrence_eq_lem_486
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (linear_recurrence_eq_lem_486 α h).1
  choose r r1 r2 using fun t : CoreArithmeticNs1920 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, MatrixLinearNs2350 D q β ∧ ∀ α, MatrixLinearNs2350 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, MatrixLinearNs2350 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (CoreArithmeticNs1920 D.n (ZMod (3 * Q ^ 2)))
  have linear_recurrence_eq_lem_500 : ∀ i, MatrixLinearNs2350 D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(linear_recurrence_eq_lem_500 i).1, core_arithmetic_dvd_lem_56 CoreArithmeticNs3418 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).1⟩, det_eq_lem_346 (linear_recurrence_eq_lem_500 i).1, core_arithmetic_dvd_lem_56 CoreArithmeticNs3418 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := val_exists_lem_92 (linear_recurrence_eq_lem_500 i).1 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).1 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).2 m (core_arithmetic_mem_lem_1012 g)
    obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 (linear_recurrence_eq_lem_500 i).1 (core_arithmetic_mem_lem_410 g)) (det_eq_lem_346 (linear_recurrence_eq_lem_500 i).1)) s c
    exact ⟨δ, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (linear_recurrence_eq_lem_500 i).1)]⟩
  · obtain ⟨S, s, c⟩ := core_arithmetic_iff_lem_728.1 (matrix_norm_iff_of_prime_lem.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := matrix_linear_eq_lem_11028 CoreArithmeticNs3418 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (M := 3) (det_eq_lem_328 h.1 (det_eq_lem_346 b.1)) (mul_mem s (linear_recurrence_eq_lem_486 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_mem_lem_28 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 b.1)]⟩

theorem core_arithmetic_eq_lem_20128 {κ : Type} {u v : κ → ℂ} (h : ConvexMeasureNs1122 u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem core_arithmetic_ne_zero_lem_678 {κ : Type} {u v : κ → ℂ} (h : ConvexMeasureNs1122 u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem matrix_linear_prop_lem_1048 {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : ConvexMeasureNs1122 u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem core_arithmetic_prop_lem_226 {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : y ∈ D.X) :
    ConvexMeasureNs1122 (θ y) (θ (arithmeticAction γ y)) := (h.sep _ m _ (polynomial_rings_mem_lem_224 g m)).2 ⟨γ, g, rfl⟩
theorem primeCardDef {a : ℕ} {𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ} (h : ConvexMeasureCellNs8 M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem polynomial_rings_eq_lem_3516 (C : D.LinearRecurrenceNs6) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem galois_mem_lem_4 (hk : IsMatrixLinearExistsPred430) (pc : TensorLiouvilleNs122) : CoreArithmeticNs4000 := by
  rintro D C M a 𝒜 σ x x' u L matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (core_arithmetic_eq_lem_20128 ((C.ex M σ L.1 (primeCardDef L) IsMatrixLinearExistsPred624).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (matrix_linear_eq_lem_120 D (𝒜 i) x) t / C.θ 3 (matrix_linear_eq_lem_120 D (𝒜 i) x) s) = C.θ 3 (matrix_linear_eq_lem_120 D (𝒜 i) x') t / C.θ 3 (matrix_linear_eq_lem_120 D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).1 _ (core_arithmetic_mem_lem_602 I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (matrixLinearDef_1564 C) (matrixLinearDef_1564 C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have MatrixLinearNs996 := Nat.mul_pos d0 M0
  have c1 : MatrixLinearNs774 M (u' (d * M)) 1 := by
    have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u' (d * M))) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (w.2.2.2.1 _ _ MatrixLinearNs996 (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 this) (core_arithmetic_eq_lem_21510 (dvd_mul_left _ _) (e _ MatrixLinearNs996))
  obtain ⟨S, s1, e1⟩ := val_exists_lem_92 I (matrix_lt_lem_142 a1) (matrix_lt_lem_142 a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := core_arithmetic_exists_lem_1254 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((C.wf _ _ _ _ m').2.2.2.1 3 _ MatrixLinearNs996
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', witt_subspace_eq_lem_2272, matrix_linear_eq_lem_9940⟩ := core_arithmetic_exists_lem_1254 (matrix_eq_lem_2002 (e _ MatrixLinearNs996))
  obtain ⟨R, witt_subspace_eq_lem_3180, matrix_linear_eq_lem_662⟩ := core_arithmetic_iff_lem_728.1 (l _ MatrixLinearNs996)
  have hB' : matrixMatrixDef_208 _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at matrix_linear_eq_lem_9940
  rw [map_mul, map_mul, show matrixMatrixDef_208 _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at matrix_linear_eq_lem_662
  have matrix_linear_eq_lem_8308 : β = matrixMatrixDef_208 _ (v (d * M)) * α * matrixMatrixDef_208 _ (u' (d * M)) - M • (R * matrixMatrixDef_208 _ (u' (d * M)) + matrixMatrixDef_208 _ B * R') := by
    rw [matrix_linear_eq_lem_11028 d0 matrix_linear_eq_lem_662, add_mul, mul_assoc β, matrix_linear_eq_lem_9940, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (M := 3) (det_eq_lem_328 J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem witt_subspace_eq_lem_3180 ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ witt_subspace_eq_lem_2272)) (matrix_lt_lem_142 a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) matrix_linear_eq_lem_8308).trans ?_
    generalize R * matrixMatrixDef_208 _ (u' (d * M)) + matrixMatrixDef_208 _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize matrixMatrixDef_208 _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) mvpoly_poly_eq_lem_1986 (core_arithmetic_mem_lem_602 I w.2.1)
  rw [← core_arithmetic_mem_lem_614, polynomial_rings_eq_lem_4406, ← submodule_eq_lem_418, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 I)] at p
  exact (map_div₀ σ _ _).trans ((core_arithmetic_eq_lem_20128 ((C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 _ _ _ m' c').2.2 s t).symm.trans (core_arithmetic_eq_lem_20128 p s t))

end PureShimura.Z.ConvexMeasureSitesNs
