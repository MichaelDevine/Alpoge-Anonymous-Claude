import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1270CombinatoricsGraphNs
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2598CardExists116
import Proofs.CoreArithmetic.CoreArithmeticNs2082Eq8
set_option autoImplicit false
namespace MatrixLinearNs642.CombinatoricsGraphNs968
open Matrix Complex Set Filter CoreArithmeticNs192 CoreArithmeticNs192.ConvexMeasureNs1588 CoreArithmeticNs192.MatrixLinearNs1270 CoreArithmeticNs192.CoreArithmeticNs2082 CoreArithmeticNs192.MatrixLinearNs2598
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction IsAbsExistsPred6 absDef_314 artinGaloisDef_132 matrixMatrixDef_250 toR combinatoricsGraphDef_32)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {ν : ArtinGaloisNs1088 g → ℝ} {τ : ArtinGaloisNs1088 g}

theorem matrix_linear_le_lem_14 (τ : ArtinGaloisNs1088 g) : 1 ≤ coeff_abs_eq_zero_lem τ := le_add_of_nonneg_right (matrix_linear_exists_lem_196 _)
theorem abs_le_lem_1748 (τ : ArtinGaloisNs1088 g) (p q : artinGaloisDef_1040 g) : |artinGaloisDef_132 τ p q| ≤ coeff_abs_eq_zero_lem τ := by
  have := Finset.single_le_sum (f := fun x : artinGaloisDef_1040 g × artinGaloisDef_1040 g => artinGaloisDef_132 τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [coeff_abs_eq_zero_lem, card_exists_lem_116, ← sq_abs] at *
  nlinarith [sq_nonneg (|artinGaloisDef_132 τ p q| - 1), abs_nonneg (artinGaloisDef_132 τ p q)]
theorem combinatorics_graph_le_lem_1192 (h : τ ∈ absDef_314 g) (p : artinGaloisDef_1040 g) : matrixMatrixDef_250 τ p p ≤ coeff_abs_eq_zero_lem τ ∧ (matrixMatrixDef_250 τ)⁻¹ p p ≤ coeff_abs_eq_zero_lem τ := by
  have e : (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [matrixMatrixDef_250, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_132 _), ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (abs_le_lem_1748 τ p q)
  rw [e, matrixMatrixDef_250]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem matrix_linear_le_of_card_lem_2 (δ : IsMultiplicativeSpectrumPoint g) (h : τ ∈ absDef_314 g) (p q : artinGaloisDef_1040 g) : |(δ.1 p q : ℝ)| ≤ 2 * (coeff_abs_eq_zero_lem τ * coeff_abs_eq_zero_lem (arithmeticAction δ.1 τ)) := by
  have m := CoreArithmeticNs1006.polynomial_rings_mem_lem_578 δ h
  have b := sum_le_lem_1390 ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 _ m).2.2.1 (toR (combinatoricsGraphDef_32 δ.1) *ᵥ Pi.single q 1) p
  rw [(matrix_linear_eq_lem_11196 δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (matrixMatrixDef_250 τ), col_apply,
    show (toR (combinatoricsGraphDef_32 δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, combinatoricsGraphDef_32]] at b
  nlinarith [(combinatorics_graph_le_lem_1192 h q).1, (combinatorics_graph_le_lem_1192 m p).2, matrix_linear_le_lem_14 τ, matrix_linear_le_lem_14 (arithmeticAction δ.1 τ)]
theorem abs_le_lem_1718 (h : τ ∈ absDef_314 g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * coeff_abs_eq_zero_lem τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ coeff_abs_eq_zero_lem τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (abs_le_lem_1748 τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * coeff_abs_eq_zero_lem τ := fun i k => by
    have b := sum_le_lem_1390 hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (coeff_abs_eq_zero_lem τ * (2 * coeff_abs_eq_zero_lem τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (coeff_abs_eq_zero_lem τ * (2 * coeff_abs_eq_zero_lem τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (abs_le_lem_1748 τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (matrix_linear_le_lem_14 τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [matrix_linear_le_lem_14 τ]))
theorem matrix_linear_eq_zero_of_det_lem {h : ArtinGaloisNs1088 g → ℂ} (hh : h ∈ IsNormAbsExistsPred8 𝔥) (h0 : h τ ≠ 0) {T : Set (ArtinGaloisNs1088 g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ IsNormAbsExistsPred8 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) linear_recurrence_eq_lem_228, fun x u => mul_eq_zero_of_right _ (linear_recurrence_eq_lem_836 x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (linear_recurrence_eq_lem_360 x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [abs_le_lem_1718 u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (matrix_linear_le_lem_14 x))]

theorem size (d : ArtinGaloisNs2300 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ IsAbsExistsPred6 𝔥,
    (coeff_abs_eq_zero_lem x * coeff_abs_eq_zero_lem (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, artin_galois_mem_lem_526, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ IsAbsExistsPred6 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : IsMultiplicativeSpectrumPoint g, ∀ x ∈ IsAbsExistsPred6 𝔥, a γ x = arithmeticAction δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ IsAbsExistsPred6 𝔥, coeff_abs_eq_zero_lem (a β x) ≤ C * coeff_abs_eq_zero_lem x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (artin_galois_le_lem_1308 ψ).imp fun C h x u => by rw [coeff_abs_eq_zero_lem, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : artinGaloisDef_1040 g × artinGaloisDef_1040 g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := matrix_linear_eq_of_inj_abs_lem (fun γ (i : Option (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have matrix_linear_eq_lem_9940 : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have matrix_linear_eq_lem_662 : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← matrix_linear_eq_lem_9940, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [matrix_linear_eq_lem_662, hs γ', e2])))
    (fun γ => 1 + ∑ p : artinGaloisDef_1040 g × artinGaloisDef_1040 g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := matrix_linear_le_lem_14 x
  have p2 := matrix_linear_le_lem_14 (a γ x)
  have core_arithmetic_ne_zero_lem_70 := r γ
  have matrix_linear_le_lem_512 := Finset.sum_le_card_nsmul Finset.univ (fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * coeff_abs_eq_zero_lem x * coeff_abs_eq_zero_lem (a γ x))) fun p _ => (matrix_linear_le_of_card_lem_2 (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at matrix_linear_le_lem_512
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem abelian_heights_le_lem_14 (d : ArtinGaloisNs2300 𝔥 a j ν) (Γ : Subgroup G) :
    CombinatoricsGraphNs (IsAbsExistsPred6 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) coeff_abs_eq_zero_lem := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, matrix_linear_le_lem_14 x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.threeSiteGhzOrWittVar γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem matrix_linear_eq_lem_5780 : IsComplexAnalyticEqPred94 := by
  intro diff_det_deriv_eq_lem g 𝔥 G _ a j ν d Γ W
  have K := abelian_heights_le_lem_14 d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hν x v
    have polynomial_rings_eq_lem_3516 := one_le_pow₀ (n := n * k) (matrix_linear_le_lem_14 x)
    have polynomial_rings_exists_lem_690 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le polynomial_rings_eq_lem_4406)
      (pow_nonneg (zero_le_one.trans (matrix_linear_le_lem_14 x)) _)) mvpoly_poly_eq_lem_1986.le
    have core_arithmetic_le_lem_4402 := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) polynomial_rings_eq_lem_4406)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * coeff_abs_eq_zero_lem x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := closed_iff_lem.1 h
  refine closed_iff_lem.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := matrix_linear_eq_zero_of_det_lem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, linear_recurrence_eq_lem_486, ⟨B, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := ((K.matrix_linear_ne_zero_of_matrix_lem_2 f2 u linear_recurrence_eq_lem_228 fun γ v v' => linear_recurrence_eq_lem_360 _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.core_arithmetic_eq_lem_244 f2).and (K.exp_norm_exists_lem_6 f2))).exists
  have ad : MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (diff_det_deriv_eq_lem g 𝔥 x ad).2 Γ (mvpoly_poly_eq_lem_1152 (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.schemes_curves_eq_lem_2 k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, linear_recurrence_eq_lem_486, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.artin_galois_prop_lem_1672 γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.artin_galois_prop_lem_1672 γ).1.pow k).inv fun y t => pow_ne_zero _ (K.mvpoly_poly_matrix_exists_lem_12 γ t))
  · obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := linear_recurrence_eq_lem_320 R
    refine ⟨_, abelianHeightsDef_260.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have matrix_linear_eq_lem_12938 := zero_le_one.trans (matrix_linear_le_lem_14 y)
    have combinatoricsGraphDef_634 : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ matrix_linear_eq_lem_12938 r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg matrix_linear_eq_lem_12938 _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) combinatoricsGraphDef_634)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (complexAnalyticDef_38 γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (linear_recurrence_eq_lem_500 y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (linear_recurrence_eq_lem_836 _ (polynomial_rings_eq_lem_3516 _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end MatrixLinearNs642.CombinatoricsGraphNs968
