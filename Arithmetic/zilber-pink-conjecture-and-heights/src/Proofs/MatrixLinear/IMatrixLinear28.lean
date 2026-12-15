import Proofs.MatrixLinear.GMul
import Proofs.CombinatoricsGraph.USumNeZero
import Proofs.MatrixLinear.AMatrixLinearEqPart3
import Proofs.MatrixLinear.AMatrixLinearEventually
import Proofs.MatrixLinear.LMatrixLinearNs1762
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G.I
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open NormedSpace (exp)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836)
open scoped N.CoreArithmeticNs3758
open Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def matrixLinearDef_28 (l : κ) : Matrix ι ι ℝ →ₐ[ℝ] Matrix (κ → ι) (κ → ι) ℝ := .ofLinearMap
  ⟨⟨fun x => tau_2 (update (fun _ => 1) l x), fun x y => by ext; simp only [prod_mem_of_matrix_lem_12, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [prod_mem_of_matrix_lem_12, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau_2 (update_eq_self l _)).trans abelian_heights_eq_zero_lem_150) fun x y => .symm ((witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem core_arithmetic_eq_lem_13532 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℝ) : Commute (matrixLinearDef_28 l x) (matrixLinearDef_28 l' y) :=
  (witt_subspace_eq_of_matrix_lem_78 _ _).trans (.trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (witt_subspace_eq_of_matrix_lem_78 _ _).symm)
theorem sum_eq_of_matrix_lem_240 (x y : Matrix ι ι ℝ) : matrixDef_424 κ (x * y - y * x) = matrixDef_424 κ x * matrixDef_424 κ y - matrixDef_424 κ y * matrixDef_424 κ x := by
  change ∑ l, matrixLinearDef_28 l _ = (∑ l, matrixLinearDef_28 l x) * (∑ l, matrixLinearDef_28 l y) - (∑ l, matrixLinearDef_28 l y) * ∑ l, matrixLinearDef_28 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrixLinearDef_28 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (core_arithmetic_eq_lem_13532 h.symm x y),
    map_sub, map_mul, map_mul]
theorem sum_mem_of_matrix_lem_8 (x : Matrix ι ι ℝ) : exp (matrixDef_424 κ x) = rho κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrixLinearDef_28 l x) = tau_2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact abelian_heights_eq_zero_lem_150.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => core_arithmetic_eq_lem_13532 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrixLinearDef_28 l x) = matrixLinearDef_28 l (exp x) from (NormedSpace.map_exp (matrixLinearDef_28 (ι := ι) l) (matrixLinearDef_28 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau_2 (funext fun l => if_pos (Finset.mem_univ l)))
omit [Fintype ι] [DecidableEq κ] in
theorem sum_prod_eq_lem_32 (a : κ → ι → ℝ) : (tau_2 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [tau_2, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
omit [Fintype ι] in
theorem sum_lt_lem_172 (a : ι → ℝ) : matrixDef_424 κ (diagonal a) = diagonal fun I => ∑ l, a (I l) := by
  refine (Finset.sum_congr rfl fun l _ => (congrArg tau_2 (funext fun j => ?_)).trans (sum_prod_eq_lem_32 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℝ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
omit [Fintype ι] in
theorem matrix_card_lt_lem : ArtinGaloisNs2372 (1 : Matrix ι ι ℝ) 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
omit [Fintype ι] in
theorem matrix_card_abs_exists_lem {X : Matrix ι ι ℝ} {β : ℝ} (h : ArtinGaloisNs2372 X β) : ArtinGaloisNs2372 (matrixDef_424 κ X) (Fintype.card κ * β) := fun I J => by
  change |(∑ l, tau_2 (update (fun _ => 1) l X)) I J| ≤ _
  rw [Matrix.sum_apply, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_)
  rw [prod_mem_of_matrix_lem_12, abs_mul, Finset.abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => matrix_card_lt_lem _ _)).trans (h _ _)
end

theorem analyticOrderSumDef : ∃ e : ℕ, ∀ (α p : Type) [Fintype p] (ν : ℕ) (f : α → p → ℤ) (β : α → ℝ) (F : α → ℂ) (K : ℝ), Fintype.card p ≤ ν →
    Injective f → 0 ≤ K → (∀ a, 1 ≤ β a ∧ (∀ i, |(f a i : ℝ)| ≤ β a) ∧ ‖F a‖ * β a ^ (2 * ν) ≤ K) → ‖∑' a, F a‖ ≤ K * 2 ^ (e * ν) := by
  obtain ⟨u, u0, us, ub⟩ : ∃ u : ℤ → ℝ, (∀ m, 0 ≤ u m) ∧ Summable u ∧ ∀ (m : ℤ) (b : ℝ), 1 ≤ b → |(m : ℝ)| ≤ b → 1 ≤ b ^ 2 * u m :=
    ⟨_, fun m => by positivity, ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two).mul_left 4, fun m b mvpoly_poly_eq_lem_1986 l => by
      have : (m : ℝ) + 1 / 2 ≠ 0 := fun z => by
        have : 2 * m + 1 = 0 := by exact_mod_cast (show (2 * m + 1 : ℝ) = 0 by linarith)
        omega
      rw [Real.rpow_two, sq_abs, ← mul_assoc, mul_one_div, one_le_div (by positivity)]
      nlinarith [abs_le.1 l]⟩
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑' m, u m) one_lt_two
  refine ⟨e, fun α p _ ν f β F K l artin_galois_mem_lem_526 K0 h => ?_⟩
  classical
  have p0 : ∀ g : p → ℤ, 0 ≤ ∏ i, u (g i) := fun g => Finset.prod_nonneg fun _ _ => u0 _
  have k : ∀ s : Finset α, ∑ a ∈ s, ∏ i, u (f a i) ≤ 2 ^ (e * ν) := fun s => by
    rw [← Finset.sum_image (f := fun g => ∏ i, u (g i)) artin_galois_mem_lem_526.injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (f · i)) (Finset.image_subset_iff.2
      fun a m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m) fun g _ _ => p0 g).trans ?_
    rw [← Finset.prod_univ_sum _ fun _ => u]
    refine (Finset.prod_le_prod₀ (g := fun _ => 2 ^ e) (fun _ _ => Finset.sum_nonneg fun _ _ => u0 _) fun i _ =>
      (us.sum_le_tsum _ fun _ _ => u0 _).trans he.le).trans ?_
    rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ l)
  refine (tsum_of_norm_bounded ((summable_of_sum_le (fun a => p0 _) k).hasSum.mul_left K) fun a => ?_).trans
    (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun a => p0 _) k) K0)
  have := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => zero_le_one) fun i _ => ub _ _ (h a).1 ((h a).2.1 i)
  rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul] at this
  refine (le_mul_of_one_le_right (norm_nonneg _) this).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (h a).2.2) (p0 _)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h a).1 (Nat.mul_le_mul_left _ l)) (norm_nonneg _)

theorem matrix_linear_exists_of_matrix_inj_lem_2 (z : CardStruct10) (ν : ℕ) : ∃ c : ℕ, ∀ (a ι : Type) [Fintype a] (L : ι → Matrix a a ℤ) (B : ℕ), Fintype.card a ≤ ν →
    (∀ e i j, |L e i j| ≤ B) → ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), d ≤ ν ∧ (∀ i j, |W i j| ≤ (B + 2) ^ c) ∧ (∀ e, W * L e = 0) ∧
      Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ ∀ w : a → ℂ, (∀ e, w ᵥ* (L e).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic ν).image c).bddAbove
  refine ⟨c', fun a ι _ L B l h => ?_⟩
  let q := Fintype.equivFin a
  obtain ⟨v, v1, v2, -⟩ := z _ B (Set.range fun (p : ι × a) i => L p.1 (q.symm i) p.2) (Set.forall_mem_range.2 fun p i => h _ _ _)
  obtain ⟨μ, f, artin_galois_mem_lem_526, hs, hi⟩ := exists_linearIndependent' ℂ fun j (k : a) => (v j (q k) : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k i => v (f (e k)) (q i), (Nat.card_le_card_of_injective f artin_galois_mem_lem_526).trans ((Nat.card_fin _).trans_le l), fun i j =>
    ((v1 _).1 _).trans (pow_le_pow_right₀ (by omega) (hc ⟨_, l, rfl⟩)), fun i => Matrix.ext fun k j => .trans
      (Fintype.sum_equiv q _ _ fun x => by simp [mul_comm]) ((v1 (f (e k))).2 _ ⟨(i, j), rfl⟩),
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k i => v (f (e k)) (q i)) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun j (k : a) => (v j (q k) : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  have r : ∀ φ : ℂ →ₗ[ℝ] ℝ, (fun k => (φ (w k) : ℂ)) ∈ Submodule.span ℂ (Set.range fun j (k : a) => (v j (q k) : ℂ)) := fun φ => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (fun i => φ (w (q.symm i))) (Set.forall_mem_range.2 fun p => by
      have := congrArg φ (congrFun (hw p.1) p.2)
      rw [vecMul, dotProduct, map_sum, Pi.zero_apply, map_zero] at this
      refine (Fintype.sum_equiv q.symm _ _ fun i => ?_).trans this
      rw [mul_comm (w _), map_apply, eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, matrix_eq_lem_2058]))
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => t j, funext fun k => ?_⟩
    have := congrFun ht (q k)
    rw [q.symm_apply_apply] at this
    simp [← this]
  convert add_mem (r Complex.reLm) (Submodule.smul_mem _ Complex.I (r Complex.imLm)) using 1
  exact funext fun k => (Complex.re_add_im _).symm.trans (congrArg _ (mul_comm _ _))

variable {D : PolynomialRingsNs280} {x y h k z : IsPolynomialRingsEqPred490 D.n ℝ} {p κ : Type} [Fintype κ] [DecidableEq κ]
theorem low {F F' : CoreArithmeticNs1920 D.n ℝ} {d : IsPolynomialRingsEqPred490 D.n ℝ} (e : F * F' = 1) (artin_galois_eq_lem_8148 : ad D.L ℝ h = F * diagonal d * F') {χ : ℝ}
    {𝒲 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ)} (h1 : ∀ w ∈ 𝒲, w * matrixDef_424 κ (ad D.L ℝ h) = χ • w)
    (h2 : ∀ w ∈ 𝒲, ∀ μ, 0 ≤ μ → ∀ z ∈ ConvexMeasureNs1494 D.L h μ, w * matrixDef_424 κ (ad D.L ℝ z) ∈ 𝒲) {w} (m : w ∈ 𝒲) {g} (a : g ∈ CoreArithmeticNs4008 D) (i : p)
    (I : κ → Fin D.n) (l : ∑ j, d (I j) < χ) : (w * rho κ g * rho κ F) i I = 0 := by
  have e' := mul_eq_one_comm.1 e
  have IsArtinGaloisLtPred82 : F * diagonal d = ad D.L ℝ h * F := by rw [artin_galois_eq_lem_8148, mul_assoc, e', mul_one]
  have matrix_linear_eq_lem_10958 := matrix_lt_lem_54 (κ := κ) IsArtinGaloisLtPred82
  rw [sum_lt_lem_172] at matrix_linear_eq_lem_10958
  obtain ⟨V, PolynomialRingsNs1990, MatrixLinearNs1474, AbelianHeightsNs94⟩ : ∃ V : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ), 𝒲 ≤ V ∧ (∀ μ < 0, ∀ z ∈ ConvexMeasureNs1494 D.L h μ, ∀ v ∈ V,
      v * matrixDef_424 κ (ad D.L ℝ z) ∈ V) ∧ ∀ V', 𝒲 ≤ V' → (∀ μ < 0, ∀ z ∈ ConvexMeasureNs1494 D.L h μ, ∀ v ∈ V', v * matrixDef_424 κ (ad D.L ℝ z) ∈ V') → V ≤ V' :=
    ⟨sInf {V | 𝒲 ≤ V ∧ ∀ μ < 0, ∀ z ∈ ConvexMeasureNs1494 D.L h μ, ∀ v ∈ V, v * matrixDef_424 κ (ad D.L ℝ z) ∈ V}, le_sInf fun _ a => a.1,
      fun μ l z a v b => Submodule.mem_sInf.2 fun V c => c.2 μ l z a v (Submodule.mem_sInf.1 b V c), fun _ a b => sInf_le ⟨a, b⟩⟩
  have linear_recurrence_eq_lem_486 := AbelianHeightsNs94 ⟨⟨⟨{v | ∀ i I, ∑ j, d (I j) < χ → (v * rho κ F) i I = 0}, fun a b i I l => by
    rw [Matrix.add_mul, Matrix.add_apply, a i I l, b i I l, add_zero]⟩, fun _ _ _ => by rw [Matrix.zero_mul, Matrix.zero_apply]⟩, fun c v a i I l => by
    rw [Matrix.smul_mul, Matrix.smul_apply, a i I l, smul_zero]⟩ (fun w m i I l => by
      have := congrArg (fun A => (w * A) i I) matrix_linear_eq_lem_10958
      simp only [← Matrix.mul_assoc, h1 w m, mul_diagonal, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (χ - ∑ j, d (I j)) * _ = 0 by linear_combination -this)).resolve_left (sub_pos.2 l).ne')
    fun μ core_arithmetic_ne_zero_lem_264 z a v b i I l => by
      have r : rho κ F * rho κ F' = 1 := by rw [← matrix_eq_lem_1748, e, abelian_heights_eq_zero_lem_150]
      have r' := mul_eq_one_comm.1 r
      have c := sum_eq_of_matrix_lem_240 (κ := κ) (ad D.L ℝ h) (ad D.L ℝ z)
      rw [← matrix_linear_eq_lem_4996, coeff_iff_lem_68.1 a, matrix_linear_eq_zero_lem_1314, map_smul] at c
      obtain ⟨X, hX⟩ : ∃ X, X = rho κ F' * (matrixDef_424 κ (ad D.L ℝ z) * rho κ F) := ⟨_, rfl⟩
      have c' : μ • X = diagonal (fun I => ∑ j, d (I j)) * X - X * diagonal fun I => ∑ j, d (I j) := by
        rw [← one_mul (diagonal _ * X), ← r', mul_assoc, ← mul_assoc _ _ X, matrix_linear_eq_lem_10958, hX, mul_assoc, ← mul_assoc (rho κ F), r, one_mul,
          mul_assoc, mul_assoc, matrix_linear_eq_lem_10958, ← mul_sub, ← mul_assoc (matrixDef_424 κ _), ← mul_assoc (matrixDef_424 κ _), ← sub_mul, ← c, smul_mul_assoc, mul_smul_comm]
      rw [Matrix.mul_assoc, ← one_mul (_ * rho κ F), ← r, mul_assoc, ← hX, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun J _ => mul_eq_zero.2 ((lt_or_ge _ χ).imp (b i J) fun u => ?_)
      have := congrFun (congrFun c' J) I
      rw [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (∑ j, d (J j) - ∑ j, d (I j) - μ) * _ = 0 by linear_combination -this)).resolve_left
        (ne_of_gt (by linarith))
  have linear_recurrence_eq_lem_500 := AbelianHeightsNs94 ⟨⟨⟨{v ∈ V | ∀ μ, ∀ z ∈ ConvexMeasureNs1494 D.L h μ, v * matrixDef_424 κ (ad D.L ℝ z) ∈ V}, fun a b => ⟨add_mem a.1 b.1, fun μ z c => by
    rw [Matrix.add_mul]; exact add_mem (a.2 μ z c) (b.2 μ z c)⟩⟩, zero_mem _, fun _ _ _ => by rw [Matrix.zero_mul]; exact zero_mem _⟩,
    fun c v a => ⟨V.smul_mem c a.1, fun μ z b => by rw [Matrix.smul_mul]; exact V.smul_mem c (a.2 μ z b)⟩⟩
    (fun w m => ⟨PolynomialRingsNs1990 m, fun μ z a => (lt_or_ge μ 0).elim (fun l => MatrixLinearNs1474 μ l z a w (PolynomialRingsNs1990 m)) fun l => PolynomialRingsNs1990 (h2 w m μ l z a)⟩)
    fun μ l z a v b => ⟨MatrixLinearNs1474 μ l z a v b.1, fun μ' z' a' => by
      have := add_mem (b.2 _ _ (matrix_linear_ne_zero_lem_444 a a')) (MatrixLinearNs1474 μ l z a _ (b.2 μ' z' a'))
      rwa [matrix_linear_eq_lem_4996, sum_eq_of_matrix_lem_240, Matrix.mul_sub, Matrix.mul_assoc, sub_add_cancel, ← Matrix.mul_assoc] at this⟩
  let S : Subalgebra ℝ (Matrix (κ → Fin D.n) (κ → Fin D.n) ℝ) :=
    { carrier := {A | ∀ v ∈ V, v * A ∈ V}
      mul_mem' := fun a b v m => by rw [← Matrix.mul_assoc]; exact b _ (a v m)
      add_mem' := fun a b v m => by rw [Matrix.mul_add]; exact add_mem (a v m) (b v m)
      algebraMap_mem' := fun c v m => by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]; exact V.smul_mem c m }
  have linear_recurrence_eq_lem_320 : ∀ u, rho κ (exp (ad D.L ℝ u)) ∈ S := fun u => by
    rw [← sum_mem_of_matrix_lem_8]
    refine NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
    rw [← one_mulVec u, ← e, ← mulVec_mulVec]
    induction F' *ᵥ u using Pi.single_induction with
    | zero => rw [mulVec_zero, sum_eq_zero_lem_176, map_zero]; exact zero_mem _
    | add a b c c' => rw [mulVec_add, matrix_linear_eq_lem_7480, map_add]; exact add_mem c c'
    | single j c => exact fun v m => (linear_recurrence_eq_lem_500 m).2 (d j) _ (coeff_iff_lem_68.2 (by
        rw [mulVec_mulVec, ← IsArtinGaloisLtPred82, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]))
  refine linear_recurrence_eq_lem_486 (isPreconnected_connectedComponentIn.induction₂' (fun g g' => rho κ g ∈ S → rho κ g' ∈ S) (fun g a => ?_)
    (fun _ _ _ _ _ _ a b c => b (a c)) A.matrix_linear_mem_lem_1212 a (abelian_heights_eq_zero_lem_150 (κ := κ) (a := Fin D.n) (R := ℝ) ▸ one_mem S) w (PolynomialRingsNs1990 m)) i I l
  have u := (A.closed_abs_eq_lem_4 a).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' g 1
    (nonsing_inv_mul g u)).eventually (A.sum_ne_zero_of_abs_lem univ_mem))] with g' a' b
  obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := b (A.closed_abs_eq_lem_4 (A.matrix_linear_mem_lem_2124 (A.matrix_eventually_lem a) a')).1
  obtain rfl : g' = g * exp (ad D.L ℝ v) := by rw [core_arithmetic_eq_lem_15176]; exact (mul_nonsing_inv_cancel_left _ _ u).symm
  refine ⟨fun c => matrix_eq_lem_1748 (κ := κ) g _ ▸ mul_mem c (linear_recurrence_eq_lem_320 v), fun c => ?_⟩
  have := mul_mem c (linear_recurrence_eq_lem_320 (-v))
  rwa [← matrix_eq_lem_1748, mul_assoc, matrix_linear_eq_lem_11984, core_arithmetic_eq_lem_19690, mul_one] at this

variable (p κ k) in
def convexMeasureDef_726 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ) :=
  ⟨⟨⟨{w | ∀ u ∈ ConvexMeasureNs1494 D.L k 1, ∀ z, w * ConvexMeasureNs736 D.L κ ℝ u z = 0}, fun a b u m z => by rw [Matrix.add_mul, a u m, b u m, add_zero]⟩,
    fun _ _ _ => Matrix.zero_mul _⟩, fun c w a u m z => by rw [Matrix.smul_mul, a u m, smul_zero]⟩
theorem submodule_abs_mem_lem_30 (m : z ∈ submoduleDef_176 D.L k) : ∃ c : ℝ, ∀ w ∈ convexMeasureDef_726 k p κ, w * matrixDef_424 κ (ad D.L ℝ z) = c • w := by
  induction m using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨u, hu, z, rfl⟩ := a
    refine ⟨-2⁻¹ * (u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z), fun w m => ?_⟩
    have := m u hu z
    rw [ConvexMeasureNs736, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at this
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  | zero => exact ⟨0, fun _ _ => by rw [sum_eq_zero_lem_176, map_zero, Matrix.mul_zero, zero_smul]⟩
  | add u v _ _ a b => exact a.elim fun c a => b.elim fun c' b => ⟨c + c', fun w m => by
      rw [matrix_linear_eq_lem_7480, map_add, Matrix.mul_add, a w m, b w m, add_smul]⟩
  | smul s u _ a => exact a.elim fun c a => ⟨s * c, fun w m => by rw [matrix_linear_eq_zero_lem_1314, map_smul, Matrix.mul_smul, a w m, smul_smul]⟩
theorem matrix_linear_mem_lem_248 (a : ∀ u ∈ ConvexMeasureNs1494 D.L k 1, ad D.L ℝ z *ᵥ u ∈ ConvexMeasureNs1494 D.L k 1) {w} (m : w ∈ convexMeasureDef_726 k p κ) : w * matrixDef_424 κ (ad D.L ℝ z) ∈ convexMeasureDef_726 k p κ :=
  fun u b v => by
    have c : matrixDef_424 κ (ad D.L ℝ z) * ConvexMeasureNs736 D.L κ ℝ u v = ConvexMeasureNs736 D.L κ ℝ u v * matrixDef_424 κ (ad D.L ℝ z) + ConvexMeasureNs736 D.L κ ℝ (ad D.L ℝ z *ᵥ u) v +
        ConvexMeasureNs736 D.L κ ℝ u (ad D.L ℝ z *ᵥ v) := by
      have c := sum_eq_of_matrix_lem_240 (κ := κ) (ad D.L ℝ z) (ad D.L ℝ (ad D.L ℝ u *ᵥ v))
      rw [← matrix_linear_eq_lem_4996, show ad D.L ℝ z *ᵥ ad D.L ℝ u *ᵥ v = ad D.L ℝ (ad D.L ℝ z *ᵥ u) *ᵥ v + ad D.L ℝ u *ᵥ ad D.L ℝ z *ᵥ v from
        leibniz_lie z u v, matrix_linear_eq_lem_7480, map_add] at c
      simp only [ConvexMeasureNs736, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, matrix_eq_lem_1636]
      linear_combination (norm := module) (-2 : ℝ) • c
    rw [Matrix.mul_assoc, c, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, m u b, m u b, m _ (a u b), Matrix.zero_mul, add_zero,
      add_zero]

open N.A (CoreArithmeticNs632 submodule_le_lem_34 ev submodule_matrix_mem_lem_30) in
theorem matrix_linear_eq_of_matrix_lem_4 {T C s : ℕ} {τ : Fin s → ℝ} {κ : Fin s → IsPolynomialRingsEqPred490 D.n ℝ} (C0 : 0 < C) (g : MatrixLinearNs1282 D T C y x h) (polynomial_rings_iff_lem_218 : Lie.ArtinGaloisNs1316 D.L x h τ κ) :
    h ∈ submoduleDef_176 D.L (∑ j, κ j) ∧ ∀ μ, 0 ≤ μ → ∀ z ∈ ConvexMeasureNs1494 D.L h μ, ∀ u ∈ ConvexMeasureNs1494 D.L (∑ j, κ j) 1, ad D.L ℝ z *ᵥ u ∈ ConvexMeasureNs1494 D.L (∑ j, κ j) 1 := by
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_exists_lem_38 g
  have M := (card_prod_eq_lem_8 D).convexMeasureDef_606 x B.1
  have C := Z.C
  have matrixLinearDef_936 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith [B.2.1]))
  obtain ⟨φ, r⟩ := N.CoreArithmeticNs3758.IsMvpolyPolyCoeffNeZeroPred (D := D)
  obtain ⟨_, e, b, -, O, F, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (card_prod_eq_lem_8 D).matrixDef_10 r Z.F Z.D
    (fun b => submodule_eq_lem_358 (P := P) a b ▸ fun φ _ m => submodule_iff_lem_144 (matrix_linear_iff_lem_1258.1 m φ)) B.1
  have st := (polynomial_rings_eq_lem_3516 Finset.univ (by simp)).1
  have R := O.det_eq_lem_342 M F Finset.univ
  have e1 : ∑ i, e i ∈ CoreArithmeticNs632 (combinatoricsGraphDef_40 P) a 1 := sum_mem fun i _ => submodule_le_lem_34 (mvpoly_poly_eq_lem_1986 i).1 (mvpoly_poly_eq_lem_1986 i).2.2.1
  replace polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4406.1
  rw [Finset.sum_add_distrib, ← map_sum] at polynomial_rings_eq_lem_4406
  generalize ∑ i, e i = E, N.A.MatrixLinearNs718.submoduleAbsDef e (polynomial_rings_eq_lem_48 D x ∘ e) Finset.univ = w at R st e1 polynomial_rings_eq_lem_4406
  have linear_recurrence_eq_lem_476 : ∀ j, polynomial_rings_eq_lem_48 D x (κ j) = -κ j := fun j => matrix_linear_iff_lem_396.1 (polynomial_rings_iff_lem_218.pos j).2.2.1
  have fr := fun τ => N.A.matrixLinearDef_1116 M (τ := τ) linear_recurrence_eq_lem_476 (fun j => by
    have := (polynomial_rings_iff_lem_218.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) polynomial_rings_iff_lem_218.matrix_linear_eq_lem_5210
  obtain ⟨ε, f1, f2⟩ := fr τ
  rw [← polynomial_rings_iff_lem_218.sum] at f1 f2
  have e0 := N.A.matrix_linear_eq_of_mvpoly_poly_lem_8 C Z.F Z.D (sum_mem fun j _ => (Z.nat_deg_exists_lem_2 (f1 j).1 (polynomial_rings_iff_lem_218.pos j).1).1) e1 (Z.polynomial_rings_eq_lem_776 matrixLinearDef_936 f2) polynomial_rings_eq_lem_4406
  have sq : ∀ u ∈ ev w 2, ∀ v, polynomial_rings_eq_lem_48 D x v = -v → u - polynomial_rings_eq_lem_48 D x u = ⁅v, x⁆ → ⁅u, polynomial_rings_eq_lem_48 D x E⁆ + ⁅E, polynomial_rings_eq_lem_48 D x u⁆ = -v := fun u m v p q => by
    have convexMeasureDef_642 := (R.convexMeasureDef_642 M m).2
    have l1 := congrArg (polynomial_rings_eq_lem_48 D x) convexMeasureDef_642
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← sub_neg_eq_add, ← l1, ← convexMeasureDef_642, ← sub_lie, q, ← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact matrix_linear_iff_lem_1210.1 p
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have := sq E (submodule_matrix_mem_lem_30.2 R.top) (∑ j, κ j) (by simp only [map_sum, linear_recurrence_eq_lem_476, Finset.sum_neg_distrib]) (by
      rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
      exact Finset.sum_congr rfl fun j _ => (f1 j).2)
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • this
  have submoduleDef_184 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ v ∈ ConvexMeasureNs1494 D.L (∑ j, κ j) 1 := fun v => by
    rw [submodule_matrix_mem_lem_30, smul_lie, smul_right_inj (two_ne_zero' ℝ), coeff_iff_lem_68, one_smul]
    rfl
  obtain ⟨ε, f1, -⟩ := fr 1
  refine ⟨polynomial_rings_iff_lem_218.sum ▸ sum_mem fun j _ => Submodule.smul_mem _ _ ?_, fun μ l z m u b => (submoduleDef_184 _).1 (st z (l.eq_or_lt.elim (fun l => Z.polynomial_rings_eq_lem_776 matrixLinearDef_936
    ((coeff_iff_lem_68.1 m).trans (by rw [← l, zero_smul]))) fun l => submodule_le_lem_34 zero_le_one (Z.nat_deg_exists_lem_2 (coeff_iff_lem_68.1 m) l).1) u ((submoduleDef_184 u).2 b))⟩
  have m : ε j ∈ ConvexMeasureNs1494 D.L (∑ j, κ j) 1 := coeff_iff_lem_68.2 (.trans (congrArg (⁅·, ε j⁆) (Finset.sum_congr rfl fun i _ => (one_smul ℝ (κ i)).symm) :) (f1 j).1)
  rw [← neg_mem_iff, ← sq _ ((submoduleDef_184 _).2 m) _ (linear_recurrence_eq_lem_476 j) (f1 j).2]
  exact add_mem (Submodule.subset_span ⟨_, m, _, rfl⟩) (Submodule.subset_span ⟨_, (submoduleDef_184 _).1 (submodule_matrix_mem_lem_30.2 R.top), _, rfl⟩)

end PureShimura.CombinatoricsGraphNs1064.G.I
