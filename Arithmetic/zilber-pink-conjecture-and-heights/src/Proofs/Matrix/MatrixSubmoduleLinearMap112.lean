import Proofs.Matrix.MatrixDetSubmoduleEq30
import Proofs.Matrix.MatrixLinearMapSubgroupMem
import Proofs.Submodule.TraceFinrankSubmoduleEqZero
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
import Proofs.Polynomial.PolyMatrixTraceDefs
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G.I
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Filter Topology
open W (aux_sym_11009 aux_sym_2804 auxDef_194)
open NormedSpace (exp)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863)
open scoped N.aux_sym_10325
open Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def aux_sym_180 (l : κ) : Matrix ι ι ℝ →ₐ[ℝ] Matrix (κ → ι) (κ → ι) ℝ := .ofLinearMap
  ⟨⟨fun x => aux_sym_358 (update (fun _ => 1) l x), fun x y => by ext; simp only [finset_prod_mem_of_matrix_lem, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [finset_prod_mem_of_matrix_lem, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg aux_sym_358 (update_eq_self l _)).trans aux_eq_lem_9635) fun x y => .symm ((aux_lem_18931 _ _).trans (congrArg aux_sym_358 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem aux_lem_17468 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℝ) : Commute (aux_sym_180 l x) (aux_sym_180 l' y) :=
  (aux_lem_18931 _ _).trans (.trans (congrArg aux_sym_358 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (aux_lem_18931 _ _).symm)
theorem eq_of_matrix_lem_740 (x y : Matrix ι ι ℝ) : matrixLinearMapRingHomDef_7 κ (x * y - y * x) = matrixLinearMapRingHomDef_7 κ x * matrixLinearMapRingHomDef_7 κ y - matrixLinearMapRingHomDef_7 κ y * matrixLinearMapRingHomDef_7 κ x := by
  change ∑ l, aux_sym_180 l _ = (∑ l, aux_sym_180 l x) * (∑ l, aux_sym_180 l y) - (∑ l, aux_sym_180 l y) * ∑ l, aux_sym_180 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, aux_sym_180 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (aux_lem_17468 h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_eq_of_matrix_lem_3 (x : Matrix ι ι ℝ) : exp (matrixLinearMapRingHomDef_7 κ x) = aux_sym_7793 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, aux_sym_180 l x) = aux_sym_358 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact aux_eq_lem_9635.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => aux_lem_17468 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (aux_sym_180 l x) = aux_sym_180 l (exp x) from (NormedSpace.map_exp (aux_sym_180 (ι := ι) l) (aux_sym_180 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (aux_lem_18931 _ _).trans (congrArg aux_sym_358 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg aux_sym_358 (funext fun l => if_pos (Finset.mem_univ l)))
omit [Fintype ι] [DecidableEq κ] in
theorem prod_eq_lem_17 (a : κ → ι → ℝ) : (aux_sym_358 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [aux_sym_358, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
omit [Fintype ι] in
theorem sum_eq_lem_865 (a : ι → ℝ) : matrixLinearMapRingHomDef_7 κ (diagonal a) = diagonal fun I => ∑ l, a (I l) := by
  refine (Finset.sum_congr rfl fun l _ => (congrArg aux_sym_358 (funext fun j => ?_)).trans (prod_eq_lem_17 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℝ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
omit [Fintype ι] in
theorem matrix_lem_111 : aux_sym_8252 (1 : Matrix ι ι ℝ) 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
omit [Fintype ι] in
theorem card_of_matrix_lem_3 {X : Matrix ι ι ℝ} {β : ℝ} (h : aux_sym_8252 X β) : aux_sym_8252 (matrixLinearMapRingHomDef_7 κ X) (Fintype.card κ * β) := fun I J => by
  change |(∑ l, aux_sym_358 (update (fun _ => 1) l X)) I J| ≤ _
  rw [Matrix.sum_apply, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_)
  rw [finset_prod_mem_of_matrix_lem, abs_mul, Finset.abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => matrix_lem_111 _ _)).trans (h _ _)
end

theorem complex_sum_aux : ∃ e : ℕ, ∀ (α p : Type) [Fintype p] (ν : ℕ) (f : α → p → ℤ) (β : α → ℝ) (F : α → ℂ) (K : ℝ), Fintype.card p ≤ ν →
    Injective f → 0 ≤ K → (∀ a, 1 ≤ β a ∧ (∀ i, |(f a i : ℝ)| ≤ β a) ∧ ‖F a‖ * β a ^ (2 * ν) ≤ K) → ‖∑' a, F a‖ ≤ K * 2 ^ (e * ν) := by
  obtain ⟨u, u0, us, ub⟩ : ∃ u : ℤ → ℝ, (∀ m, 0 ≤ u m) ∧ Summable u ∧ ∀ (m : ℤ) (b : ℝ), 1 ≤ b → |(m : ℝ)| ≤ b → 1 ≤ b ^ 2 * u m :=
    ⟨_, fun m => by positivity, ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two).mul_left 4, fun m b aux_sym_8407 l => by
      have : (m : ℝ) + 1 / 2 ≠ 0 := fun z => by
        have : 2 * m + 1 = 0 := by exact_mod_cast (show (2 * m + 1 : ℝ) = 0 by linarith)
        omega
      rw [Real.rpow_two, sq_abs, ← mul_assoc, mul_one_div, one_le_div (by positivity)]
      nlinarith [abs_le.1 l]⟩
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑' m, u m) one_lt_two
  refine ⟨e, fun α p _ ν f β F K l aux_sym_4494 K0 h => ?_⟩
  classical
  have p0 : ∀ g : p → ℤ, 0 ≤ ∏ i, u (g i) := fun g => Finset.prod_nonneg fun _ _ => u0 _
  have k : ∀ s : Finset α, ∑ a ∈ s, ∏ i, u (f a i) ≤ 2 ^ (e * ν) := fun s => by
    rw [← Finset.sum_image (f := fun g => ∏ i, u (g i)) aux_sym_4494.injOn]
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

theorem aux_sym_9183 (z : auxDef_961) (ν : ℕ) : ∃ c : ℕ, ∀ (a ι : Type) [Fintype a] (L : ι → Matrix a a ℤ) (B : ℕ), Fintype.card a ≤ ν →
    (∀ e i j, |L e i j| ≤ B) → ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), d ≤ ν ∧ (∀ i j, |W i j| ≤ (B + 2) ^ c) ∧ (∀ e, W * L e = 0) ∧
      Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ ∀ w : a → ℂ, (∀ e, w ᵥ* (L e).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic ν).image c).bddAbove
  refine ⟨c', fun a ι _ L B l h => ?_⟩
  let q := Fintype.equivFin a
  obtain ⟨v, v1, v2, -⟩ := z _ B (Set.range fun (p : ι × a) i => L p.1 (q.symm i) p.2) (Set.forall_mem_range.2 fun p i => h _ _ _)
  obtain ⟨μ, f, aux_sym_4494, hs, hi⟩ := exists_linearIndependent' ℂ fun j (k : a) => (v j (q k) : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k i => v (f (e k)) (q i), (Nat.card_le_card_of_injective f aux_sym_4494).trans ((Nat.card_fin _).trans_le l), fun i j =>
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
      rw [mul_comm (w _), map_apply, eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, aux_eq_lem_11203]))
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => t j, funext fun k => ?_⟩
    have := congrFun ht (q k)
    rw [q.symm_apply_apply] at this
    simp [← this]
  convert add_mem (r Complex.reLm) (Submodule.smul_mem _ Complex.I (r Complex.imLm)) using 1
  exact funext fun k => (Complex.re_add_im _).symm.trans (congrArg _ (mul_comm _ _))

variable {D : AuxStruct54} {x y h k z : aux_sym_3583 D.n ℝ} {p κ : Type} [Fintype κ] [DecidableEq κ]
theorem low {F F' : aux_sym_5046 D.n ℝ} {d : aux_sym_3583 D.n ℝ} (e : F * F' = 1) (aux_sym_8600 : ad D.L ℝ h = F * diagonal d * F') {χ : ℝ}
    {𝒲 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ)} (h1 : ∀ w ∈ 𝒲, w * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ h) = χ • w)
    (h2 : ∀ w ∈ 𝒲, ∀ μ, 0 ≤ μ → ∀ z ∈ aux_sym_7418 D.L h μ, w * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ 𝒲) {w} (m : w ∈ 𝒲) {g} (a : g ∈ aux_sym_11009 D) (i : p)
    (I : κ → Fin D.n) (l : ∑ j, d (I j) < χ) : (w * aux_sym_7793 κ g * aux_sym_7793 κ F) i I = 0 := by
  have e' := mul_eq_one_comm.1 e
  have aux_sym_8653 : F * diagonal d = ad D.L ℝ h * F := by rw [aux_sym_8600, mul_assoc, e', mul_one]
  have aux_sym_8615 := eq_of_matrix_lem_244 (κ := κ) aux_sym_8653
  rw [sum_eq_lem_865] at aux_sym_8615
  obtain ⟨V, aux_sym_9435, aux_sym_5670, aux_sym_1518⟩ : ∃ V : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ), 𝒲 ≤ V ∧ (∀ μ < 0, ∀ z ∈ aux_sym_7418 D.L h μ, ∀ v ∈ V,
      v * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ V) ∧ ∀ V', 𝒲 ≤ V' → (∀ μ < 0, ∀ z ∈ aux_sym_7418 D.L h μ, ∀ v ∈ V', v * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ V') → V ≤ V' :=
    ⟨sInf {V | 𝒲 ≤ V ∧ ∀ μ < 0, ∀ z ∈ aux_sym_7418 D.L h μ, ∀ v ∈ V, v * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ V}, le_sInf fun _ a => a.1,
      fun μ l z a v b => Submodule.mem_sInf.2 fun V c => c.2 μ l z a v (Submodule.mem_sInf.1 b V c), fun _ a b => sInf_le ⟨a, b⟩⟩
  have aux_sym_5336 := aux_sym_1518 ⟨⟨⟨{v | ∀ i I, ∑ j, d (I j) < χ → (v * aux_sym_7793 κ F) i I = 0}, fun a b i I l => by
    rw [Matrix.add_mul, Matrix.add_apply, a i I l, b i I l, add_zero]⟩, fun _ _ _ => by rw [Matrix.zero_mul, Matrix.zero_apply]⟩, fun c v a i I l => by
    rw [Matrix.smul_mul, Matrix.smul_apply, a i I l, smul_zero]⟩ (fun w m i I l => by
      have := congrArg (fun A => (w * A) i I) aux_sym_8615
      simp only [← Matrix.mul_assoc, h1 w m, mul_diagonal, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (χ - ∑ j, d (I j)) * _ = 0 by linear_combination -this)).resolve_left (sub_pos.2 l).ne')
    fun μ aux_sym_3731 z a v b i I l => by
      have r : aux_sym_7793 κ F * aux_sym_7793 κ F' = 1 := by rw [← eq_of_matrix_lem_526, e, aux_eq_lem_9635]
      have r' := mul_eq_one_comm.1 r
      have c := eq_of_matrix_lem_740 (κ := κ) (ad D.L ℝ h) (ad D.L ℝ z)
      rw [← aux_eq_lem_5927, aux_iff_lem_1556.1 a, aux_sym_8511, map_smul] at c
      obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_7793 κ F' * (matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) * aux_sym_7793 κ F) := ⟨_, rfl⟩
      have c' : μ • X = diagonal (fun I => ∑ j, d (I j)) * X - X * diagonal fun I => ∑ j, d (I j) := by
        rw [← one_mul (diagonal _ * X), ← r', mul_assoc, ← mul_assoc _ _ X, aux_sym_8615, hX, mul_assoc, ← mul_assoc (aux_sym_7793 κ F), r, one_mul,
          mul_assoc, mul_assoc, aux_sym_8615, ← mul_sub, ← mul_assoc (matrixLinearMapRingHomDef_7 κ _), ← mul_assoc (matrixLinearMapRingHomDef_7 κ _), ← sub_mul, ← c, smul_mul_assoc, mul_smul_comm]
      rw [Matrix.mul_assoc, ← one_mul (_ * aux_sym_7793 κ F), ← r, mul_assoc, ← hX, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun J _ => mul_eq_zero.2 ((lt_or_ge _ χ).imp (b i J) fun u => ?_)
      have := congrFun (congrFun c' J) I
      rw [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (∑ j, d (J j) - ∑ j, d (I j) - μ) * _ = 0 by linear_combination -this)).resolve_left
        (ne_of_gt (by linarith))
  have aux_sym_5555 := aux_sym_1518 ⟨⟨⟨{v ∈ V | ∀ μ, ∀ z ∈ aux_sym_7418 D.L h μ, v * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ V}, fun a b => ⟨add_mem a.1 b.1, fun μ z c => by
    rw [Matrix.add_mul]; exact add_mem (a.2 μ z c) (b.2 μ z c)⟩⟩, zero_mem _, fun _ _ _ => by rw [Matrix.zero_mul]; exact zero_mem _⟩,
    fun c v a => ⟨V.smul_mem c a.1, fun μ z b => by rw [Matrix.smul_mul]; exact V.smul_mem c (a.2 μ z b)⟩⟩
    (fun w m => ⟨aux_sym_9435 m, fun μ z a => (lt_or_ge μ 0).elim (fun l => aux_sym_5670 μ l z a w (aux_sym_9435 m)) fun l => aux_sym_9435 (h2 w m μ l z a)⟩)
    fun μ l z a v b => ⟨aux_sym_5670 μ l z a v b.1, fun μ' z' a' => by
      have := add_mem (b.2 _ _ (aux_mem_lem_1383 a a')) (aux_sym_5670 μ l z a _ (b.2 μ' z' a'))
      rwa [aux_eq_lem_5927, eq_of_matrix_lem_740, Matrix.mul_sub, Matrix.mul_assoc, sub_add_cancel, ← Matrix.mul_assoc] at this⟩
  let S : Subalgebra ℝ (Matrix (κ → Fin D.n) (κ → Fin D.n) ℝ) :=
    { carrier := {A | ∀ v ∈ V, v * A ∈ V}
      mul_mem' := fun a b v m => by rw [← Matrix.mul_assoc]; exact b _ (a v m)
      add_mem' := fun a b v m => by rw [Matrix.mul_add]; exact add_mem (a v m) (b v m)
      algebraMap_mem' := fun c v m => by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]; exact V.smul_mem c m }
  have aux_sym_3657 : ∀ u, aux_sym_7793 κ (exp (ad D.L ℝ u)) ∈ S := fun u => by
    rw [← exp_eq_of_matrix_lem_3]
    refine NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
    rw [← one_mulVec u, ← e, ← mulVec_mulVec]
    induction F' *ᵥ u using Pi.single_induction with
    | zero => rw [mulVec_zero, aux_eq_zero_lem_1359, map_zero]; exact zero_mem _
    | add a b c c' => rw [mulVec_add, aux_sym_5935, map_add]; exact add_mem c c'
    | single j c => exact fun v m => (aux_sym_5555 m).2 (d j) _ (aux_iff_lem_1556.2 (by
        rw [mulVec_mulVec, ← aux_sym_8653, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]))
  refine aux_sym_5336 (isPreconnected_connectedComponentIn.induction₂' (fun g g' => aux_sym_7793 κ g ∈ S → aux_sym_7793 κ g' ∈ S) (fun g a => ?_)
    (fun _ _ _ _ _ _ a b c => b (a c)) A.aux_mem_lem_1225 a (aux_eq_lem_9635 (κ := κ) (a := Fin D.n) (R := ℝ) ▸ one_mem S) w (aux_sym_9435 m)) i I l
  have u := (A.aux_sym_2952 a).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' g 1
    (nonsing_inv_mul g u)).eventually (A.aux_sym_3679 univ_mem))] with g' a' b
  obtain ⟨v, -, aux_sym_6589⟩ := b (A.aux_sym_2952 (A.aux_mem_lem_2090 (A.aux_mem_lem_502 a) a')).1
  obtain rfl : g' = g * exp (ad D.L ℝ v) := by rw [aux_sym_6589]; exact (mul_nonsing_inv_cancel_left _ _ u).symm
  refine ⟨fun c => eq_of_matrix_lem_526 (κ := κ) g _ ▸ mul_mem c (aux_sym_3657 v), fun c => ?_⟩
  have := mul_mem c (aux_sym_3657 (-v))
  rwa [← eq_of_matrix_lem_526, mul_assoc, aux_eq_lem_14178, exp_eq_lem_88, mul_one] at this

variable (p κ k) in
def aux_sym_9073 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ) :=
  ⟨⟨⟨{w | ∀ u ∈ aux_sym_7418 D.L k 1, ∀ z, w * aux_sym_3475 D.L κ ℝ u z = 0}, fun a b u m z => by rw [Matrix.add_mul, a u m, b u m, add_zero]⟩,
    fun _ _ _ => Matrix.zero_mul _⟩, fun c w a u m z => by rw [Matrix.smul_mul, a u m, smul_zero]⟩
theorem aux_eq_lem_10106 (m : z ∈ aux_sym_5578 D.L k) : ∃ c : ℝ, ∀ w ∈ aux_sym_9073 k p κ, w * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) = c • w := by
  induction m using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨u, hu, z, rfl⟩ := a
    refine ⟨-2⁻¹ * (u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z), fun w m => ?_⟩
    have := m u hu z
    rw [aux_sym_3475, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at this
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  | zero => exact ⟨0, fun _ _ => by rw [aux_eq_zero_lem_1359, map_zero, Matrix.mul_zero, zero_smul]⟩
  | add u v _ _ a b => exact a.elim fun c a => b.elim fun c' b => ⟨c + c', fun w m => by
      rw [aux_sym_5935, map_add, Matrix.mul_add, a w m, b w m, add_smul]⟩
  | smul s u _ a => exact a.elim fun c a => ⟨s * c, fun w m => by rw [aux_sym_8511, map_smul, Matrix.mul_smul, a w m, smul_smul]⟩
theorem aux_mem_lem_265 (a : ∀ u ∈ aux_sym_7418 D.L k 1, ad D.L ℝ z *ᵥ u ∈ aux_sym_7418 D.L k 1) {w} (m : w ∈ aux_sym_9073 k p κ) : w * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) ∈ aux_sym_9073 k p κ :=
  fun u b v => by
    have c : matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) * aux_sym_3475 D.L κ ℝ u v = aux_sym_3475 D.L κ ℝ u v * matrixLinearMapRingHomDef_7 κ (ad D.L ℝ z) + aux_sym_3475 D.L κ ℝ (ad D.L ℝ z *ᵥ u) v +
        aux_sym_3475 D.L κ ℝ u (ad D.L ℝ z *ᵥ v) := by
      have c := eq_of_matrix_lem_740 (κ := κ) (ad D.L ℝ z) (ad D.L ℝ (ad D.L ℝ u *ᵥ v))
      rw [← aux_eq_lem_5927, show ad D.L ℝ z *ᵥ ad D.L ℝ u *ᵥ v = ad D.L ℝ (ad D.L ℝ z *ᵥ u) *ᵥ v + ad D.L ℝ u *ᵥ ad D.L ℝ z *ᵥ v from
        leibniz_lie z u v, aux_sym_5935, map_add] at c
      simp only [aux_sym_3475, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, aux_eq_lem_8861]
      linear_combination (norm := module) (-2 : ℝ) • c
    rw [Matrix.mul_assoc, c, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, m u b, m u b, m _ (a u b), Matrix.zero_mul, add_zero,
      add_zero]

open N.A (aux_sym_1473 aux_lem_4307 ev aux_lem_16614) in
theorem aux_sym_187 {T C s : ℕ} {τ : Fin s → ℝ} {κ : Fin s → aux_sym_3583 D.n ℝ} (C0 : 0 < C) (g : aux_sym_4990 D T C y x h) (aux_sym_4243 : Lie.AuxStruct153 D.L x h τ κ) :
    h ∈ aux_sym_5578 D.L (∑ j, κ j) ∧ ∀ μ, 0 ≤ μ → ∀ z ∈ aux_sym_7418 D.L h μ, ∀ u ∈ aux_sym_7418 D.L (∑ j, κ j) 1, ad D.L ℝ z *ᵥ u ∈ aux_sym_7418 D.L (∑ j, κ j) 1 := by
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_eq_lem_75 g
  have M := (aux_lem_18148 D).aux_sym_7325 x B.1
  have C := Z.C
  have aux_sym_6713 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith [B.2.1]))
  obtain ⟨φ, r⟩ := N.aux_sym_10325.aux_sym_638 (D := D)
  obtain ⟨_, e, b, -, O, F, -, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_lem_18148 D).aux_sym_288 r Z.F Z.D
    (fun b => eq_of_option_lem_73 (P := P) a b ▸ fun φ _ m => aux_sym_7515 (aux_lem_33201.1 m φ)) B.1
  have st := (aux_sym_5404 Finset.univ (by simp)).1
  have R := O.aux_sym_9805 M F Finset.univ
  have e1 : ∑ i, e i ∈ aux_sym_1473 (aux_sym_490 P) a 1 := sum_mem fun i _ => aux_lem_4307 (aux_sym_8407 i).1 (aux_sym_8407 i).2.2.1
  replace aux_sym_6691 := aux_sym_6691.1
  rw [Finset.sum_add_distrib, ← map_sum] at aux_sym_6691
  generalize ∑ i, e i = E, N.A.aux_sym_2504.aux_sym_179 e (aux_decl_176 D x ∘ e) Finset.univ = w at R st e1 aux_sym_6691
  have aux_sym_5270 : ∀ j, aux_decl_176 D x (κ j) = -κ j := fun j => aux_iff_lem_679.1 (aux_sym_4243.pos j).2.2.1
  have fr := fun τ => N.A.aux_sym_7649 M (τ := τ) aux_sym_5270 (fun j => by
    have := (aux_sym_4243.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) aux_sym_4243.aux_sym_4253
  obtain ⟨ε, f1, f2⟩ := fr τ
  rw [← aux_sym_4243.sum] at f1 f2
  have e0 := N.A.aux_lem_361 C Z.F Z.D (sum_mem fun j _ => (Z.aux_sym_233 (f1 j).1 (aux_sym_4243.pos j).1).1) e1 (Z.aux_sym_1389 aux_sym_6713 f2) aux_sym_6691
  have sq : ∀ u ∈ ev w 2, ∀ v, aux_decl_176 D x v = -v → u - aux_decl_176 D x u = ⁅v, x⁆ → ⁅u, aux_decl_176 D x E⁆ + ⁅E, aux_decl_176 D x u⁆ = -v := fun u m v p q => by
    have aux_sym_7933 := (R.aux_sym_7933 M m).2
    have l1 := congrArg (aux_decl_176 D x) aux_sym_7933
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← sub_neg_eq_add, ← l1, ← aux_sym_7933, ← sub_lie, q, ← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact aux_iff_lem_1984.1 p
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have := sq E (aux_lem_16614.2 R.top) (∑ j, κ j) (by simp only [map_sum, aux_sym_5270, Finset.sum_neg_distrib]) (by
      rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
      exact Finset.sum_congr rfl fun j _ => (f1 j).2)
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • this
  have aux_sym_5862 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ v ∈ aux_sym_7418 D.L (∑ j, κ j) 1 := fun v => by
    rw [aux_lem_16614, smul_lie, smul_right_inj (two_ne_zero' ℝ), aux_iff_lem_1556, one_smul]
    rfl
  obtain ⟨ε, f1, -⟩ := fr 1
  refine ⟨aux_sym_4243.sum ▸ sum_mem fun j _ => Submodule.smul_mem _ _ ?_, fun μ l z m u b => (aux_sym_5862 _).1 (st z (l.eq_or_lt.elim (fun l => Z.aux_sym_1389 aux_sym_6713
    ((aux_iff_lem_1556.1 m).trans (by rw [← l, zero_smul]))) fun l => aux_lem_4307 zero_le_one (Z.aux_sym_233 (aux_iff_lem_1556.1 m) l).1) u ((aux_sym_5862 u).2 b))⟩
  have m : ε j ∈ aux_sym_7418 D.L (∑ j, κ j) 1 := aux_iff_lem_1556.2 (.trans (congrArg (⁅·, ε j⁆) (Finset.sum_congr rfl fun i _ => (one_smul ℝ (κ i)).symm) :) (f1 j).1)
  rw [← neg_mem_iff, ← sq _ ((aux_sym_5862 _).2 m) _ (aux_sym_5270 j) (f1 j).2]
  exact add_mem (Submodule.subset_span ⟨_, m, _, rfl⟩) (Submodule.subset_span ⟨_, (aux_sym_5862 _).1 (aux_lem_16614.2 R.top), _, rfl⟩)

end aux_sym_6671.aux_sym_10665.G.I
