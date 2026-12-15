import Proofs.CombinatoricsGraph.MatrixLinearNs1846ArtinGaloisNs220
import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.PolynomialRings.MatrixLinearNs1586MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs852MvpolyPolySum
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1846
open Matrix
structure CombinatoricsGraphNs186 (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ PolynomialRingsNs64 (Real.exp B - 1) d
def CoreArithmeticNs86 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 B (s * x i)
def FinrankSubmoduleAbsStruct2 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, CombinatoricsGraphNs186 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, CombinatoricsGraphNs186 (ρ * (B + ρ)) (v j)}
theorem ext : IsMatrixExistsPred210 := schemes_curves_eq_lem_1782 fun L c => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem CombinatoricsGraphNs186.core_arithmetic_eq_lem_15082 (h : CombinatoricsGraphNs186 B x) : W.CombinatoricsGraphNs186 B x := ⟨h.1, h.2⟩
theorem core_arithmetic_eq_zero_lem_780 (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem tot_deg_le_lem_164 (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (core_arithmetic_eq_zero_lem_780 B)) (b'.trans (core_arithmetic_eq_zero_lem_780 B'))]
theorem matrixDef_140 (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (core_arithmetic_eq_zero_lem_780 B)), core_arithmetic_eq_zero_lem_780 B']
theorem CombinatoricsGraphNs186.polynomial_rings_eq_lem_2 (h : CombinatoricsGraphNs186 B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.polynomial_rings_eq_lem_2)
theorem CombinatoricsGraphNs186.matrix_linear_le_lem_12 (h : CombinatoricsGraphNs186 B x) (b : 0 ≤ B) : PolynomialRingsNs64 (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, combinatorics_graph_eq_lem_1490.mono (b.trans (core_arithmetic_eq_zero_lem_780 B)), e ▸ zero_mem _⟩) id
theorem CombinatoricsGraphNs186.convexMeasureDef_16 {K} {t : ℝ} (h : W.CombinatoricsGraphNs186 B x) (k : ArtinGaloisNs220 t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : CombinatoricsGraphNs186 B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem exp_exists_of_card_lem {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, CombinatoricsGraphNs186 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, ArtinGaloisNs220 (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (card_abs_exists_lem_8 s fun i m => (h i m).matrix_linear_le_lem_12 b).imp fun _ a => ⟨a.1.mono (matrixDef_140 b b' l), a.2⟩
namespace P
theorem mono (h : CombinatoricsGraphNs186 B x) (hB : B ≤ B') : CombinatoricsGraphNs186 B' x :=
  ⟨h.1, (W.MatrixLinearNs852.mono h.core_arithmetic_eq_lem_15082 hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs186 B 0 := ⟨isIntegral_zero, W.MatrixLinearNs852.mvpoly_poly_eq_lem_20.2, .inl rfl⟩
theorem mvpoly_poly_eq_lem : CombinatoricsGraphNs186 0 1 := .convexMeasureDef_16 W.MatrixLinearNs852.mvpoly_poly_eq_lem combinatorics_graph_eq_lem_1490 (one_mem _) (core_arithmetic_eq_zero_lem_780 0)
theorem mul (h : CombinatoricsGraphNs186 B x) (h' : CombinatoricsGraphNs186 B' y) : CombinatoricsGraphNs186 (B + B') (x * y) := ⟨h.1.mul h'.1, (W.MatrixLinearNs852.mul h.core_arithmetic_eq_lem_15082 h'.core_arithmetic_eq_lem_15082).2, or_iff_not_imp_left.2 fun z =>
  have a := h.polynomial_rings_eq_lem_2 (left_ne_zero_of_mul z)
  have b := h'.polynomial_rings_eq_lem_2 (right_ne_zero_of_mul z)
  ((h.matrix_linear_le_lem_12 a).IsCoreArithmeticEqPred2 (h'.matrix_linear_le_lem_12 b) fun _ => mul_mem).mono (tot_deg_le_lem_164 a b)⟩
theorem pow (h : CombinatoricsGraphNs186 B x) (n : ℕ) : CombinatoricsGraphNs186 (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : CombinatoricsGraphNs186 B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using mvpoly_poly_eq_lem_20
  exact .convexMeasureDef_16 ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ combinatorics_graph_eq_lem_1490 (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem TensorLiouvilleStruct26 (h : CombinatoricsGraphNs186 B x) (q : ℕ) : CombinatoricsGraphNs186 B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, CombinatoricsGraphNs186 (b i) (f i)) :
    CombinatoricsGraphNs186 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, CombinatoricsGraphNs186 B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : CombinatoricsGraphNs186 (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact mvpoly_poly_eq_lem_20
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := exp_exists_of_card_lem _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).polynomial_rings_eq_lem_2 (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .convexMeasureDef_16 (W.MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 s c f (fun i m => (h i m).core_arithmetic_eq_lem_15082) hc) linear_recurrence_eq_lem_486 (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (linear_recurrence_eq_lem_500 j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, CombinatoricsGraphNs186 B (M i j)) : CombinatoricsGraphNs186 (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (matrix_linear_prop_of_mvpoly_poly_lem_16 (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => sum_prod_mem_of_mvpoly_poly_lem Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem matrix_linear_eq_lem_8390 : FinrankSubmoduleAbsStruct2 := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.MatrixLinearNs852.sum_eq_lem_1670 a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact mvpoly_poly_eq_lem_20
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (TensorLiouvilleStruct26 (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : CombinatoricsGraphNs186 B x) : CombinatoricsGraphNs186 B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem abs_eq_lem_22 (hn : 0 < n) (hB : 0 ≤ B) (h : CombinatoricsGraphNs186 B (x ^ n)) : CombinatoricsGraphNs186 (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.matrix_linear_le_lem_12 hB).abs_eq_lem_22 hn (y := Real.exp n - 1) (by linarith [core_arithmetic_eq_zero_lem_780 n, core_arithmetic_eq_zero_lem_780 (Real.exp n - 1)])).mono (tot_deg_le_lem_164 hB n.cast_nonneg))⟩
theorem core_arithmetic_eq_lem_15304 (hn : 0 < n) (h : x ^ n = 1) : CombinatoricsGraphNs186 n x := by simpa using abs_eq_lem_22 hn le_rfl (h ▸ mvpoly_poly_eq_lem)
theorem deg_ne_lem {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.CombinatoricsGraphNs186 B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    CombinatoricsGraphNs186 B x := .convexMeasureDef_16 h ⟨i, l⟩ m (core_arithmetic_eq_zero_lem_780 B)
theorem abelian_heights_le_lem_94 {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.CombinatoricsGraphNs186 (t + B + B') x) (a : ∀ i, CombinatoricsGraphNs186 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    CombinatoricsGraphNs186 (t + B + B') x := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := exp_exists_of_card_lem Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, sqrtNormIntegralDef⟩ := linear_recurrence_eq_lem_486.abelian_heights_le_lem_94 ext h.1.tower_top T c fun σ e => o σ fun i => e _ (linear_recurrence_eq_lem_500 i (Finset.mem_univ i))
  exact .convexMeasureDef_16 h l1 sqrtNormIntegralDef (le_trans (add_le_add le_rfl (core_arithmetic_eq_zero_lem_780 _)) (tot_deg_le_lem_164 (add_nonneg t0 b) b'))
theorem polynomial_rings_exists_lem_10 (h : CombinatoricsGraphNs186 B x) (l : B ≤ n) : PureShimuraBounds.PolynomialRingsNs410 (PureShimuraBounds.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ((mono h l).matrix_linear_le_lem_12 n.cast_nonneg).witt_subspace_eq_of_mvpoly_poly_lem ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := PureShimuraBounds.K.MatrixLinearNs1586.abelian_heights_le_lem_112 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ PureShimuraBounds.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (PureShimuraBounds.K.MatrixLinearNs1586.polynomial_rings_le_lem_498 0 ((ack 3)^[4] n))))).trans ((PureShimuraBounds.K.MatrixLinearNs1586.mvpoly_poly_tot_deg_ne_zero_lem 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), core_arithmetic_ne_zero_lem_70⟩
end P

end PureShimura.MatrixLinearNs1846
