module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodLe68
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodStruct22

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem sum_exists_lem_180 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem sum_exists_lem_126 (s : Finset ℕ) (A : ℕ → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, card_abs_prod_le_lem (A k) := by
  unfold card_abs_prod_le_lem
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem convex_measure_le_lem_2560 (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem log_sum_ne_zero_lem {j : ℕ} (hj : j < L.N) : ∃ g : convexMeasureDef_312,
    (∀ k < L.n, convex_measure_eq_lem_1760 g (L.X k) = mvpolyPolyDef_12 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω)) ∧
      convex_measure_eq_lem_1760 g L.Z = L.MatrixLinearNs332 j := by
  let V' : towerBound → L.IsAnalyticCompactExpExistsPred × L.ZmodStruct22 := fun ω =>
    ((fun k : Fin L.n => mvpolyPolyDef_12 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω) ω), L.MatrixLinearNs332 j ω)
  have hV := L.core_arithmetic_lt_lem_300
  have hV' : MatrixLinearNs1134 V' := by
    obtain ⟨hE, -, hi⟩ := convex_measure_iff_lem_102.mp (L.core_arithmetic_eq_lem_14986 hj)
    have := (Indep.wittSubspaceDef_454 hE hi fun r : L.ZmodStruct8 => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.ZmodStruct22))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : towerBound → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω

theorem core_arithmetic_dvd_lem_176 : (L.s : ℤ) = (L.coreArithmeticDef_62 : ℤ) * (L.q₀ : ℤ) := by
  have := L.artin_galois_le_lem_2964
  simp only [s, coreArithmeticDef_62]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem convex_measure_eq_lem_3698 {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.coreArithmeticDef_62 : ℤ) ^ k := by
  rw [L.core_arithmetic_dvd_lem_176, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem convex_measure_le_lem_438 : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.CoreArithmeticNs2002 : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.artin_galois_le_lem_2964; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, CoreArithmeticNs2002]
  rw [he, pow_add]
  push_cast
  ring

theorem convex_measure_eq_zero_of_disjoint_lem {j : ℕ} {g : convexMeasureDef_312} (hg : (∀ k < L.n, convex_measure_eq_lem_1760 g (L.X k) = mvpolyPolyDef_12 (L.X k) (L.V j k)) ∧ convex_measure_eq_lem_1760 g L.Z = L.MatrixLinearNs332 j)
    (ω : towerBound) (hω : ∀ k ∈ Finset.range L.n, core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) (L.V j k)) ω = core_arithmetic_iff_lem_206 (L.X k) ω + L.V j k ω) :
    convex_measure_eq_lem_1760 g (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω / (L.q₀ : ℤ) ^ L.n) ω = core_arithmetic_iff_lem_206 (L.IsArtinGaloisLtPred22 j) ω := by
  have polynomial_rings_eq_lem_1442 : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.coreArithmeticDef_62 : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : core_arithmetic_iff_lem_206 (L.X k) (g.1.symm ω) = core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) (L.V j k)) ω := by
      simp only [core_arithmetic_iff_lem_206]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.convex_measure_eq_lem_3698 (Finset.mem_range.mp hk).le]
    ring
  have IsConvexMeasureExistsPred82 : core_arithmetic_iff_lem_206 L.Z (g.1.symm ω) = core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [core_arithmetic_iff_lem_206]
    rw [← h1]
    rfl
  show L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * core_arithmetic_iff_lem_206 L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, IsConvexMeasureExistsPred82]
    have hs := L.convex_measure_eq_lem_3698 (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) ω with h_eq_hyp_5796
  have h_lt_hyp_1064 : (0 : ℤ) < (L.CoreArithmeticNs2002 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.CoreArithmeticNs2002)
  have lhs : L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω)) % (L.CoreArithmeticNs2002 : ℤ) := by
    rw [L.sum_mem_lem_1586, hsum, L.convex_measure_le_lem_438, convex_measure_le_lem_2560 _ (pow_pos polynomial_rings_eq_lem_1442 _) h_lt_hyp_1064,
      Int.add_mul_ediv_left _ _ (pow_pos polynomial_rings_eq_lem_1442 _).ne']
  have hW : L.coreArithmeticDef_1170 (L.MatrixLinearNs312 ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold coreArithmeticDef_1170
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * core_arithmetic_iff_lem_206 (L.X i) ω) L.n
  have rhs : core_arithmetic_iff_lem_206 (L.IsArtinGaloisLtPred22 j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω)) % (L.CoreArithmeticNs2002 : ℤ) := by
    show (((L.IsArtinGaloisLtPred22 j ω).val : ℕ) : ℤ) = _
    rw [show L.IsArtinGaloisLtPred22 j ω = ((L.coreArithmeticDef_1170 (L.MatrixLinearNs312 ω) + L.ρ * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω + (L.coreArithmeticDef_62 : ℤ) ^ L.n * core_arithmetic_iff_lem_206 (L.MatrixLinearNs332 j) ω : ℤ) :
      ZMod L.CoreArithmeticNs2002) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem convex_measure_ne_lem_136 {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) (L.V j k)) ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨h_step_hyp_11428, -, hi⟩ := convex_measure_iff_lem_102.mp L.core_arithmetic_eq_lem_4326
  have hU : MatrixLinearNs1134 (L.X k) := (convex_measure_iff_lem_316.mp h_step_hyp_11428).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [CoreArithmeticNs3552, Prod.mk.injEq] at this
    simp only [V, core_arithmetic_iff_lem_206, this.1]
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have h_mem_hyp_2086 : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := zmod_le_lem_68 (L.CoreArithmeticNs286 j) ω
    have h0 : (0 : ℝ) ≤ (core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg h_mem_hyp_2086.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg h_mem_hyp_2086.le _)
  refine (convex_measure_ne_lem_50 hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.artin_galois_le_lem_2964; omega)
  have h3 := L.prop_fld_2184
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos h_mem_hyp_2086 _) (by push_cast; exact pow_pos h_mem_hyp_2086 _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega)

theorem convex_measure_ne_lem_126 {j : ℕ} (hj : j < L.N) {g : convexMeasureDef_312}
    (hg : (∀ k < L.n, convex_measure_eq_lem_1760 g (L.X k) = mvpolyPolyDef_12 (L.X k) (L.V j k)) ∧ convex_measure_eq_lem_1760 g L.Z = L.MatrixLinearNs332 j) :
    card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ core_arithmetic_iff_lem_206 (L.IsArtinGaloisLtPred22 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ core_arithmetic_iff_lem_206 (L.IsArtinGaloisLtPred22 j) ω) ≤
      card_abs_prod_le_lem (fun ω => ∃ k ∈ Finset.range L.n, core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) (L.V j k)) ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + L.V j k ω) := by
    refine sum_exists_lem_180 fun ω coeff_ne_zero_of_val_lem => ?_
    by_contra hno
    push_neg at hno
    exact coeff_ne_zero_of_val_lem (L.convex_measure_eq_zero_of_disjoint_lem hg ω hno)
  refine h1.trans ((sum_exists_lem_126 _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) (L.V j k)) ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.convex_measure_ne_lem_136 hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem disjoint_exists_lem_14 : ∃ (g : ℕ → convexMeasureDef_312) (Y : ℕ → towerBound → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, convex_measure_eq_lem_1760 (g j) (L.X k) =
        mvpolyPolyDef_12 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 (L.CoreArithmeticNs286 j) ω)) ∧ convex_measure_eq_lem_1760 (g j) L.Z = L.MatrixLinearNs332 j) ∧
      MatrixLinearNs1134 (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 (g j) (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ core_arithmetic_iff_lem_206 (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : convexMeasureDef_312, j < L.N →
      (∀ k < L.n, convex_measure_eq_lem_1760 g (L.X k) = mvpolyPolyDef_12 (L.X k) (L.V j k)) ∧ convex_measure_eq_lem_1760 g L.Z = L.MatrixLinearNs332 j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.log_sum_ne_zero_lem hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.IsArtinGaloisLtPred22, fun j hj => hg j hj, L.core_arithmetic_eq_lem_20486, fun j hj => L.convex_measure_ne_lem_126 hj (hg j hj)⟩

end CoreArithmeticNs884
end AnalyticZeroFree
