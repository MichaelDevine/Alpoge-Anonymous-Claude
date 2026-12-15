module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2752
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogCardNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem abs_zmod_le_lem_2 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (o : towerBound) : 0 ≤ core_arithmetic_iff_lem_206 X o ∧ core_arithmetic_iff_lem_206 X o < q := by
  unfold core_arithmetic_iff_lem_206
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem combinatorics_graph_mem_of_abs_lem_4 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (core_arithmetic_eq_lem_15176 : |v| ≤ 3 * H) (o : towerBound) :
    coreArithmeticDef_2752 H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨abelianHeightsDef_526, r1⟩ := abs_zmod_le_lem_2 (artinGaloisDef_50 H 0) o
  obtain ⟨a0, a1⟩ := abs_zmod_le_lem_2 (artinGaloisDef_50 N' 1) o
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := abs_zmod_le_lem_2 (artinGaloisDef_50 N' 2) o
  have h_ne_zero_hyp_280 : (0 : ℤ) ≤ H := by positivity
  have hY : |core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 2) o - core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have h_step_hyp_30728 : |v * (core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 2) o - core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul core_arithmetic_eq_lem_15176 hY (abs_nonneg _) (by positivity)
  have h_analytic_hyp_18 : (H : ℤ) * core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le h_ne_zero_hyp_280
  have h_le_hyp_4334 : 0 ≤ (H : ℤ) * core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o := mul_nonneg h_ne_zero_hyp_280 a0
  obtain ⟨l1, sqrtNormIntegralDef⟩ := abs_le.mp h_step_hyp_30728
  rw [Finset.mem_Icc]
  unfold coreArithmeticDef_2752 coreArithmeticDef_852 coreArithmeticDef_2252
  push_cast
  constructor <;> nlinarith

theorem card_le_lem_1092 {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def injZmodDef (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem inj_lt_lem_6 {p n c : ℕ} [NeZero p] : Function.Injective (injZmodDef p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have core_arithmetic_eq_lem_15176 : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [injZmodDef] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (core_arithmetic_eq_lem_15176 _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (core_arithmetic_eq_lem_15176 _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [injZmodDef] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem card_eq_lem_316 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : coreArithmeticDef_112 H N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (coreArithmeticDef_112 H N') fun m => ConvexMeasureTypeclass.size m]
  unfold coreArithmeticDef_112
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [val_iff_lem_8] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [val_iff_lem_8] at this), Finset.prod_singleton]
  have e0 : ConvexMeasureTypeclass.size (val_iff_lem_8 H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : ConvexMeasureTypeclass.size (val_iff_lem_8 N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : ConvexMeasureTypeclass.size (val_iff_lem_8 N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem combinatorics_graph_eq_lem_926 (H N' : ℕ) (v : ℤ) : Loc (coreArithmeticDef_2752 H N' v) := by
  have h0 : Loc (artinGaloisDef_50 H 0) := ⟨_, zmod_le_lem_72 H 0⟩
  have h1 : Loc (artinGaloisDef_50 N' 1) := ⟨_, zmod_le_lem_72 N' 1⟩
  have h2 : Loc (artinGaloisDef_50 N' 2) := ⟨_, zmod_le_lem_72 N' 2⟩
  exact ConvexMeasureNs72.convex_measure_eq_lem_6678 h0 (ConvexMeasureNs72.convex_measure_eq_lem_6678 h1 h2 Prod.mk)
    (fun r matrix_linear_eq_lem_2192 => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((matrix_linear_eq_lem_2192.1.val : ℕ) : ℤ)) + v * (((matrix_linear_eq_lem_2192.2.val : ℕ) : ℤ) - ((matrix_linear_eq_lem_2192.1.val : ℕ) : ℤ)))

theorem combinatorics_graph_le_of_zmod_lem_6 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : towerBound → ℤ} (IsConvexMeasureExistsPred82 : Loc Z)
    (h_le_hyp_12500 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : towerBound → ZMod (p ^ (n + 1))} {R : towerBound → Fin c} (h_le_hyp_1800 : Loc (mvpoly_poly_eq_lem_28 E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (h_step_hyp_15398 : 0 ≤ τ) (h_exists_hyp_268 : (card_abs_prod_le_lem fun o => Z o ≠ injZmodDef p n c (E o, R o)) ≤ τ) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E R)) ≤ 2 * artinGaloisDef_72 τ (2 * Real.log (H * N') + 2) := by
  have h_eq_hyp_7248 : towerBound := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E h_eq_hyp_7248, R h_eq_hyp_7248)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have diff_on_diff_exists_lem_8 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := log_le_lem_746 (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine combinatorics_graph_le_of_log_card_lem_2 W IsConvexMeasureExistsPred82 h_le_hyp_1800 (injZmodDef p n c) (Function.invFun (injZmodDef p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ h_le_hyp_12500 (fun _ => Finset.mem_univ _) h_step_hyp_15398
    h_exists_hyp_268 ?_ (diff_on_diff_exists_lem_8 _ (card_le_lem_1092 hM)) (diff_on_diff_exists_lem_8 _ ?_)
  · refine (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h1 h2 => h1 ?_).trans h_exists_hyp_268
    rw [h2]
    exact (Function.leftInverse_invFun inj_lt_lem_6 (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end AnalyticZeroFree
