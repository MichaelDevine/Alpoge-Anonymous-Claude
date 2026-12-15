module
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2
import Proofs.MatrixLinear.MatrixLinearNs2756CoeffSumMem
import Proofs.CombinatoricsGraph.MatrixLinearNs626MatrixLinearNs972
import Proofs.CombinatoricsGraph.MatrixLinearNs626CombinatoricsGraph564
import Proofs.CombinatoricsGraph.MatrixLinearNs626CombinatoricsGraphEq

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

theorem tensorLiouvilleDef_92 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (h_step_hyp_31594 : ℝ), E.Nonempty ∧
      h_step_hyp_31594 ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_step_hyp_31594) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin r,
            PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (ArtinGaloisNs2082 r : ℝ) * artinGaloisDef_1432 + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, val_fld_5594, hQ⟩ := sum_le_lem_1564
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : ArtinGaloisNs2082 0 = 0 := by
        unfold ArtinGaloisNs2082
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have h_le_hyp_12952 : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have h_le_hyp_4374 : 1 ≤ C0 ^ r := one_le_pow₀ val_fld_5594
  have h_le_hyp_1598 : 0 ≤ C0 ^ r := zero_le_one.trans h_le_hyp_4374
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h_le_hyp_14408 : 1 ≤ P := h_le_hyp_4374.trans hP1
  set R : ℝ := 15 * d * P with hR
  have h_lt_hyp_346 : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have h_le_hyp_15132 : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := matrix_linear_le_lem_732 r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (MatrixLinearNs626.sum_lt_lem_142 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, h_le_hyp_15132, h_le_hyp_4374, core_arithmetic_eq_lem_3242]
  obtain ⟨E, h_nat_deg_ne_zero_hyp_8, h_le_hyp_1350, h_step_hyp_30526⟩ := MatrixLinearNs626.log_sqrt_card_le_lem_2 hκ h_lt_hyp_346 (fun l => hσ 2 l)
  rw [← hd] at h_le_hyp_1350 h_step_hyp_30526
  have h_le_hyp_2662 : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg h_lt_hyp_346.le (by nlinarith only [core_arithmetic_eq_lem_3242, h_le_hyp_1598])
  refine ⟨E, R * (8 * d * C0 ^ r), h_nat_deg_ne_zero_hyp_8, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := h_le_hyp_1350 y hy
    have h_step_hyp_53176 : ∀ x : Fin (r + 1) → ℝ, 0 ≤ CoreArithmeticNs2378 r x := fun x => by
      rw [← sum_eq_lem_290 r 0 x]; positivity
    have hk : CoreArithmeticNs2378 r (fun l => (y k l : ℝ)) ≤ MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) := by
      unfold MatrixLinearNs626.MatrixLinearNs972
      exact Finset.single_le_sum (f := fun k => CoreArithmeticNs2378 r (fun l => (y k l : ℝ)))
        (fun k _ => h_step_hyp_53176 _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have h_dvd_hyp_98 : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [core_arithmetic_eq_lem_3242, h_le_hyp_4374]
    have h_eq_hyp_32 : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [h_dvd_hyp_98]
    have h_step_hyp_48100 : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) h_le_hyp_1598
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := h_step_hyp_48100
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left h_eq_hyp_32 (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg h_le_hyp_2662)
  intro N _
  haveI : Nonempty E := h_nat_deg_ne_zero_hyp_8.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have val_fld_4070 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h_step_hyp_14068 : R ≠ 0 := h_lt_hyp_346.ne'
  have h_le_hyp_11796 : 0 < (N : ℝ) * R := mul_pos (by linarith) h_lt_hyp_346
  have h1 := MatrixLinearNs626.log_prop_of_card_sum_lem (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => zmodDef_386 (N := N) ω.1.1 ω.2) h_le_hyp_11796
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (zmodDef_386 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (zmodDef_386 (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [zmodDef_386, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have h_step_hyp_55370 : MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (zmodDef_386 (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * MatrixLinearNs626.MatrixLinearNs972 r κ (y + u) := by
      rw [hT, MatrixLinearNs626.combinatorics_graph_eq_lem_2318]
    obtain ⟨X, hX2, hXe⟩ := MatrixLinearNs626.combinatorics_graph_le_lem_2640 r κ y u
    have hy0 := MatrixLinearNs626.combinatorics_graph_exists_lem_362 r κ y
    have hu0 := MatrixLinearNs626.combinatorics_graph_exists_lem_362 r κ u
    have hyb : MatrixLinearNs626.MatrixLinearNs972 r κ y < 8 * d * R ^ 2 := h_le_hyp_1350 _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have h_ne_zero_hyp_1684 : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1684.le
      have h_eq_hyp_8490 : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one h_ne_zero_hyp_1684]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, h_eq_hyp_8490]
    have abs_eq_lem_1206 : ∀ k, CoreArithmeticNs2378 r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs h_le_hyp_1598]
    have combinatoricsGraphDef_132 : MatrixLinearNs626.MatrixLinearNs972 r κ u ≤ P * d := by
      calc MatrixLinearNs626.MatrixLinearNs972 r κ u = ∑ k, CoreArithmeticNs2378 r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => abs_eq_lem_1206 k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_le_hyp_12952]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have h_eq_hyp_7050 : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h_le_hyp_14408]) h_le_hyp_14408
    have h_le_hyp_668 : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [h_le_hyp_14408])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left h_eq_hyp_7050 (sq_nonneg d), h0]
    have h_le_hyp_10400 : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ MatrixLinearNs626.MatrixLinearNs972 r κ y * MatrixLinearNs626.MatrixLinearNs972 r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le combinatoricsGraphDef_132 hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [core_arithmetic_eq_lem_3242])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have h_log_le_hyp_1170 : X ≤ R ^ 2 / 5 := by
      nlinarith only [h_le_hyp_10400, mul_le_mul_of_nonneg_left h_le_hyp_668 (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have h_eventually_hyp_30 : MatrixLinearNs626.MatrixLinearNs972 r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [h_le_hyp_14408]) (by linarith only [core_arithmetic_eq_lem_3242])
      nlinarith only [combinatoricsGraphDef_132, h_le_hyp_668, mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 h0, sq_nonneg R]
    have h_eq_hyp_1778 : 0 < 2 * R ^ 2 := by positivity
    rw [h_step_hyp_55370, hXe]
    rw [show (N : ℝ) ^ 2 * (MatrixLinearNs626.MatrixLinearNs972 r κ y + 2 * X + MatrixLinearNs626.MatrixLinearNs972 r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (MatrixLinearNs626.MatrixLinearNs972 r κ y + 2 * X + MatrixLinearNs626.MatrixLinearNs972 r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ h_eq_hyp_1778.ne', div_le_div_iff_of_pos_right h_eq_hyp_1778]
    linarith only [h_log_le_hyp_1170, h_eventually_hyp_30, sq_nonneg R]
  have h_card_hyp_162 : (0 : ℝ) < E.card := by exact_mod_cast h_nat_deg_ne_zero_hyp_8.card_pos
  have h_step_hyp_24332 : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have h_sum_zmod_hyp : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (zmodDef_386 (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have h_eq_hyp_5490 : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => MatrixLinearNs626.MatrixLinearNs972 r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := h_eq_hyp_5490
      _ = _ := by field_simp
  have h_sum_eq_hyp_28 : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have matrix_linear_exists_lem_288 : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have artin_galois_eq_lem_3870 := MatrixLinearNs626.sum_lt_lem_142 r v l
    have det_eq_lem_132 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos h_lt_hyp_346 artin_galois_eq_lem_3870) det_eq_lem_132
    have h1 := MatrixLinearNs626.log_le_lem_1128 hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos h_lt_hyp_346 artin_galois_eq_lem_3870).ne' det_eq_lem_132.ne', Real.log_mul h_step_hyp_14068 artin_galois_eq_lem_3870.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (ArtinGaloisNs2082 r : ℝ) * artinGaloisDef_1432) := by
    calc _ ≤ ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 v l) (h_sum_eq_hyp_28 l))
            (MatrixLinearNs626.abs_le_lem_52 v).le
      _ = (∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [log_sum_eq_lem_16 r 2]
          simp only [MatrixLinearNs626.card_abs_sum_le_lem_12]
          rw [← Finset.sum_mul, MatrixLinearNs626.sum_lt_lem_182]
          ring
  have h_le_hyp_10214 : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have det_eq_lem_132 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have artin_galois_eq_lem_3870 := MatrixLinearNs626.sum_lt_lem_142 r 2 l
      rw [Real.log_mul (mul_pos h_lt_hyp_346 artin_galois_eq_lem_3870).ne' det_eq_lem_132.ne', Real.log_mul h_step_hyp_14068 artin_galois_eq_lem_3870.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h_le_hyp_10214] at h_step_hyp_30526
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [PlacedTensorLiouville.ComplexAnalyticNs196.log_card_eq_lem_12 hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul h_card_hyp_162.ne' (pow_ne_zero _ (pow_ne_zero _ val_fld_4070)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h_step_hyp_43784 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have h_le_hyp_5262 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [h_le_hyp_12952]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left h_sum_zmod_hyp hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 h_le_hyp_5262
  have MatrixLinearNs2338 := mul_le_mul_of_nonneg_left h_step_hyp_30526 hr0
  rw [hc0] at A2
  linarith only [A1, A2, MatrixLinearNs2338, h_step_hyp_43784, hr0]

end ArtinDedekindLSeries.Filter
