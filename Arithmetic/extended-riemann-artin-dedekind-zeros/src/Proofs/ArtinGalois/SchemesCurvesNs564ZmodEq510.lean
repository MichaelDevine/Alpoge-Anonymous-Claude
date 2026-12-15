module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

theorem zmod_eq_lem_510 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  unfold SchemesCurvesNs564.tensor_liouville_le_lem_2 zmodDef_370
  change ((((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  unfold AnalyticZeroFree.Field.core_arithmetic_iff_lem_206
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem artin_galois_le_lem_170 (E : SchemesCurvesNs564 L) (r : ℕ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    r ≤ ⌈E.Z ^ 5⌉₊ - 2 * E.υ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_10894 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := E.exp_eventually_lem_18.1.2.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (by nlinarith)) h_le_hyp_10894
  have h_step_hyp_29356 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_log_le_hyp_570 : (1 : ℝ) ≤ Real.log (E.P : ℝ) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (by norm_num) h_step_hyp_29356
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : ((E.P : ℝ)) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.prop_fld_170
  have diff_on_diff_exists_lem_8 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.log E.sc.lo := by
    have := Real.log_le_log (pow_pos h_lt_hyp_200 _) mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_pow, Real.log_mul h_lt_hyp_200.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at this
    push_cast at this
    linarith
  have hsq : Real.sqrt E.Z ≤ E.Z := by
    have s0 := Real.sqrt_nonneg E.Z
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ E.Z by linarith)
    nlinarith
  have hlo : Real.log E.sc.lo ≤ E.Z := le_trans E.log_sqrt_le_fld_2 hsq
  have h_mem_hyp_920 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
    by_contra hc
    push Not at hc
    have h_le_hyp_9998 : (1 : ℝ) ≤ E.υ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h_le_hyp_9998) (sub_nonneg.2 h_log_le_hyp_570)]
  have h_le_hyp_14548 : E.Z ≤ E.Z ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < E.Z by linarith) 2]
  have h_le_hyp_11548 : 3 * E.Z ^ 3 ≤ E.Z ^ 5 := by
    have h2 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    calc 3 * E.Z ^ 3 = E.Z ^ 3 * 3 := by ring
      _ ≤ E.Z ^ 3 * E.Z ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E.Z ^ 5 := by ring
  have hsum : (r : ℝ) + 2 * E.υ ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := by
    have := Nat.le_ceil (E.Z ^ 5)
    nlinarith
  have h_step_hyp_25618 : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast hsum
  omega

theorem card_le_lem_772 (κ : ℕ) (E : SchemesCurvesNs564 L) (h : E.ConvexMeasureSitesNs2 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  obtain ⟨hc, hZT, -⟩ := h
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have h_mem_hyp_2884 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_10894 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := E.exp_eventually_lem_18.1.2.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_mem_hyp_3552 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_hyp_10894
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := by nlinarith
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    unfold SchemesCurvesNs564.Υ
    push_cast
    exact this
  have h_step_hyp_57772 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : E.sc.lo ≤ E.sc.lo ^ 2 := by nlinarith
    have h_le_hyp_11730 : 1 ≤ (E.Υ : ℝ) := by linarith
    have : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.core_arithmetic_le_lem_6742) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have h_sqrt_le_hyp_14 : 0 < E.Z ^ κ := pow_pos (by linarith) _
  have h_step_hyp_60502 : E.sc.T ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
    have : E.g.β⁻¹ * (E.g.β * E.sc.T) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_mem_hyp_2884 (le_trans h_mem_hyp_3552 h_step_hyp_57772) (by nlinarith) (by linarith [inv_pos.2 h_ne_zero_hyp_1696])
    rwa [← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1696.ne', one_mul] at this
  have h_lt_hyp_836 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h_lt_hyp_836 (by positivity)]
  have h_step_hyp_47176 : E.Z ^ (κ + 2) = E.Z ^ κ * E.Z * E.Z := by ring
  have : (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z ^ (κ + 2) := by
    rw [h_step_hyp_47176]
    have h32 : (32 : ℝ) * E.Z ^ κ ≤ E.Z * E.Z ^ κ := mul_le_mul_of_nonneg_right (by linarith) h_sqrt_le_hyp_14.le
    calc (Fintype.card E.w.D : ℝ) * (32 * E.Z ^ κ) ≤ E.Z * (32 * E.Z ^ κ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ E.Z * (E.Z * E.Z ^ κ) := mul_le_mul_of_nonneg_left h32 (by linarith)
      _ = E.Z ^ κ * E.Z * E.Z := by ring
  linarith

theorem artin_galois_eq_lem_5964 {ι D Δ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype Δ] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, Γ i → Δ) (hf : ∀ i, CoreArithmeticNs118 (f i)) :
    CoreArithmeticNs118 (fun (a : ∀ i, D → Γ i) (i : ι) (j : D) => f i (a i j)) := by
  classical
  intro c
  let e : {a : ∀ i, D → Γ i // (fun i j => f i (a i j)) = c} ≃ ∀ i (j : D), {g : Γ i // f i g = c i j} :=
    { toFun := fun a i j => ⟨a.1 i j, congrFun (congrFun a.2 i) j⟩
      invFun := fun b => ⟨fun i j => (b i j).1, funext fun i => funext fun j => (b i j).2⟩
      left_inv := fun a => Subtype.ext rfl
      right_inv := fun b => funext fun i => funext fun j => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_pi, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => hf i (c i j)

def IsZmodZmodLtPred8 (m q : ℕ) (x : ZMod q) (v : ZMod m) : ZMod m :=
  if x.val < m * (q / m) then ((x.val : ℕ) : ZMod m) else v

theorem artin_galois_lt_lem_936 {m Q y b : ℕ} (hy : y < m * Q) (hb : b < m) : m * (y / m) + b < m * Q := by
  have h1 : y / m < Q := Nat.div_lt_of_lt_mul hy
  have h2 : m * (y / m + 1) ≤ m * Q := Nat.mul_le_mul_left m h1
  rw [Nat.mul_succ] at h2
  omega

theorem zmod_eq_lem_1030 (m q M : ℕ) [NeZero m] [NeZero q] [NeZero M] :
    CoreArithmeticNs118 (fun p : ZMod q × (ZMod m × ZMod M) => (IsZmodZmodLtPred8 m q p.1 p.2.1, p.2.2)) := by
  classical
  rintro ⟨a, b⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : m * (q / m) ≤ q := Nat.mul_div_le q m
  have ha : a.val < m := ZMod.val_lt a
  let e : {p : ZMod q × (ZMod m × ZMod M) // (IsZmodZmodLtPred8 m q p.1 p.2.1, p.2.2) = (a, b)} ≃ ZMod q :=
    { toFun := fun p => if p.1.1.val < m * (q / m) then ((m * (p.1.1.val / m) + p.1.2.1.val : ℕ) : ZMod q) else p.1.1
      invFun := fun y => if hy : y.val < m * (q / m) then
          ⟨(((m * (y.val / m) + a.val : ℕ) : ZMod q), (((y.val : ℕ) : ZMod m), b)), by
            have hlt := artin_galois_lt_lem_936 hy ha
            have zmodDef_48 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
            simp only [IsZmodZmodLtPred8, zmodDef_48, hlt, ite_true, Prod.mk.injEq, and_true]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]⟩
        else ⟨(y, (a, b)), by simp [IsZmodZmodLtPred8, hy]⟩
      left_inv := by
        rintro ⟨⟨x, v, b'⟩, hp⟩
        simp only [Prod.mk.injEq] at hp
        obtain ⟨hR, rfl⟩ := hp
        by_cases hx : x.val < m * (q / m)
        · have core_arithmetic_eq_lem_15176 : v.val < m := ZMod.val_lt v
          have hlt := artin_galois_lt_lem_936 hx core_arithmetic_eq_lem_15176
          have zmodDef_48 : ((m * (x.val / m) + v.val : ℕ) : ZMod q).val = m * (x.val / m) + v.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have log_height_le_lem_26 : (m * (x.val / m) + v.val) / m = x.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt core_arithmetic_eq_lem_15176, add_zero]
          have absDef_164 : (m * (x.val / m) + v.val) % m = v.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt core_arithmetic_eq_lem_15176]
          simp only [IsZmodZmodLtPred8, hx, ite_true] at hR
          simp only [hx, ite_true, zmodDef_48, hlt, dite_true, log_height_le_lem_26]
          apply Subtype.ext
          simp only [Prod.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (artin_galois_lt_lem_936 hx ha) hqm), ← hR,
              ZMod.val_natCast]
            exact Nat.div_add_mod x.val m
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, absDef_164]
        · simp only [IsZmodZmodLtPred8, hx, ite_false] at hR
          subst hR
          simp [hx]
      right_inv := by
        intro y
        by_cases hy : y.val < m * (q / m)
        · have hlt := artin_galois_lt_lem_936 hy ha
          have zmodDef_48 : ((m * (y.val / m) + a.val : ℕ) : ZMod q).val = m * (y.val / m) + a.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hqm)]
          have log_height_le_lem_26 : (m * (y.val / m) + a.val) / m = y.val / m := by
            rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
          simp only [hy, dite_true, zmodDef_48, hlt, ite_true, log_height_le_lem_26]
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.div_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt y)]
        · simp [hy] }
  rw [Nat.card_congr e, Nat.card_zmod]
  simp [Fintype.card_prod, ZMod.card]

theorem card_zmod_exists_lem_2 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (m N : ℕ) [NeZero m] [NeZero N] (hmN : m ∣ N) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 D (q i)) (hX : MatrixLinearNs1134 fun o i => X i o) :
    ∃ abelianHeightsDef_156 : ι → towerBound → convexMeasureDef_696 D N, MatrixLinearNs1134 (fun o i => abelianHeightsDef_156 i o) ∧
      ∀ i, card_abs_prod_le_lem (fun o => ∃ j, (((abelianHeightsDef_156 i o j).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
        Fintype.card D * m / q i := by
  classical
  obtain ⟨M, rfl⟩ := hmN
  have : NeZero M := ⟨fun h => NeZero.ne (m * M) (by rw [h, mul_zero])⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nonempty (ι → D → ZMod m × ZMod M) := ⟨fun _ _ => (0, 0)⟩
  obtain ⟨V, hV, hind⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ι → D → ZMod m × ZMod M) hX.1
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) V) := convex_measure_iff_lem_102.2 ⟨hX, hV, hind.symm⟩
  let e : (∀ i, convexMeasureDef_696 D (q i)) × (ι → D → ZMod m × ZMod M) ≃ ∀ i, D → ZMod (q i) × (ZMod m × ZMod M) :=
    { toFun := fun p i j => (p.1 i j, p.2 i j)
      invFun := fun b => (fun i j => (b i j).1, fun i j => (b i j).2)
      left_inv := fun p => rfl
      right_inv := fun b => rfl }
  have val_fld_4958 : MatrixLinearNs1134 (fun o => e (mvpoly_poly_eq_lem_28 (fun o i => X i o) V o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 e
  have polynomial_rings_le_lem_644 := val_fld_4958.comp (artin_galois_eq_lem_5964 (D := D)
    (fun i (p : ZMod (q i) × (ZMod m × ZMod M)) => (IsZmodZmodLtPred8 m (q i) p.1 p.2.1, p.2.2))
    (fun i => zmod_eq_lem_1030 m (q i) M))
  let mvpoly_poly_eq_lem_1066 : (ι → D → ZMod m × ZMod M) ≃ (ι × D → ZMod m) × (ι × D → ZMod M) :=
    { toFun := fun y => (fun k => (y k.1 k.2).1, fun k => (y k.1 k.2).2)
      invFun := fun z i j => (z.1 (i, j), z.2 (i, j))
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have h_lt_hyp_20 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 polynomial_rings_le_lem_644 mvpoly_poly_eq_lem_1066
  obtain ⟨hR, h_step_hyp_13192⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (D := ι × D) (k := m) (M := M)
    (fun o k => IsZmodZmodLtPred8 m (q k.1) (X k.1 o k.2) (V o k.1 k.2).1) (fun o k => (V o k.1 k.2).2) h_lt_hyp_20
  refine ⟨fun i o j => (((IsZmodZmodLtPred8 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
    ZMod (m * M)), CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hR (Equiv.curry ι D (ZMod (m * M))), fun i => ?_⟩
  have h_ideal_mem_hyp_54 : 0 < q i := Nat.pos_of_ne_zero (NeZero.ne (q i))
  have hsub : card_abs_prod_le_lem (fun o => ∃ j, (((((IsZmodZmodLtPred8 m (q i) (X i o j) (V o i j).1).val + m * (V o i j).2.val : ℕ) :
      ZMod (m * M)).val : ℕ) : ZMod m) ≠ (((X i o j).val : ℕ) : ZMod m)) ≤
      card_abs_prod_le_lem (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    obtain ⟨j, hj⟩ := ho
    refine ⟨j, le_of_not_gt fun hlt => hj ?_⟩
    rw [h_step_hyp_13192 o (i, j)]
    simp only [IsZmodZmodLtPred8, hlt, ite_true]
  have hunion : card_abs_prod_le_lem (fun o => ∃ j, m * (q i / m) ≤ (X i o j).val) ≤
      ∑ j : D, card_abs_prod_le_lem (fun o => m * (q i / m) ≤ (X i o j).val) := by
    unfold PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem
    have h_closed_hyp_32 : {ω : towerBound | ∃ j, m * (q i / m) ≤ (X i ω j).val} = ⋃ j, {ω : towerBound | m * (q i / m) ≤ (X i ω j).val} := by
      ext ω
      simp
    rw [h_closed_hyp_32]
    exact measureReal_iUnion_fintype_le _
  have h_step_hyp_38152 : MatrixLinearNs1134 (X i) := (convex_measure_iff_lem_316.1 hX).1 i
  have matrix_linear_le_lem_796 : ∀ j : D, card_abs_prod_le_lem (fun o => m * (q i / m) ≤ (X i o j).val) ≤ (m : ℝ) / q i := by
    intro j
    have h_step_hyp_25760 := h_step_hyp_38152.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : D => ZMod (q i)) j)
      (fun z => ⟨fun _ => z, rfl⟩))
    have hj : card_abs_prod_le_lem (fun o => m * (q i / m) ≤ (X i o j).val) =
        ComplexAnalyticNs196.card_abs_prod_le_lem (fun z : ZMod (q i) => m * (q i / m) ≤ z.val) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_step_hyp_25760 (fun z : ZMod (q i) => m * (q i / m) ≤ z.val)
    rw [hj]
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤
        (Finset.Ico (m * (q i / m)) (q i)).card := by
      apply Finset.card_le_card_of_injOn ZMod.val
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hz, ZMod.val_lt z⟩
      · exact (ZMod.val_injective _).injOn
    rw [Nat.card_Ico] at hc
    have h1 := Nat.mod_add_div (q i) m
    have h2 := Nat.mod_lt (q i) hm
    have h3 : (Finset.univ.filter fun z : ZMod (q i) => m * (q i / m) ≤ z.val).card ≤ m := by omega
    convert (Nat.cast_le (α := ℝ)).2 h3 using 3
    ext z
    simp
  calc _ ≤ _ := hsub
    _ ≤ _ := hunion
    _ ≤ ∑ _j : D, (m : ℝ) / q i := Finset.sum_le_sum fun j _ => matrix_linear_le_lem_796 j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem disjoint_exists_lem_62 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q q' : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) → E.IsArtinGaloisPropPred54 X →
      E.IsArtinGaloisPropPred54 W →
      ∃ (abelianHeightsDef_156 : ι → towerBound → convexMeasureDef_696 E.w.D (artinGaloisDef_1584 E 2)) (D : ι → towerBound → convexMeasureDef_696 E.w.D (artinGaloisDef_1584 E 3))
        (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
        E.IsArtinGaloisPropPred54 abelianHeightsDef_156 ∧ (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) ∧
        E.IsArtinGaloisPropPred54 D ∧ MatrixLinearNs1134 (fun ω => ((fun i => abelianHeightsDef_156 i ω), (fun i => D i ω))) ∧
        MatrixLinearNs1134 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        MatrixLinearNs1134 (fun ω => ((fun i => abelianHeightsDef_156 i ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
        PlacedTensorLiouville.MatrixLinearNs370.Indep (fun ω => ((fun i => abelianHeightsDef_156 i ω), (fun i => W i ω))) (fun ω i => D i ω) := by
  intro κ
  refine ⟨κ + 2, fun E hE ι _ _ r q q' _ _ X W _ hr hq hX hW => ?_⟩
  have h_prod_le_hyp_18 : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ artinGaloisDef_1584 E 2 := pow_dvd_pow _ (artin_galois_le_lem_170 E r hr)
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have h_lt_hyp_598 : 0 < E.Υ ^ 2 := by
    show 0 < (E.P ^ E.υ) ^ 2
    exact pow_pos (pow_pos hP0 _) 2
  obtain ⟨abelianHeightsDef_156, h_step_hyp_25070, h_le_hyp_8424⟩ := card_zmod_exists_lem_2 (E.P ^ r) (artinGaloisDef_1584 E 2) hdvd q X hX
  obtain ⟨IsCoreArithmeticLePred400, hI1⟩ := h_step_hyp_25070.1
  obtain ⟨polynomialRingsDef_1182, hI2⟩ := hW.1
  have h_step_hyp_18170 : DependsOn (fun ω => ((fun i => abelianHeightsDef_156 i ω), (fun i => W i ω))) ((IsCoreArithmeticLePred400 ∪ polynomialRingsDef_1182 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    fun x y h => Prod.ext (hI1 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hn))))
      (hI2 fun n hn => h n (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hn))))
  have h_mem_hyp_2866 : DependsOn (fun ω i => abelianHeightsDef_156 i ω) ((IsCoreArithmeticLePred400 ∪ polynomialRingsDef_1182 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    fun x y h => congrArg Prod.fst (h_step_hyp_18170 h)
  obtain ⟨prop_fld_668, J, hIJ, h_le_hyp_12488, h_step_hyp_53638⟩ :=
    PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 ((ι → convexMeasureDef_696 E.w.D (artinGaloisDef_1584 E 3)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) (IsCoreArithmeticLePred400 ∪ polynomialRingsDef_1182)
  have h_step_hyp_8666 : DependsOn prop_fld_668 (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_53638
  have h_le_hyp_4568 : DependsOn (fun ω i => (prop_fld_668 ω).1 i) (J : Set CombinatoricsGraphNs16) := fun x y h => congrArg Prod.fst (h_step_hyp_8666 h)
  have h_step_hyp_2318 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => (prop_fld_668 ω).1 i) (fun ω i => (prop_fld_668 ω).2 i)) := h_le_hyp_12488
  have h_step_hyp_36800 : MatrixLinearNs1134 (fun ω i => (prop_fld_668 ω).1 i) := (convex_measure_iff_lem_102.1 h_step_hyp_2318).1
  refine ⟨abelianHeightsDef_156, fun i ω => (prop_fld_668 ω).1 i, fun i ω => (prop_fld_668 ω).2 i, h_step_hyp_25070, fun i => ?_, h_step_hyp_36800,
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_25070, h_step_hyp_36800, convex_measure_prop_of_disjoint_lem_2 h_mem_hyp_2866 h_le_hyp_4568 hIJ⟩, h_step_hyp_2318,
    convex_measure_iff_lem_102.2 ⟨h_step_hyp_25070, h_step_hyp_2318, convex_measure_prop_of_disjoint_lem_2 h_mem_hyp_2866 h_step_hyp_8666 hIJ⟩, convex_measure_prop_of_disjoint_lem_2 h_step_hyp_18170 h_le_hyp_4568 hIJ⟩
  have hsub : card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) ≤
      card_abs_prod_le_lem (fun o => ∃ j, (((abelianHeightsDef_156 i o j).val : ℕ) : ZMod (E.P ^ r)) ≠ (((X i o j).val : ℕ) : ZMod (E.P ^ r))) := by
    refine measureReal_mono fun o ho => ?_
    simp only [Set.mem_ofPred_eq] at ho ⊢
    by_contra hn
    push Not at hn
    exact ho (funext fun j => by rw [zmod_eq_lem_510, zmod_eq_lem_510]; exact hn j)
  have h_ideal_mem_hyp_54 : (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast hq i
  have h_mem_hyp_2086 : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
  have h_lt_hyp_836 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_lt_hyp_598
  have log_height_le_lem_26 : (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ h_mem_hyp_2086 h_lt_hyp_836]
    push_cast
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h_ideal_mem_hyp_54 core_arithmetic_exists_lem_828]
  calc _ ≤ _ := hsub
    _ ≤ _ := h_le_hyp_8424 i
    _ ≤ _ := log_height_le_lem_26
    _ ≤ _ := card_le_lem_772 κ E hE

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
