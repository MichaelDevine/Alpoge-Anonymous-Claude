module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumLeLog

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem core_arithmetic_prop_lem_3102 {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : towerBound → ZMod q} (hL : MatrixLinearNs1134 L)
    {c : towerBound → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : towerBound → Fin v'}
    (h_step_hyp_37832 : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : MatrixLinearNs1134 (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have core_arithmetic_eq_lem_15176 : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, core_arithmetic_eq_lem_15176 x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h_eq_hyp_8490 : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [h_eq_hyp_8490, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact h_step_hyp_37832 ω
  rw [heq]
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hL _

theorem zmod_eq_lem_738 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : towerBound → ZMod q} (hL : MatrixLinearNs1134 L) {c : towerBound → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : towerBound → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : towerBound → ZMod m, MatrixLinearNs1134 E ∧ Indep E V ∧
      ConvexMeasureNs634 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (core_arithmetic_iff_lem_206 L) ∧
      ConvexMeasureNs634 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (core_arithmetic_iff_lem_206 c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : towerBound → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with h_step_hyp_40824
  have h_step_hyp_35150 : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [h_step_hyp_40824, ZMod.val_natCast]
  obtain ⟨h_step_hyp_53230, -, hind⟩ := convex_measure_iff_lem_102.mp (core_arithmetic_prop_lem_3102 hq' hL (c := X₀) h_step_hyp_35150 (Rx := V) hV)
  obtain ⟨E, Q, h_le_hyp_1350, h_step_hyp_63288, hpr⟩ := supp_abs_exists_lem (q := Ω) (m := m) hm h_step_hyp_53230 hind
  have h_step_hyp_57612 : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.mp h_le_hyp_1350).1
  have h_lt_hyp_2190 : Indep E V := h_step_hyp_63288.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, core_arithmetic_iff_lem_206 X₀ ω = core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← h_step_hyp_35150 ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, h_step_hyp_57612, h_lt_hyp_2190, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.wittSubspaceDef_454 h_step_hyp_57612 h_lt_hyp_2190 fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (prime_zmod_le_lem_10 (B := fun ω => core_arithmetic_iff_lem_206 X₀ ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem ?_) hpr
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.wittSubspaceDef_454 h_step_hyp_57612 h_lt_hyp_2190 fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (prime_zmod_le_lem_10 (B := fun ω => core_arithmetic_iff_lem_206 X₀ ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem ?_) hpr
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_8 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) (CoreArithmeticNs684 : w.ConvexMeasureNs1206 sc qc a) {L : towerBound → ZMod q} (hL : MatrixLinearNs1134 L)
    {c : towerBound → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (h_step_hyp_61992 : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (CoreArithmeticNs684.Y c ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have h_le_hyp_13692 := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 := sc.tot_deg_le_lem_36
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_3706 := sc.prop_fld_2020
  have hΛ := sc.prop_fld_1558
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_5808 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ val_fld_2864] at h_ideal_eq_hyp_18
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
    exact h_le_hyp_3706.trans (pow_le_one₀ (div_nonneg he0.le val_fld_2864.le) h1)
  set X := sc.G / sc.e with h_step_hyp_53260
  have h_eq_hyp_8668 : 1 / sc.e ≤ X := div_le_div_of_nonneg_right val_fld_2938 he0.le
  have hGX : sc.G ≤ X := by rw [h_step_hyp_53260, le_div_iff₀ he0]; nlinarith
  have h_step_hyp_45116 : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have h_le_hyp_5144 : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul h_step_hyp_47444 h_step_hyp_45116 val_fld_2864.le (by linarith)
      _ = X := by rw [h_step_hyp_53260]; ring
  have h_eq_hyp_2772 : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_le_hyp_286 : sc.T ≤ X := h_step_hyp_47444.trans hGX
  have h_le_hyp_6328 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul h_le_hyp_286 h_eq_hyp_8668 (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have h_step_hyp_30444 : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have h_step_hyp_21692 : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : towerBound → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, h_step_hyp_21692 ω⟩ with h_step_hyp_56340
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have h_step_hyp_29060 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have h_le_hyp_6386 : MatrixLinearNs1134 V := by
    have h_step_hyp_35150 : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (convex_measure_iff_lem_102.mp (core_arithmetic_prop_lem_3102 hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) h_step_hyp_35150 (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have h_step_hyp_14296 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have val_fld_5230 : H V ≤ sc.T := by
    rw [MatrixLinearNs1134.H h_le_hyp_6386, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) h_step_hyp_14296
      _ ≤ sc.T := J.log_le_fld_12
  have h_step_hyp_48664 : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : MatrixLinearNs1134 c :=
    (convex_measure_iff_lem_102.mp (core_arithmetic_prop_lem_3102 hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, h_step_hyp_48664 ω⟩) fun _ => rfl)).1
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L ω).val / Ω) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V :=
    convex_measure_eq_lem_5488 (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [h_step_hyp_47076]
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V with h_step_hyp_33128
  refine le_trans (convex_measure_eq_lem_4816 F (CoreArithmeticNs684.Y c) (J.Y L) hr) ?_
  show dist (CoreArithmeticNs684.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := artin_galois_prop_lem_1498 w h_step_hyp_29060 hN1 he0 (by linarith) (by rw [Real.sq_sqrt val_fld_2864.le]; exact val_fld_5230)
  rw [Real.sq_sqrt val_fld_2864.le] at hF
  have hF0 : F.integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_step_hyp_29060)).1
  set δ := sc.e / 10 with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have h_le_hyp_668 : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', h_step_hyp_28072, h_step_hyp_22968⟩ := CoreArithmeticNs684.approx c hcu
  obtain ⟨B', h_step_hyp_24652, h_nat_deg_le_hyp_14⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, h_step_hyp_11320, -⟩ := log_le_lem_1408 w h_step_hyp_28072 hF0 hF prop_fld_1244 hδ1 val_fld_2938 h_le_hyp_668 rfl rfl
  obtain ⟨v₂, hv₂, h_step_hyp_9580, -⟩ := log_le_lem_1408 w h_step_hyp_24652 hF0 hF prop_fld_1244 hδ1 val_fld_2938 h_le_hyp_668 rfl rfl
  have hx₁ : w.ConvexMeasureNs14 (CoreArithmeticNs684.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (CoreArithmeticNs684.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (CoreArithmeticNs684.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (CoreArithmeticNs684.Y c) + dist F F) := add_le_add h_step_hyp_11320 (convex_measure_eq_lem_7224 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.ConvexMeasureNs14 (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add h_step_hyp_9580 (convex_measure_eq_lem_7224 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with h_step_hyp_43226
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with h_step_hyp_26958
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [h_step_hyp_26958, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have h_mem_hyp_232 : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have MatrixLinearNs328 : sc.ω.ConvexMeasureNs2124 sc.e _ := CoreArithmeticNs684.names c hcu
  have M2 : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names L hL
  have LinearRecurrenceNs110 := w.convex_measure_le_lem_4176 (CoreArithmeticNs684.approx c hcu) hF prop_fld_1244 hSA h_mem_hyp_232 hK0 sc.ω
  have MatrixLinearNs2616 := w.convex_measure_le_lem_4176 (J.approx L hL) hF prop_fld_1244 hSA h_mem_hyp_232 hK0 sc.ω
  have hfin := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω MatrixLinearNs328 M2) LinearRecurrenceNs110) MatrixLinearNs2616
  replace hfin : sc.ω.ConvexMeasureNs2124 (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.primeDef_126 P (CoreArithmeticNs684.Y c ⊞₂ F)) (w.A.primeDef_126 P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P h_step_hyp_36616 hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_eq_hyp_7688 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have h_ne_zero_hyp_572 : (0 : ℝ) < Ω := by linarith
    have h_le_hyp_2224 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ h_ne_zero_hyp_572, h_eq_hyp_7688]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have h_step_hyp_29382 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [h_eq_hyp_7688]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left h_ne_zero_hyp_572.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, h_step_hyp_57612, h_lt_hyp_2190, h_step_hyp_1130, h_step_hyp_17194⟩ := zmod_eq_lem_738 hq hqc hL hc hV ((P : ℕ) ^ sc.n) h_step_hyp_29382
    have d1 := h1 _ ⟨h_step_hyp_17194.1, h_step_hyp_17194.2.trans h_le_hyp_2224⟩
    have d2 := h2 _ ⟨h_step_hyp_1130.1, h_step_hyp_1130.2.trans h_le_hyp_2224⟩
    have h_step_hyp_12482 : w.A.primeDef_126 P F = IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V := convex_measure_eq_lem_3152 P h_step_hyp_29060
    have h_step_hyp_50286 := (w.convex_measure_eq_of_prime_zmod_lem_16 CoreArithmeticNs684.convex_measure_eq_lem_2594 CoreArithmeticNs684.le_one P h_step_hyp_29060 h_step_hyp_57612 h_lt_hyp_2190
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.convex_measure_eq_of_prime_zmod_lem_16 J.convex_measure_eq_lem_2594 J.le_one P h_step_hyp_29060 h_step_hyp_57612 h_lt_hyp_2190
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (convex_measure_eq_lem_7224 (w.A.primeDef_126 P (CoreArithmeticNs684.Y c)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)
      (w.cone_2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V))
    have matrix_linear_le_lem_2088 := (convex_measure_eq_lem_7224 (w.cone_2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) (w.A.primeDef_126 P (J.Y L)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V))
    rw [dist_self] at t1 matrix_linear_le_lem_2088
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.primeDef_126 P (CoreArithmeticNs684.Y c) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)
      ((w.cone_2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)
      ((w.cone_2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)
      (w.A.primeDef_126 P (J.Y L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V)
    have t2 : dist ((w.cone_2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) ((w.cone_2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) V) = 0 := by rw [h_step_hyp_50286, dist_self]
    have hmid : dist (w.A.primeDef_126 P (CoreArithmeticNs684.Y c) ⊞₂ w.A.primeDef_126 P F) (w.A.primeDef_126 P (J.Y L) ⊞₂ w.A.primeDef_126 P F) ≤
        2 * sc.e := by
      rw [h_step_hyp_12482]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.primeDef_126 P (CoreArithmeticNs684.Y c ⊞₂ F)) (w.A.primeDef_126 P (CoreArithmeticNs684.Y c) ⊞₂ w.A.primeDef_126 P F)
      (w.A.primeDef_126 P (J.Y L) ⊞₂ w.A.primeDef_126 P F) (w.A.primeDef_126 P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt val_fld_2864.le
  have h_le_hyp_15132 : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have h_le_hyp_13986 : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h_eq_hyp_8668 2
  have h_le_hyp_11772 : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [h_step_hyp_59250, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [h_step_hyp_43226]; ring
  have polynomial_rings_eq_lem_5864 : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [h_step_hyp_43226]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_le_hyp_3184 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine convex_measure_le_lem_4372 h_eq_hyp_2772 ?_ hΛ
    rw [h_step_hyp_26958, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [h_step_hyp_43226]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have h_le_hyp_5172 : S₁ ≤ 15 * X ^ 2 := by linarith
  have h_le_hyp_1592 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with h_step_hyp_11308
  have h_mem_hyp_3072 : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with h_step_hyp_52958
  have h_le_hyp_6014 : 0 < K' := by positivity
  have h_step_hyp_28576 : √(8 * S' * K') = sc.e / 10 := by
    rw [h_step_hyp_52958, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h_le_hyp_10616 : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have h_log_hyp_282 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ prop_fld_1244]; linarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg h_log_hyp_282
  have h_le_hyp_11534 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [h_step_hyp_59250, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_5172 (by norm_num)) (diff_on_diff_exists_lem_8.trans h_le_hyp_11534) h_log_le_hyp_998 (by positivity)
    have h_eq_hyp_32 : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_le_hyp_2420 : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [h_step_hyp_59250, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [h_step_hyp_11308]; ring
  have h_le_hyp_15370 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine convex_measure_le_lem_4372 h_eq_hyp_2772 ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [h_step_hyp_11308]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [h_step_hyp_52958, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [h_step_hyp_11308]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.sqrt_le_of_card_lem hx₁ hx₂ prop_fld_1244 h_le_hyp_10616 h_le_hyp_10616 h_le_hyp_6014 sc.ω hfin (by linarith)
  rw [h_step_hyp_28576] at hdist
  linarith

end AnalyticZeroFree
