module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs682Lift
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2036
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_202 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]

theorem artin_galois_eq_lem_8790 (E : SchemesCurvesNs564 L) {q q' : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (X' : towerBound → convexMeasureDef_696 E.w.D q') (o : towerBound)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.artinGaloisDef_1058 1 X o = E.w.artinGaloisDef_1058 1 X' o := by
  simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, h]

theorem artin_galois_eq_lem_10150 (E : SchemesCurvesNs564 L) (r : ℕ) {q q' : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (X' : towerBound → convexMeasureDef_696 E.w.D q')
    (o : towerBound) (h : ∀ j, (X o j).val = (X' o j).val) : E.tensor_liouville_le_lem_2 r X o = E.tensor_liouville_le_lem_2 r X' o := by
  funext j
  rw [artin_galois_eq_lem_202, artin_galois_eq_lem_202, h]

theorem artin_galois_prop_lem_566 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : towerBound → convexMeasureDef_696 E.w.D N) (H : towerBound → convexMeasureDef_696 E.w.D K) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let coreArithmeticDef_2922 : convexMeasureDef_696 E.w.D N →+ convexMeasureDef_696 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_hyp_16 : Function.Surjective coreArithmeticDef_2922 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : convexMeasureDef_696 E.w.D N × convexMeasureDef_696 E.w.D K →+ convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D K :=
    coreArithmeticDef_2922.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_mem_hyp_16 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.tensor_liouville_le_lem_2 r Y o j = ZMod.cast (Y o j)
  rw [artin_galois_eq_lem_202, ZMod.cast_eq_val, Int.cast_natCast]

theorem artin_galois_le_lem_1934 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.artinGaloisDef_740 r = E.top := by
  simp only [SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem artin_galois_prop_lem_1558 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : towerBound → convexMeasureDef_696 E.w.D N) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y H)) :
    MatrixLinearNs1134 (E.zmodDef_134 r Y H E.top) := by
  have hp := artin_galois_prop_lem_566 E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.artinGaloisDef_740 r = N' →
      MatrixLinearNs1134 (fun o (j : E.w.D) => ((((E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r Y) H hp).1
  exact key E.top (artin_galois_le_lem_1934 E hr)

theorem artin_galois_eq_lem_506 (E : SchemesCurvesNs564 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : towerBound → convexMeasureDef_696 E.w.D N) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r Y H E.top) o = E.tensor_liouville_le_lem_2 r Y o := by
  funext j
  have htop := artin_galois_le_lem_1934 E hr
  have hlt : (E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.tensor_liouville_le_lem_2 r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.tensor_liouville_le_lem_2 r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.artinGaloisDef_740 r := Nat.mul_le_mul_left _ h2
  rw [artin_galois_eq_lem_202]
  simp only [SchemesCurvesNs564.zmodDef_134]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def core_arithmetic_eq_lem_224 (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem core_arithmetic_eq_of_zmod_lem_98 {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (core_arithmetic_eq_lem_224 Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem inj_eq_lem_64 {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (core_arithmetic_eq_lem_224 Ω M) := by
  intro x y h
  have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
  rw [core_arithmetic_eq_of_zmod_lem_98, core_arithmetic_eq_of_zmod_lem_98] at core_arithmetic_eq_lem_15176
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have h_step_hyp_61992 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at core_arithmetic_eq_lem_15176
    exact Nat.eq_of_mul_eq_mul_left h_step_hyp_61992 (Nat.add_left_cancel core_arithmetic_eq_lem_15176)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def artinGaloisDef_1398 (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    convexMeasureDef_696 D Ω × convexMeasureDef_696 D M ≃ convexMeasureDef_696 D (Ω * M) :=
  Equiv.ofBijective (fun x j => core_arithmetic_eq_lem_224 Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => inj_eq_lem_64 (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem artin_galois_eq_lem_4086 (E : SchemesCurvesNs564 L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : towerBound → convexMeasureDef_696 E.w.D Ω) (V : towerBound → convexMeasureDef_696 E.w.D M) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r (ArtinGaloisNs682.lift X V) o = E.tensor_liouville_le_lem_2 r X o := by
  funext j
  have core_arithmetic_eq_lem_15176 : (ArtinGaloisNs682.lift X V o j).val = (X o j).val + Ω * (V o j).val := core_arithmetic_eq_of_zmod_lem_98 (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [artin_galois_eq_lem_202, artin_galois_eq_lem_202, core_arithmetic_eq_lem_15176, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem artin_galois_prop_lem_2236 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 7) {m N : ℕ} (val_fld_4070 : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : ConvexMeasureNs1540 E.w E.sc m N := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  refine ⟨hY, ?_⟩
  have h_eq_hyp_4996 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742 : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_eq_hyp_4996
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [SchemesCurvesNs564.top, Nat.cast_pow, Real.log_pow]
  have h_log_le_hyp_632 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast val_fld_4070) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.prop_fld_1142]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ val_fld_588 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left h_log_le_hyp_632 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_card_le_hyp_24) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem artin_galois_le_lem_1034 (E : SchemesCurvesNs564 L) {j : ℕ} (hj : j + 2 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem artin_galois_le_lem_2464 {Z : ℝ} (IsConvexMeasureExistsPred82 : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; exact IsConvexMeasureExistsPred82
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2036

end
