module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs
public import Proofs.MatrixLinear.FieldMatrixLinearEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_lt_lem_90 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem zmod_eq_lem_550 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (Y : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [artin_galois_eq_lem_6138]
  exact Int.cast_natCast _

theorem artin_galois_le_lem_3332 (k : ℕ) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_le_hyp_10282 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_mem_hyp_1064 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) h_mem_hyp_1064)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_le_hyp_10282 k)

theorem artin_galois_eq_lem_6660 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) := by
  have h_step_hyp_28710 : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem_2]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2
  have h_prod_dvd_hyp_2 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom h_prod_dvd_hyp_2 (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let coreArithmeticDef_2922 : convexMeasureDef_696 E.w.D (E.P ^ e) →+ convexMeasureDef_696 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_hyp_16 : Function.Surjective coreArithmeticDef_2922 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let linear_recurrence_eq_lem_96 : ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have core_arithmetic_eq_zero_lem_46 : Function.Surjective linear_recurrence_eq_lem_96 := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [linear_recurrence_eq_lem_96]⟩
  have h0 := MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46)
  let ψ : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := MatrixLinearNs1134.comp h0 (convex_measure_eq_lem_4216 (Equiv.ofBijective ψ hψ))
  let f2 : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (coreArithmeticDef_2922.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := h_mem_hyp_16 y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := MatrixLinearNs1134.comp h1 (convex_measure_prop_of_surj_lem_8 f2 hf2)
  let φ : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        sum_lt_lem_90 hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := MatrixLinearNs1134.comp h2 (convex_measure_eq_lem_4216 (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [zmod_eq_lem_550, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg h_prod_dvd_hyp_2, ZMod.cast_eq_val]
  ring

theorem artin_galois_eq_lem_6984 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    MatrixLinearNs1134 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
  let f : ((convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 f hf)
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := ArtinGaloisNs2036.artin_galois_prop_lem_566 E r hdvd _ H' h_step_hyp_18170
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      MatrixLinearNs1134 (fun o (j : E.w.D) => ((((E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' core_arithmetic_eq_of_has_deriv_lem_2])

theorem artin_galois_ne_lem_160 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (e : ℕ) (W : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)), MatrixLinearNs1134 W →
    card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 W o ≠ E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 W U) o + (-1) * E.w.artinGaloisDef_1058 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_11730 (by norm_num))
  have h_le_hyp_14684 : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.artinGaloisDef_1058 1 W o ≠ E.w.artinGaloisDef_1058 1 (E.mvpoly_poly_deriv_exists_lem_52 W U) o + (-1) * E.w.artinGaloisDef_1058 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have core_arithmetic_eq_lem_15176 : ∀ j, (E.mvpoly_poly_deriv_exists_lem_52 W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, core_arithmetic_eq_lem_15176, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 himp).trans ?_
  refine (AnalyticZeroFree.Field.MatrixLinearNs2174.sum_exists_lem_184 _ _).trans ?_
  have hj : ∀ j, card_abs_prod_le_lem (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have h_eq_hyp_2492 : MatrixLinearNs1134 (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := MatrixLinearNs1134.comp hW (convex_measure_prop_of_surj_lem_8 _ hs)
      convert this using 1
      funext o
      rfl
    have := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_eq_hyp_2492 (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.exp_eventually_lem_18.1
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) hcR
  have h_step_hyp_6868 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_hyp_55652
  have polynomial_rings_eq_lem_496 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_hyp_10894
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simp only [SchemesCurvesNs564.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.core_arithmetic_le_lem_6742
    have deriv_coeff_nat_deg_le_lem_6 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have IsConvexMeasureExistsPred82 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_lt_hyp_1216 : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_lt_hyp_2004 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_hyp_11730
  have h_eq_hyp_4880 : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [h_le_hyp_14684]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [h_eq_hyp_4880]
  have h_mem_hyp_1430 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_mem_hyp_2592 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_eq_hyp_8288 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ polynomial_rings_eq_lem_496.le
    rwa [inv_mul_cancel₀ polynomial_rings_eq_lem_496.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) h_mem_hyp_2592
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_8288 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.ConvexMeasureNs1894

end
