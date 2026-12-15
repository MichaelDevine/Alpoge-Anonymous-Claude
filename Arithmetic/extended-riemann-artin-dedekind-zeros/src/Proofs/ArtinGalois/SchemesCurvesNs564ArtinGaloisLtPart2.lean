module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart5
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ZmodEq510
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart14
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074
namespace ArtinGaloisNs2762

theorem artin_galois_lt_of_zmod_lem_4 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem artin_galois_eq_of_zmod_lem_22 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (artin_galois_lt_of_zmod_lem_4 hN x y), ZMod.val_cast_of_lt (artin_galois_lt_of_zmod_lem_4 hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem artin_galois_prop_of_matrix_det_lem_6 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {h_step_hyp_62858 : ι → ℕ} [∀ i, NeZero (h_step_hyp_62858 i)] (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ h_step_hyp_62858 i) (hG : G.det = 1)
    (h : MatrixLinearNs1134 (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.IsArtinGaloisPropPred54 (matrixDef_102 E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) →+ (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let MatrixLinearNs556 : (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) →+ (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have h_measurable_hyp_90 : Function.Surjective MatrixLinearNs556 := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have matrix_linear_le_lem_796 : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, matrix_linear_le_lem_796, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (MatrixLinearNs556.comp ρ).prodMap (AddMonoidHom.id (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := h_measurable_hyp_90 y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)
  let φ : (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) → (ι → convexMeasureDef_696 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have h_eq_hyp_890 : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => artin_galois_eq_of_zmod_lem_22 (ArtinGaloisNs2036.artin_galois_le_lem_1934 E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_eq_hyp_890, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, ArtinGaloisNs2036.artin_galois_le_lem_1934 E hr]
  have h2 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h1 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.ofBijective φ hφ))
  show MatrixLinearNs1134 (fun o i => matrixDef_102 E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.matrixDef_884 G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [SchemesCurvesNs564.matrixDef_884, Finset.sum_apply, Pi.smul_apply, ArtinGaloisNs2036.artin_galois_eq_lem_202, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [matrixDef_102, hres]
  rfl

theorem artin_galois_eq_of_matrix_lem_28 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {h_step_hyp_62858 : ι → ℕ}
    [∀ i, NeZero (h_step_hyp_62858 i)] (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ h_step_hyp_62858 i) (i : ι) : E.tensor_liouville_le_lem_2 r (matrixDef_102 E G r D H i) = E.matrixDef_884 G r D i := by
  have h := artin_galois_eq_of_matrix_lem_102 E G r D D H hr hD hD i
  have e : matrixDef_486 E G (matrixDef_102 E G r D H) (fun l => computable_eq_lem_108 (D l) (D l)) = matrixDef_102 E G r D H := by
    funext i' ω j
    simp [matrixDef_486, computable_eq_lem_108]
  rwa [e] at h

theorem artin_galois_prop_of_matrix_card_lem_4 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' h_step_hyp_62858 : ι → ℕ} (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i))
    (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (D i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r D i ω) ≤ E.sc.τ / 8 := by
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have hτ : 0 ≤ E.sc.τ := by
    have := (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_le_lem_3616 _).trans (hW i)
    linarith
  have hsub : card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r D i ω) ≤
      card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) +
        card_abs_prod_le_lem (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.tensor_liouville_le_lem_2 r (D j) ω ≠ E.tensor_liouville_le_lem_2 r (X j) ω) := by
    refine PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hB hC hA => hA ?_
    have hB' : E.tensor_liouville_le_lem_2 r (W i) ω = E.matrixDef_884 G r X i ω := not_not.mp hB
    rw [hB']
    unfold SchemesCurvesNs564.matrixDef_884
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra coeff_ne_zero_of_val_lem
    exact hC ⟨j, Finset.mem_univ j, fun h => coeff_ne_zero_of_val_lem (by rw [h])⟩
  have hsum := AnalyticZeroFree.sum_exists_lem_126 (Finset.univ : Finset ι)
    (fun j ω => E.tensor_liouville_le_lem_2 r (D j) ω ≠ E.tensor_liouville_le_lem_2 r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (D j) ω ≠ E.tensor_liouville_le_lem_2 r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos h_diff_hyp _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem artin_galois_le_lem_832 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x x' y y' : X) :
    tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 x' y' + dist x x' * norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem x' * dist y y' := by
  have h1 := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_le_lem_486 x x' y 0
  have h2 := PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_le_lem_486 y y' x' 0
  simp only [PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_zero_lem_128] at h1 h2
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_500 y x', PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_500 y' x'] at h2
  have e1 : dist y 0 = norm_integral_eq_of_measurable_lem y := rfl
  have e2 : dist x' 0 = norm_integral_eq_of_measurable_lem x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem artin_galois_prop_lem_1626 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (h : E.IsArtinGaloisPropPred54 X) (i : ν) : MatrixLinearNs1134 (X i) :=
  PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h (f := fun x : (∀ j, convexMeasureDef_696 E.w.D (q j)) => x i)
    (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun j => convexMeasureDef_696 E.w.D (q j)) i) (Function.surjective_eval i))

theorem matrix_det_le_lem_2 : ∃ c₀ : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : ConvexMeasureNs884 L) (c : ι → ConvexMeasureNs884 L)
    (h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (h_step_hyp_62858 i)] (D D' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
    (H H' : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) →
    MatrixLinearNs1134 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    MatrixLinearNs1134 (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H))) =
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D')) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c h_step_hyp_62858 _ D D' H H' hFs hFc diff_det_eq_of_matrix_lem_6 hr log_height_le_lem_26 hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.conj hU hU'
  have hD' : D' = fun i => convex_measure_eq_lem_1760 g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have h_lt_hyp_1960 : H' = fun i => convex_measure_eq_lem_1760 g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' h_lt_hyp_1960
  have h_eq_hyp_2196 : E.IsArtinGaloisPropPred54 D := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.computable_eq_lem_10 hU
  have h_le_hyp_7098 : E.IsArtinGaloisPropPred54 (matrixDef_102 E G r D H) := artin_galois_prop_of_matrix_det_lem_6 E G r D H hr log_height_le_lem_26 diff_det_eq_of_matrix_lem_6 hU
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 m a q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.matrix_linear_exists_lem_470 s (h_step_hyp_62858 i) (convex_measure_eq_lem_1760 g (D i)) = g • E.ℛ.matrix_linear_exists_lem_470 s (h_step_hyp_62858 i) (D i) := fun i =>
    ((E.ℛ.eqv (core_arithmetic_prop_of_prime_lem_8 (hFs i)) (hFs i).2.2.2.2) g (D i) (artin_galois_prop_lem_1626 E D h_eq_hyp_2196 i)).symm
  have hc : ∀ i, E.ℛ.matrix_linear_exists_lem_470 (c i) E.top (convex_measure_eq_lem_1760 g (matrixDef_102 E G r D H i)) = g • E.ℛ.matrix_linear_exists_lem_470 (c i) E.top (matrixDef_102 E G r D H i) :=
    fun i => ((E.ℛ.eqv (core_arithmetic_prop_of_prime_lem_8 (hFc i)) (hFc i).2.2.2.2) g (matrixDef_102 E G r D H i)
      (artin_galois_prop_lem_1626 E (matrixDef_102 E G r D H) h_le_hyp_7098 i)).symm
  have hl : matrixDef_102 E G r (fun i => convex_measure_eq_lem_1760 g (D i)) (fun i => convex_measure_eq_lem_1760 g (H i)) = fun i => convex_measure_eq_lem_1760 g (matrixDef_102 E G r D H i) := rfl
  have e1 : E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 (fun i => convex_measure_eq_lem_1760 g (D i)) = g • E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D := by
    unfold SchemesCurvesNs564.artinGaloisDef_332
    rw [PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
    exact congrArg _ (funext hs)
  have e2 : E.artinGaloisDef_332 c (fun _ => E.top) (fun i => convex_measure_eq_lem_1760 g (matrixDef_102 E G r D H i)) =
      g • E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H) := by
    unfold SchemesCurvesNs564.artinGaloisDef_332
    rw [PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S, ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3466]

theorem card_le_lem_752 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X → norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := card_le_lem_878 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.convex_measure_eq_lem_1674 _).2]
  exact h E hE m a q X hcard hF (artin_galois_prop_lem_1626 E X hX)

theorem convex_measure_nonempty_lem_12 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (h_step_hyp_62858 i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D₀ : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H₀ : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) → E.IsArtinGaloisPropPred54 X → MatrixLinearNs1134 (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
        MatrixLinearNs1134 (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (D i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := disjoint_exists_lem_62 (L := L) κ
  obtain ⟨c₂, hS⟩ := coreArithmeticDef_60 (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q h_step_hyp_62858 _ _ X D₀ H₀ hcard hr hq log_height_le_lem_26 hX _ => ?_⟩
  obtain ⟨abelianHeightsDef_156, -, -, h_step_hyp_32374, h_step_hyp_48690, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have artin_galois_eq_lem_3870 := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.prop_fld_1142]) hr
  have has_deriv_eq_lem_62 : E.P ^ r ∣ artinGaloisDef_1584 E 2 := artin_galois_eq_lem_3870.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (h_step_hyp_62858 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (log_height_le_lem_26 i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (h_step_hyp_62858 i / E.P ^ r) = h_step_hyp_62858 i := fun i => Nat.mul_div_cancel' (log_height_le_lem_26 i)
  obtain ⟨W, hW, h_step_hyp_26658⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_1820 (fun i => abelianHeightsDef_156 i)
    (fun i => (artin_galois_prop_lem_1626 E abelianHeightsDef_156 h_step_hyp_32374 i).1)
    ((∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i / E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)))
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => abelianHeightsDef_156 i o) W) := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.mpr ⟨h_step_hyp_32374, hW, h_step_hyp_26658⟩
  let ρ : (ι → convexMeasureDef_696 E.w.D (artinGaloisDef_1584 E 2)) →+ (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i / E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp hP (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)
  let φ : (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × ((∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i / E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) →
      (∀ i, convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (h_step_hyp_62858 i)), p.2.2)
  have h_eq_hyp_890 : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => artin_galois_eq_of_zmod_lem_22 (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, h_step_hyp_62858 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (h_step_hyp_62858 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨h_eq_hyp_890, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp h1 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => abelianHeightsDef_156 i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.tensor_liouville_le_lem_2 r (fun ω => (φ (f ((fun i => abelianHeightsDef_156 i ω), W ω))).1 i) ω = E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 i) ω := by
    intro ω
    funext j
    rw [ArtinGaloisNs2036.artin_galois_eq_lem_202, ArtinGaloisNs2036.artin_galois_eq_lem_202]
    have hlt := artin_galois_lt_of_zmod_lem_4 (hN i) (ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) (abelianHeightsDef_156 i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom has_deriv_eq_lem_62 (ZMod (E.P ^ r)) (abelianHeightsDef_156 i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (h_step_hyp_62858 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (fun ω => (φ (f ((fun i => abelianHeightsDef_156 i ω), W ω))).1 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω)
      = card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (abelianHeightsDef_156 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := h_step_hyp_48690 i

theorem convex_measure_prop_lem_1070 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.SchemesCurvesNs40 m r q) : E.SchemesCurvesNs40 m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_le_hyp_814) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end ArtinGaloisNs2762
end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
