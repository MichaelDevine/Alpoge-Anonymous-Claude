module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatorics_graph_lt_lem_484 {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem artin_galois_le_lem_766 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by norm_num)
  exact_mod_cast (hr.trans h_step_hyp_20874).trans (Nat.le_ceil _)

theorem zmod_eq_lem_1016 (E : SchemesCurvesNs564 L) (r : ℕ) (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (o : towerBound) : E.tensor_liouville_le_lem_2 r X o = X o :=
  zmod_eq_lem_198 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o)

theorem zmod_eq_lem_566 (E : SchemesCurvesNs564 L) (r : ℕ) {q'' : ℕ} (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
    (H : towerBound → convexMeasureDef_696 E.w.D q'') (N : ℕ) :
    E.zmodDef_134 r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [SchemesCurvesNs564.zmodDef_134, zmod_eq_lem_1016]

def IsZmodLePred (E : SchemesCurvesNs564 L) (r : ℕ) : convexMeasureDef_696 E.w.D (E.P ^ r) × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) → convexMeasureDef_696 E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem artin_galois_lt_of_zmod_lem (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.artinGaloisDef_740 r)) :
    a.val + E.P ^ r * b.val < E.top :=
  combinatorics_graph_lt_lem_484 E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem bij_prop_lem_60 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (IsZmodLePred E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [IsZmodLePred] at h1
      rw [ZMod.val_cast_of_lt (artin_galois_lt_of_zmod_lem E hr _ _), ZMod.val_cast_of_lt (artin_galois_lt_of_zmod_lem E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [convexMeasureDef_696, Nat.card_prod, Nat.card_fun, Nat.card_zmod, SchemesCurvesNs564.artinGaloisDef_740, SchemesCurvesNs564.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem artin_galois_prop_lem_770 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)}
    {H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)} (h : MatrixLinearNs1134 (fun ω => (Ê ω, H ω))) : MatrixLinearNs1134 (E.zmodDef_134 r Ê H E.top) := by
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.ofBijective _ (bij_prop_lem_60 E hr))
  rw [zmod_eq_lem_566]
  exact h1

theorem artin_galois_eq_lem_6274 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (o : towerBound) :
    E.w.artinGaloisDef_1058 1 (E.zmodDef_134 r Ê H E.top) o = E.w.artinGaloisDef_1058 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H o := by
  rw [zmod_eq_lem_566]
  show AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 _ _ = AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 _ _ + _ * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 _ _
  simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (artin_galois_lt_of_zmod_lem E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem artin_galois_ne_lem_148 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))
      (A : towerBound → convexMeasureDef_696 E.w.D E.top), E.ArtinGaloisNs1154 m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      MatrixLinearNs1134 (fun ω => (Ê ω, H ω)) → MatrixLinearNs1134 A →
      card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A ω ≠ E.w.artinGaloisDef_1058 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.core_arithmetic_le_lem_14 a E.top A) (E.core_arithmetic_le_lem_14 a E.top (E.zmodDef_134 r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A h_eq_hyp_5914 hr h_step_hyp_46206 hA hpr
  have h_norm_le_hyp_162 := artin_galois_le_lem_766 E hr
  have hX' := artin_galois_prop_lem_770 E h_norm_le_hyp_162 h_step_hyp_46206
  have ha : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have hq : ConvexMeasureNs1540 E.w E.sc m E.top := h_eq_hyp_5914.2.2.2.2
  have hc : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) hE.1
  have h_step_hyp_48690 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 A o ≠ E.w.artinGaloisDef_1058 1 (E.zmodDef_134 r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (B := fun o => E.w.artinGaloisDef_1058 1 A o ≠ E.w.artinGaloisDef_1058 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.artinGaloisDef_1058 1 H o) fun o => by rw [artin_galois_eq_lem_6274 E h_norm_le_hyp_162]]
    linarith [E.sc.core_arithmetic_lt_lem_244]
  have hd := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_2136 E.ℛ hc ha hq hq hA hX' h_step_hyp_48690
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hE.1))
  calc dist (E.core_arithmetic_le_lem_14 a E.top A) (E.core_arithmetic_le_lem_14 a E.top (E.zmodDef_134 r Ê H E.top))
      ≤ dist (E.ℛ.matrix_linear_exists_lem_470 a E.top A) (E.ℛ.matrix_linear_exists_lem_470 a E.top (E.zmodDef_134 r Ê H E.top)) := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem convex_measure_eq_lem_178 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L) (Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) (H₁ H₂ : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      E.ArtinGaloisNs1154 m a E.top → (r : ℝ) ≤ E.Z ^ 3 → MatrixLinearNs1134 (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      ConvexMeasureConeNs2 (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.core_arithmetic_le_lem_14 a E.top (E.zmodDef_134 r Ê H₁ E.top) ⊞₂ E.core_arithmetic_le_lem_14 a E.top (E.zmodDef_134 r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ h_eq_hyp_5914 hr hU g hg
  have h_norm_le_hyp_162 := artin_galois_le_lem_766 E hr
  have ha : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have hq : ConvexMeasureNs1540 E.w E.sc m E.top := h_eq_hyp_5914.2.2.2.2
  obtain ⟨h_step_hyp_59994, hH, hI⟩ := (convex_measure_iff_lem_102 (E := Ê) (E' := mvpoly_poly_eq_lem_28 H₁ H₂)).mp hU
  have h_step_hyp_46206 : ∀ {H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)}, IsConvexMeasureEqPred184 H (mvpoly_poly_eq_lem_28 H₁ H₂) → MatrixLinearNs1134 H →
      MatrixLinearNs1134 (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (convex_measure_iff_lem_102 (E := Ê)).mpr ⟨h_step_hyp_59994, hu, hI.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Ê) hf⟩
  have hX₁ := artin_galois_prop_lem_770 E h_norm_le_hyp_162 (h_step_hyp_46206 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 H₁ H₂) (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hH))
  have hX₂ := artin_galois_prop_lem_770 E h_norm_le_hyp_162 (h_step_hyp_46206 (CombinatoricsGraphNs104.inj_eq_lem_156 H₁ H₂) (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have core_arithmetic_eq_lem_15176 : ∀ {H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      convex_measure_eq_lem_1760 g (E.zmodDef_134 r Ê H E.top) = E.zmodDef_134 r Ê H E.top := by
    intro H h_lt_hyp_1960
    rw [zmod_eq_lem_566]
    funext ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply]
    rw [(hcomp ω).1, h_lt_hyp_1960 ω]
  have hf₁ := E.ℛ.fix (E.zmodDef_134 r Ê H₁ E.top) ha hq hX₁ g (core_arithmetic_eq_lem_15176 fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.zmodDef_134 r Ê H₂ E.top) ha hq hX₂ g (core_arithmetic_eq_lem_15176 fun ω => (hcomp ω).2.2)
  show g • (E.S.zmodZmodDef _ ⊞₂ E.S.zmodZmodDef _) = E.S.zmodZmodDef _ ⊞₂ E.S.zmodZmodDef _
  rw [convex_measure_eq_lem_3814, ← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S g, ← ArtinDedekindLSeries.ConvexMeasureIncNs.convex_measure_eq_lem_1212 E.S g, hf₁, hf₂]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end
