module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
import Proofs.ConvexMeasure.ConvexMeasureNs998Integrable8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs998
namespace Closed2
variable (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ]

def convexMeasureDef_562 (S : T.toCoreArithmeticNs170.Sub ι) (n : T.toCoreArithmeticNs170.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S

def Bounded2 (n : T.toCoreArithmeticNs170.Sub Unit) (φ : ℝ) : Prop := T.tensorPower φ T.o ≤ n ∧ n ≤ T.tensorPower (-φ) T.o

variable {T} {S S' : T.toCoreArithmeticNs170.Sub ι} {n n' : T.toCoreArithmeticNs170.Sub Unit}

theorem convex_measure_eq_of_mono_lem_20 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S := fun _ _ h =>
  core_arithmetic_ne_lem_190 (inf_le_inf_left _ (convex_measure_le_lem_3892 (neg_le_neg h) hS.1)) (core_arithmetic_ne_lem_224 hS hn _)
    (core_arithmetic_ne_lem_144 hS inf_le_right)

theorem tendsto_eq_lem_90 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S) atTop (𝓝 (T.convexMeasureDef_562 S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (convex_measure_eq_of_mono_lem_20 hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (convex_measure_eq_of_mono_lem_20 hS hn (le_max_left φ 0)).trans (core_arithmetic_le_lem_710 hS hn (le_max_right φ 0))

private theorem tendsto_eq_lem_578 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.artinGaloisDef_56 S - (T.rel (T.tensorPower (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.convexMeasureDef_562 S n)) :=
  (tendsto_eq_lem_90 hS hn).congr (core_arithmetic_eq_lem_3046 hS hn)

theorem convex_measure_mem_lem_230 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.tensorPower (-φ) S ∈ T.L ι ∧ T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S =
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n.pow ι) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n.pow ι ⊔ T.tensorPower (-φ) S) + φ * T.artinGaloisDef_56 S := by
  have hL : n.pow ι ⊔ T.tensorPower (-φ) S ∈ T.L ι :=
    (convex_measure_iff_lem_172 ((T.C ι).sup_mem (witt_subspace_mem_of_witt_lem (T.prop_fld_1106 _ hn)) (T.submodule_lt_lem_10 _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (convex_measure_mem_lem_88 hn)).2 (T.convex_measure_le_lem_3936 _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← convex_measure_eq_lem_4834 (convex_measure_mem_lem_88 hn) hL, core_arithmetic_le_lem_6644 le_sup_left, T.core_arithmetic_eq_lem_5254, core_arithmetic_eq_lem_3046 hS hn]
  ring

theorem convex_measure_eq_lem_3988 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.tensorPower (-φ) T.o) :
    T.convexMeasureDef_562 S n = T.IsArtinGaloisLtPred2 (n.pow ι ⊓ T.tensorPower (-φ) S) S :=
  tendsto_nhds_unique (tendsto_eq_lem_90 hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [abs_le_lem_1736 hS h hψ]

theorem convex_measure_le_lem_3020 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toCoreArithmeticNs170.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.tensorPower (-φ) S) (hX : T.rel S X ≠ ∞) : T.IsArtinGaloisLtPred2 X S ≤ T.convexMeasureDef_562 S n :=
  (core_arithmetic_ne_lem_190 (le_inf h₁ h₂) hX (core_arithmetic_ne_lem_144 hS inf_le_right)).trans
    ((convex_measure_eq_of_mono_lem_20 hS hn).ge_of_tendsto (tendsto_eq_lem_90 hS hn) φ)

theorem convex_measure_eq_zero_lem_446 (hS : T.ConvexMeasureNs26 S) : T.convexMeasureDef_562 S T.o = 0 := by
  rw [convex_measure_eq_lem_3988 hS core_arithmetic_le_lem_4830 (φ := 0) (by rw [neg_zero, convex_measure_mem_lem_46 (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)]), neg_zero, convex_measure_mem_lem_46 hS.1,
    inf_eq_right.2 hS.2.1, core_arithmetic_eq_zero_lem_164]

theorem card_abs_eq_zero_lem_12 (hn : n ∈ T.L Unit) : T.convexMeasureDef_562 (⊥ : T.toCoreArithmeticNs170.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_eq_lem_90 convex_measure_eq_zero_lem_876.1 hn) <| by
    simpa only [convex_measure_mem_lem_446, inf_bot_eq, core_arithmetic_eq_zero_lem_164] using tendsto_const_nhds

theorem card_mem_lem_6 (hn : n ∈ T.L Unit) : T.convexMeasureDef_562 (T.o.pow ι) n = Fintype.card ι * T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n := by
  have hN : n.pow ι ∈ T.L ι := convex_measure_mem_lem_88 hn
  have hvol : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n.pow ι) = Fintype.card ι * T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n := by
    simp only [ConvexMeasureNs1682.convex_measure_eq_lem_7024, T.card_eq_lem_648, ENNReal.toReal_mul, ENNReal.toReal_natCast, CoreArithmeticNs170.Sub.matrix_mem_lem_262]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.tensorPower (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_eq_lem_90 card_eq_zero_lem_52.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have h_eq_hyp_4572 : n.pow ι ⊓ T.tensorPower (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (tendsto_mem_lem_8 _ (T.matrix_mem_lem_52 ι))
  rw [convex_measure_eq_lem_4834 h_eq_hyp_4572 (T.matrix_mem_lem_52 ι), ConvexMeasureNs1682.convex_measure_eq_zero_lem_570, Function.comp, ← T.prop_fld_2318, ← core_arithmetic_ne_lem_10 inf_le_left,
    convex_measure_eq_lem_4834 hN h_eq_hyp_4572]
  ring

theorem convex_measure_eq_lem_7230 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.convexMeasureDef_562 S (T.tensorPower (-ϑ) n) = T.convexMeasureDef_562 S n + ϑ * T.artinGaloisDef_56 S := by
  have h := ((tendsto_eq_lem_578 hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.artinGaloisDef_56 S)
  refine tendsto_nhds_unique (tendsto_eq_lem_578 hS (tendsto_mem_lem_8 _ hn)) (h.congr fun φ => ?_)
  rw [← convex_measure_eq_lem_7308 _ (T.prop_fld_1106 _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, core_arithmetic_eq_lem_15122 _ _ hS.1,
    convex_measure_eq_lem_4098 _ (T.submodule_lt_lem_10 _ _ hS.1) (witt_subspace_mem_of_witt_lem (T.prop_fld_1106 _ hn))]
  simp only [Function.comp, id]
  ring

theorem convex_measure_eq_lem_2962 {S' : T.toCoreArithmeticNs170.Sub κ} (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (hn : n ∈ T.L Unit) :
    T.convexMeasureDef_562 (S.convex_measure_eq_lem_4092 S') n = T.convexMeasureDef_562 S n + T.convexMeasureDef_562 S' n := by
  refine tendsto_nhds_unique (tendsto_eq_lem_578 (hS.convex_measure_eq_lem_4092 hS').1 hn)
    (((tendsto_eq_lem_578 hS hn).add (tendsto_eq_lem_578 hS' hn)).congr fun φ => ?_)
  rw [(hS.convex_measure_eq_lem_4092 hS').2, convex_measure_eq_lem_2482 _ hS.1 hS'.1, CoreArithmeticNs170.Sub.matrix_eq_lem_128, T.core_arithmetic_eq_lem_420,
    ENNReal.toReal_add (core_arithmetic_ne_lem_226 hS hn _) (core_arithmetic_ne_lem_226 hS' hn _)]
  ring

theorem card_le_lem_844 (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.convexMeasureDef_562 S n - T.convexMeasureDef_562 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_eq_lem_578 hS hn).sub (tendsto_eq_lem_578 hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.convex_measure_le_lem_2974 (T.tensorPower (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (core_arithmetic_ne_lem_226 hS hn _))
    (fun e => absurd e (core_arithmetic_ne_of_matrix_lem (witt_subspace_mem_of_witt_lem (T.prop_fld_1106 _ hn)) (convex_measure_mem_lem_88 hn')))
  rw [T.card_eq_lem_648, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem abs_le_lem_1104 (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded2 n φ) : |T.convexMeasureDef_562 S' n - T.convexMeasureDef_562 S n| ≤ φ * (T.artinGaloisDef_56 S' - T.artinGaloisDef_56 S) := by
  have hφ := core_arithmetic_le_lem_3500 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.tensorPower (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.tensorPower (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (core_arithmetic_ne_lem_226 hS' hn _) (T.convex_measure_le_lem_2076 ((submodule_abs_le_lem_32 _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (core_arithmetic_le_lem_6482 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (core_arithmetic_ne_lem_226 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (core_arithmetic_le_lem_2348 hS' h)))] at h₂
  rw [convex_measure_eq_lem_3988 hS hn hb.2, convex_measure_eq_lem_3988 hS' hn hb.2, core_arithmetic_eq_lem_3046 hS hn, core_arithmetic_eq_lem_3046 hS' hn, abs_le]
  constructor <;> linarith

theorem convex_measure_le_lem_3402 {S'' : T.toCoreArithmeticNs170.Sub ι} (hS : T.ConvexMeasureNs26 S) (hS' : T.ConvexMeasureNs26 S') (hS'' : T.ConvexMeasureNs26 S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.convexMeasureDef_562 S n + T.convexMeasureDef_562 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.convexMeasureDef_562 S'' n + T.convexMeasureDef_562 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_eq_lem_578 hS hn).add (tendsto_eq_lem_578 hS' hn)).sub_const _)
    ((tendsto_eq_lem_578 hS'' hn).add (tendsto_eq_lem_578 (hS.convex_measure_prop_lem_8 hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have h_prod_hyp_16 := core_arithmetic_ne_of_matrix_lem (T.submodule_lt_lem_10 (-φ) _ hsup) (convex_measure_mem_lem_88 (ι := ι) hn)
  have h₁ := T.convex_measure_le_lem_2974 (T.tensorPower (-φ) S'') (T.tensorPower (-φ) (S ⊔ S')) (n.pow ι)
  rw [convex_measure_eq_lem_4098 _ hS''.1 hsup] at h₁
  have h₂ := T.core_arithmetic_le_lem_324 (T.tensorPower (-φ) S) (T.tensorPower (-φ) S') (n.pow ι)
  rw [← convex_measure_eq_lem_2176 _ hS.1 hS'.1, ← convex_measure_eq_lem_2640 _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (core_arithmetic_ne_lem_226 hS hn _) (core_arithmetic_ne_lem_226 hS' hn _)
  rw [ENNReal.toReal_add h_prod_hyp_16 (core_arithmetic_ne_lem_226 (hS.convex_measure_prop_lem_8 hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3422 hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h_prod_hyp_16
  simp only
  linarith

theorem convex_measure_le_of_matrix_lem_28 (t : Matrix κ ι ℤ) {S' : T.toCoreArithmeticNs170.Sub κ} (hS : T.ConvexMeasureNs26 S) (hK : T.ConvexMeasureNs26 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥))
    (hS' : T.ConvexMeasureNs26 S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.convexMeasureDef_562 S n ≤ T.convexMeasureDef_562 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) n + T.convexMeasureDef_562 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_eq_lem_578 hS hn)
    (((tendsto_eq_lem_578 hK hn).add (tendsto_eq_lem_578 hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have mvpoly_poly_coeff_eq_lem_106 : S.map t ∈ T.C κ := T.matrix_mem_fld_2 t S hS.1
  have h_prod_hyp_16 := core_arithmetic_ne_of_matrix_lem (T.submodule_lt_lem_10 (-φ) _ mvpoly_poly_coeff_eq_lem_106) (convex_measure_mem_lem_88 (ι := κ) hn)
  have h₁ := T.convex_measure_le_lem_2974 (T.tensorPower (-φ) S') (T.tensorPower (-φ) (S.map t)) (n.pow κ)
  rw [convex_measure_eq_lem_4098 _ hS'.1 mvpoly_poly_coeff_eq_lem_106] at h₁
  have h₂ := T.core_arithmetic_le_of_matrix_lem_28 t (T.tensorPower (-φ) S) (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t n)
  rw [← convex_measure_eq_of_matrix_lem_154 _ _ hS.1, ← convex_measure_mem_lem_446 (-φ), ← convex_measure_eq_of_matrix_lem_60 _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (core_arithmetic_ne_lem_226 hS hn _) h₂
  rw [ENNReal.toReal_add h_prod_hyp_16 (core_arithmetic_ne_lem_226 hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (core_arithmetic_le_of_matrix_lem_18 t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin h_prod_hyp_16
  simp only
  linarith

theorem convex_measure_eq_of_matrix_lem_16 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.ConvexMeasureNs26 S)
    (hn : n ∈ T.L Unit) : T.convexMeasureDef_562 (S.map t) n = T.convexMeasureDef_562 S n := by
  refine ((tendsto_eq_lem_90 hS hn).congr fun φ => ?_).limUnder_eq
  rw [convex_measure_eq_of_matrix_lem_154 _ _ hS.1, inf_comm (n.pow κ), ← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_464 h, IsArtinGaloisLtPred2, IsArtinGaloisLtPred2,
    T.core_arithmetic_eq_of_matrix_lem_112 h, T.core_arithmetic_eq_of_matrix_lem_112 h, inf_comm]

theorem tendsto_eq_lem_608 (x : T.toConvexMeasureNs1682.X) : ∃ tr : ℕ → T.toConvexMeasureNs1682.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.tensorPower (-(φ : ℝ)) T.o ⊔ T.tensorPower φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, convex_measure_eq_lem_998 x, integrable_tendsto_eq_lem x, tendsto_eq_lem_464 x⟩

theorem mvpoly_poly_ne_zero_lem_8 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded2 n φ) : ∃ x : T.toConvexMeasureNs1682.X, x.pt.1 = n :=
  ⟨core_arithmetic_nonempty_lem hn hb.1 hb.2, rfl⟩

theorem convex_measure_le_lem_418 (x x' : T.toConvexMeasureNs1682.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := ConvexMeasureNs998.convex_measure_le_lem_418 x x'

theorem convex_measure_le_lem_736 (x x' : T.toConvexMeasureNs1682.X) {φ : ℝ} (h : T.Bounded2 x.pt.1 φ) (h' : T.Bounded2 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  card_prop_lem_98 x x' h.1 h.2 h'.1 h'.2

end Closed2
end PlacedTensorLiouville
