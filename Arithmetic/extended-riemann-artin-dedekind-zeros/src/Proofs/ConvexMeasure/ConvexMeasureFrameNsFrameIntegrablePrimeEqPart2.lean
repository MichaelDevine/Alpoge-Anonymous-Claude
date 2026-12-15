module

public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

import Proofs.ConvexMeasure.ConvexMeasureNs1174IntegralMeasurableLt8Part2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

section h_step_hyp_25340

variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {d : ArtinGaloisStruct14 p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem integrable_prime_eq_zero_lem_2 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrable_eq_lem_228 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ConvexMeasureNs1174.integrable_prop_of_measurable_abs_lem h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ConvexMeasureNs1174.integrable_prop_of_measurable_abs_lem h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem convex_measure_eq_zero_lem_586 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  ConvexMeasureNs198.convex_measure_eq_zero_lem_586 B hγ hγ' ((integrable_prime_eq_zero_lem_2 (ConvexMeasureNs198.convex_measure_eq_zero_lem_168 B)).mono fun μ hμ => h μ hμ) hd

theorem abs_eq_zero_lem_248 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [convex_measure_eq_zero_lem_586 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], ConvexMeasureNs198.convex_measure_eq_lem_2454 B hγ 0 hd,
    CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

include hγ' in
theorem convex_measure_le_of_abs_lem {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := ConvexMeasureNs198.convex_measure_eq_zero_lem_168 B
  have i₁ := integrable_abs_integral_eq_lem hγ hγ supp
  have i₂ := integrable_abs_integral_eq_lem hγ' hγ' supp
  have i₃ := integrable_abs_integral_eq_lem hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 B hγ hγ hd, ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 B hγ' hγ' hd,
      ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [integrable_prime_eq_zero_lem_2 supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end h_step_hyp_25340

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')

theorem convex_measure_mem_lem_48 (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, CoreArithmeticNs488 𝒦 ∧ ∀ γ, ConvexMeasureNs1140 p γ → matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ∈ 𝒦 ∧ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ∈ 𝒦 := by
  have matrix_linear_le_lem_2338 : ∀ {c : ZMod p} {φ : PolynomialRingsNs232 p}, c ≠ 0 → MatrixLinearNs2146 p φ → MatrixLinearNs2146 p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := lin_indep_zmod_ne_zero_lem h.symm
  have n₂ := lin_indep_zmod_ne_zero_lem h
  obtain ⟨𝒦, flat, mem, -⟩ := ConvexMeasureNs198.convex_measure_mem_lem_68 B ![absZmodDef_34 s, absZmodDef_34 t]
    ![(absZmodDef_42 t (absZmodDef_34 s))⁻¹ • absZmodDef_42 t, (absZmodDef_42 s (absZmodDef_34 t))⁻¹ • absZmodDef_42 s]
    (Fin.forall_fin_two.2 ⟨matrix_linear_le_lem_2338 (inv_ne_zero n₁) (PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_eq_of_zmod_lem_28 t),
      matrix_linear_le_lem_2338 (inv_ne_zero n₂) (PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_eq_of_zmod_lem_28 s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [zmod_eq_zero_lem_24, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def zmodZmodDef_6 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem convex_measure_ne_of_zmod_lem (t : OnePoint (ZMod p)) : zmodZmodDef_6 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem convex_measure_eq_lem_420 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    V B γ = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (zmodZmodDef_6 OnePoint.infty) ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ OnePoint.infty ∧
      V' B γ = hyp B γ (zmodZmodDef_6 OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B hγ (convex_measure_ne_of_zmod_lem _)

private theorem matrix_linear_eq_lem_4900 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : matrix_linear_prop_of_mvpoly_poly_lem_16 B (c • γ) t = c • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t :=
  ConvexMeasureNs198.convex_measure_eq_lem_2454 B hγ c (matrix_linear_ne_zero_of_zmod_lem_20 t)

private theorem polynomial_rings_eq_lem_3152 (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (t : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ + γ') t = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t :=
  ConvexMeasureNs198.convex_measure_eq_lem_6122 B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 t)

private theorem integral_eq_lem_366 (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem convex_measure_eq_zero_of_zmod_lem_12 (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ hyp B γ t = 0 :=
  ConvexMeasureNs198.matrix_linear_eq_lem_3368 B hγ (matrix_linear_eq_of_zmod_lem_28 t) (ConvexMeasureFrameNs.lin_indep_zmod_ne_zero_lem h.symm)

include hγ

theorem convex_measure_ne_lem_114 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(convex_measure_eq_lem_420 B (hγ.smul c)).1, (convex_measure_eq_lem_420 B hγ).1,
    matrix_linear_eq_lem_4900 B hγ, matrix_linear_eq_lem_4900 B hγ, convex_measure_eq_lem_5054]

include hγ'

theorem convex_measure_eq_lem_6634 {β β'} (hβ : ConvexMeasureNs1140 p β) (hβ' : ConvexMeasureNs1140 p β') (h : s ≠ t) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t ⊞₂ (matrix_linear_prop_of_mvpoly_poly_lem_16 B β s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B β' t) =
      matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ + β) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := convex_measure_mem_lem_48 B h
  rw [polynomial_rings_eq_lem_3152 B hγ hβ, polynomial_rings_eq_lem_3152 B hγ' hβ']
  exact flat.convex_measure_eq_lem_4540 (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem convex_measure_eq_lem_3098 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(convex_measure_eq_lem_420 B (hγ.add hγ')).1, (convex_measure_eq_lem_420 B hγ).1,
    (convex_measure_eq_lem_420 B hγ').1, convex_measure_eq_lem_6634 B hγ hγ hγ' hγ' (convex_measure_ne_of_zmod_lem _)]

theorem integral_eq_lem_154 (t) : tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (convex_measure_ne_of_zmod_lem t).symm
  obtain ⟨𝒦, flat, mem⟩ := convex_measure_mem_lem_48 B h
  rw [(ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    ConvexMeasureFrameNs.integral_eq_lem_74 B hγ hγ' t t, ConvexMeasureFrameNs.integral_eq_lem_74 B hγ hγ' t (zmodZmodDef_6 t)]
  simp only [h, ↓reduceIte, add_zero]

theorem convex_measure_le_of_abs_lem_6 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(convex_measure_eq_lem_420 B hγ).1, (convex_measure_eq_lem_420 B hγ').1, two_mul]
  exact (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 _) hε h)
    (convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 _) hε h))

end Frame

private theorem convex_measure_prop_lem_1724 (B : ConvexMeasureNs198 p M) {a a' : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a)
    (ha' : ConvexMeasureNs1140 p a') : ConvexMeasureNs1122 (V B a') (V' B a') (V B a) ∧ ConvexMeasureNs1122 (V B a') (V' B a') (V' B a) := by
  have par := fun s => ConvexMeasureFrameNs.matrix_linear_prop_lem_1964 B ha' ha s
  rw [(convex_measure_eq_lem_420 B ha).1, (convex_measure_eq_lem_420 B ha).2]
  exact ⟨ConvexMeasureNs1122.box (ConvexMeasureFrameNs.matrix_linear_ne_zero_lem_712 B ha') (par _).2.1 (par _).2.1,
    ConvexMeasureNs1122.box (ConvexMeasureFrameNs.matrix_linear_ne_zero_lem_712 B ha') (par _).2.2 (par _).2.2⟩

private theorem convex_measure_prop_of_zmod_lem_232
    (B : ConvexMeasureNs198 p M) {a b : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a) (hb : ConvexMeasureNs1140 p b) (t : OnePoint (ZMod p)) :
    ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B b t) (hyp B b (zmodZmodDef_6 t)) (V B a) ∧ ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B b t) (hyp B b (zmodZmodDef_6 t)) (V' B a) := by
  have h := (convex_measure_ne_of_zmod_lem t).symm
  rw [(ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B ha h).1, (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B ha h).2]
  refine ⟨ConvexMeasureNs1122.box (convex_measure_eq_zero_of_zmod_lem_12 B hb h) ?_ ?_, ConvexMeasureNs1122.box (convex_measure_eq_zero_of_zmod_lem_12 B hb h) ?_ ?_⟩ <;>
    show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0 <;>
    simp only [convex_measure_eq_lem_500 (hyp B a _) (matrix_linear_prop_of_mvpoly_poly_lem_16 B b _), ConvexMeasureFrameNs.integral_eq_lem_74 B ha hb,
      ConvexMeasureFrameNs.integral_eq_lem_88 B ha hb, ConvexMeasureFrameNs.integral_eq_lem_88 B hb ha,
      ConvexMeasureFrameNs.integral_eq_lem_40 B ha hb, integral_eq_lem_366 B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem convex_measure_prop_of_zmod_lem_194 (B : ConvexMeasureNs198 p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : ConvexMeasureNs1140 p b) (h_step_hyp_62584 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : ConvexMeasureNs1140 p b')
    (h_ne_zero_hyp_1142 : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B b' t') (hyp B b' (zmodZmodDef_6 t')) (matrix_linear_prop_of_mvpoly_poly_lem_16 B b t) ∧
      ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B b' t') (hyp B b' (zmodZmodDef_6 t')) (hyp B b (zmodZmodDef_6 t)) := by
  by_cases e : t = t'
  · subst e
    have h := (convex_measure_ne_of_zmod_lem t).symm
    constructor <;> show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0 <;>
      simp only [convex_measure_eq_lem_500 (hyp B b _) (matrix_linear_prop_of_mvpoly_poly_lem_16 B b' _), ConvexMeasureFrameNs.integral_eq_lem_74 B hb hb',
        ConvexMeasureFrameNs.integral_eq_lem_88 B hb hb', ConvexMeasureFrameNs.integral_eq_lem_88 B hb' hb,
        ConvexMeasureFrameNs.integral_eq_lem_40 B hb hb', integral_eq_lem_366 B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
      exact e ((h_step_hyp_62584 μ h₁).symm.trans (h_ne_zero_hyp_1142 μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0
      rw [(ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_750 B hb hb' d t t').1,
        (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_750 B hb hb' d t (zmodZmodDef_6 t')).2.1, add_zero]
    · show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0
      rw [convex_measure_eq_lem_500, (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_750 B hb' hb d' t' (zmodZmodDef_6 t)).2.1,
        (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_750 B hb hb' d (zmodZmodDef_6 t) (zmodZmodDef_6 t')).2.2, add_zero]
def IsAbsZmodZmodExistsPred (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, ConvexMeasureNs1140 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, ConvexMeasureNs1140 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (matrix_linear_prop_of_mvpoly_poly_lem_16 B b t, hyp B b (zmodZmodDef_6 t))}

theorem convex_measure_prop_of_zmod_lem (σ : ℝ → OnePoint (ZMod p)) : CoreArithmeticNs498 (IsAbsZmodZmodExistsPred B σ) where
  matrix_linear_eq_lem_3368 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact ConvexMeasureFrameNs.matrix_linear_ne_zero_lem_712 B ha
    · exact convex_measure_eq_zero_of_zmod_lem_12 B hb (convex_measure_ne_of_zmod_lem t).symm
  polynomial_rings_prop_lem_2038 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, h_step_hyp_62584, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', h_ne_zero_hyp_1142, rfl⟩)
    exacts [(convex_measure_prop_lem_1724 B ha ha').1, (convex_measure_prop_of_zmod_lem_232 B ha hb' t').1, (convex_measure_prop_lem_1724 B ha ha').2,
      (convex_measure_prop_of_zmod_lem_232 B ha hb' t').2, (ConvexMeasureFrameNs.matrix_linear_prop_lem_1964 B ha' hb t).2.1,
      (convex_measure_prop_of_zmod_lem_194 B hb h_step_hyp_62584 hb' h_ne_zero_hyp_1142).1, (ConvexMeasureFrameNs.matrix_linear_prop_lem_1964 B ha' hb (zmodZmodDef_6 t)).2.2,
      (convex_measure_prop_of_zmod_lem_194 B hb h_step_hyp_62584 hb' h_ne_zero_hyp_1142).2]

theorem abs_zmod_eq_lem_12 {B : ConvexMeasureNs198 p M} {y : M.F} (h : B.ConvexMeasureNs1268 y) (σ) :
    ConvexMeasureNs1696 (IsAbsZmodZmodExistsPred B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact ConvexMeasureFrameNs.MatrixLinearProductsNs.matrix_linear_prop_lem_1964 ha (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_924 ha h)
  · exact ConvexMeasureFrameNs.MatrixLinearProductsNs.tac_step_8 hb (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_924 hb h) (convex_measure_ne_of_zmod_lem t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t

def sumZmodZmodDef (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure MatrixLinearNs364 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : ConvexMeasureNs1140 p a
  abelian_heights_eq_lem_3072 : ∀ t, ConvexMeasureNs1140 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem convex_measure_eq_zero_lem_212 {B : ConvexMeasureNs198 p M} {y : M.F}
    (hy : B.ConvexMeasureNs1268 y) {a : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a) : tensorLiouvilleDef_126 y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 hy ha
  have hV : 0 ≤ tensorLiouvilleDef_126 y (V B a) := by
    rw [(convex_measure_eq_lem_420 B ha).1]
    exact core_arithmetic_le_lem_5054 (hF _ (matrix_linear_ne_zero_of_zmod_lem_20 _)).ge (hF _ (matrix_linear_ne_zero_of_zmod_lem_20 _)).ge
  have hV' : 0 ≤ tensorLiouvilleDef_126 y (V' B a) := by
    rw [(convex_measure_eq_lem_420 B ha).2]
    exact core_arithmetic_le_lem_5054 (hH _ (matrix_linear_eq_of_zmod_lem_28 _)).ge (hH _ (matrix_linear_eq_of_zmod_lem_28 _)).ge
  linarith [convex_measure_le_lem_3018 (ConvexMeasureFrameNs.matrix_linear_ne_zero_lem_712 B ha) y]

namespace MatrixLinearNs364

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : MatrixLinearNs364 σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem convex_measure_mem_lem_284 : V B a ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  (convex_measure_prop_of_zmod_lem B σ).convex_measure_mem_lem_12 (Or.inl ⟨a, h.base, rfl⟩)

theorem convex_measure_mem_lem_322 (t) : matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  (convex_measure_prop_of_zmod_lem B σ).convex_measure_mem_lem_12 (Or.inr ⟨b t, t, h.abelian_heights_eq_lem_3072 t, h.supp t, rfl⟩)

theorem convex_measure_mem_lem_12 : field B a b ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  flat.box _ (convex_measure_mem_lem_284 B h) _ (flat.core_arithmetic_mem_lem_430 fun t _ => convex_measure_mem_lem_322 B h t)

theorem convex_measure_eq_lem_6656 (h' : MatrixLinearNs364 σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  have hL := convex_measure_mem_lem_322 B h
  have hL' := convex_measure_mem_lem_322 B h'
  show V B (a + a') ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B ((b + b') t) t) =
    (V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) ⊞₂
      (V B a' ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b' t) t)
  rw [convex_measure_eq_lem_3098 B h.base h'.base, convex_measure_eq_lem_5068 (u := fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B ((b + b') t) t)
    (v := fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (b' t) t) fun t _ => polynomial_rings_eq_lem_3152 B (h.abelian_heights_eq_lem_3072 t) (h'.abelian_heights_eq_lem_3072 t) t,
    flat.convex_measure_eq_lem_5844 (fun t _ => hL t) fun t _ => hL' t]
  exact flat.convex_measure_eq_lem_4540 (convex_measure_mem_lem_284 B h) (convex_measure_mem_lem_284 B h')
    (flat.core_arithmetic_mem_lem_430 fun t _ => hL t) (flat.core_arithmetic_mem_lem_430 fun t _ => hL' t)

theorem convex_measure_eq_zero_lem_126 {y : M.F} (hy : B.ConvexMeasureNs1268 y) : tensorLiouvilleDef_126 y (field B a b) = 0 := by
  have comm := convex_measure_prop_of_zmod_lem B σ
  have flat := comm.core_arithmetic_prop_lem_440.complexAnalyticDef_118 (comm.abs_eq_zero_lem_356 (abs_zmod_eq_lem_12 hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) ∧ tensorLiouvilleDef_126 y x = 0} :=
    ⟨convex_measure_mem_lem_284 B h, convex_measure_eq_zero_lem_212 hy h.base⟩
  have hL : ∀ t, matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t ∈ {x | x ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) ∧ tensorLiouvilleDef_126 y x = 0} := fun t =>
    ⟨convex_measure_mem_lem_322 B h t, (ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 hy (h.abelian_heights_eq_lem_3072 t)).1 _ (matrix_linear_ne_zero_of_zmod_lem_20 t)⟩
  exact (flat.box _ hV _ (flat.core_arithmetic_mem_lem_430 fun t _ => hL t)).2

open Classical in
theorem convex_measure_eq_lem_2094 (hst : s ≠ t) : field B a b = matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b s) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b t) t ⊞₂
    core_arithmetic_prop_lem_1546 ((Finset.univ.erase s).erase t) fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  have hL := convex_measure_mem_lem_322 B h
  show V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) = _
  rw [flat.convex_measure_eq_lem_4176 hst hL, ← flat.convex_measure_eq_lem_18 (convex_measure_mem_lem_284 B h) (flat.box _ (hL s) _ (hL t))
    (flat.core_arithmetic_mem_lem_430 fun u _ => hL u), (ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1516 B h.base hst).1,
    convex_measure_eq_lem_6634 B h.base h.base (h.abelian_heights_eq_lem_3072 s) (h.abelian_heights_eq_lem_3072 t) hst]

theorem convex_measure_eq_lem_4650 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b s) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (a + b t) t := by
  classical
  rw [convex_measure_eq_lem_2094 B h hst, convex_measure_eq_zero_lem_840 fun u hu => ?_, convex_measure_eq_lem_2852]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact abs_eq_zero_lem_248 B (h.abelian_heights_eq_lem_3072 u) (matrix_linear_ne_zero_of_zmod_lem_20 u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem convex_measure_eq_lem_7366 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (b s) s := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  show V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) = _
  rw [flat.convex_measure_eq_lem_1656 (u := fun u => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) (Finset.mem_univ s) (convex_measure_mem_lem_322 B h s)
    fun u _ hu => abs_eq_zero_lem_248 B (h.abelian_heights_eq_lem_3072 u) (matrix_linear_ne_zero_of_zmod_lem_20 u) (h0 u hu)]

theorem card_zmod_le_of_abs_lem {σ'} (h' : MatrixLinearNs364 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => convex_measure_le_of_abs_lem B (h.abelian_heights_eq_lem_3072 t) (h'.abelian_heights_eq_lem_3072 t) (matrix_linear_ne_zero_of_zmod_lem_20 t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  have := convex_measure_le_of_abs_lem_6 B h.base h'.base hε ha
  have := sum_le_lem_206 Finset.univ (fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b' t) t
  nlinarith

theorem integrable_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => sumZmodZmodDef (a μ) fun t => b t μ) m :=
  ((integrable_abs_integral_eq_lem h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) h.base hm).const_mul 2).add (integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 t) hm))

theorem integral_eq_lem_198 : norm_integral_eq_of_measurable_lem (field B a b) ^ 2 = ∫ μ, sumZmodZmodDef (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (convex_measure_prop_of_zmod_lem B σ).core_arithmetic_prop_lem_440
  have hV := convex_measure_mem_lem_284 B h
  have hL := convex_measure_mem_lem_322 B h
  have hS := flat.core_arithmetic_mem_lem_430 fun t (_ : t ∈ Finset.univ) => hL t
  have supp := ConvexMeasureNs198.convex_measure_eq_zero_lem_168 B
  have h_eq_hyp_1640 := integrable_abs_integral_eq_lem h.base h.base supp
  have h_eq_hyp_6590 := fun t => integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) h.base supp
  have h_eq_hyp_4316 := fun t => integrable_abs_integral_eq_lem (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 t) supp
  have norm_le_lem_846 : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((h_eq_hyp_6590 t).const_mul 2).add (h_eq_hyp_4316 t)
  have h_step_hyp_32080 : tensorLiouvilleDef_126 (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := convex_measure_ne_of_zmod_lem (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := convex_measure_mem_lem_48 B hn
    have h_le_hyp_12146 : V B a ∈ 𝒦 := by
      rw [(convex_measure_eq_lem_420 B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(convex_measure_eq_lem_420 B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ h_le_hyp_12146, convex_measure_eq_lem_500, integral_eq_lem_154 B h.base h.base,
      convex_measure_eq_lem_500, integral_eq_lem_154 B h.base h.base]
    ring
  have h_sum_hyp_342 : ∑ t, tensorLiouvilleDef_126 (V B a) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [convex_measure_eq_lem_500, integral_eq_lem_154 B (h.abelian_heights_eq_lem_3072 t) h.base]
  have h_sum_hyp_48 : ∑ t, ∑ u, tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ConvexMeasureFrameNs.integral_eq_lem_74 B (h.abelian_heights_eq_lem_3072 t) (h.abelian_heights_eq_lem_3072 _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, sumZmodZmodDef (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (h_eq_hyp_1640.const_mul 2) (integrable_finsetSum _ fun t _ => norm_le_lem_846 t),
      integral_const_mul, integral_finsetSum _ fun t _ => norm_le_lem_846 t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((h_eq_hyp_6590 t).const_mul 2) (h_eq_hyp_4316 t), integral_const_mul]
  have h_step_hyp_17448 :
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) (core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) =
      ∑ t, ∑ u, tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) (matrix_linear_prop_of_mvpoly_poly_lem_16 B (b u) u) := by
    rw [flat.abs_sum_le_lem_160 hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [convex_measure_eq_lem_500, flat.abs_sum_le_lem_160 (hL t) fun u _ => hL u]
  show norm_integral_eq_of_measurable_lem (V B a ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B (b t) t) ^ 2 = _
  rw [← convex_measure_eq_zero_lem_266, flat.add _ hV _ hS _ (flat.box _ hV _ hS), convex_measure_eq_lem_500 _ (V B a), convex_measure_eq_lem_500 _ (core_arithmetic_prop_lem_1546 _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 _ _) (V B a),
    flat.abs_sum_le_lem_160 hV fun t _ => hL t, h_step_hyp_17448, h_step_hyp_32080, h_sum_hyp_342, h_sum_hyp_48, rhs]
  ring

end MatrixLinearNs364

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
