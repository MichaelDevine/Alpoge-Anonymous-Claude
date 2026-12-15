import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

namespace CoreArithmeticLawsNs6

theorem core_arithmetic_le_lem_2114 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_5814 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_722 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_6640 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem core_arithmetic_le_lem_2456 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem core_arithmetic_le_lem_5904 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem core_arithmetic_le_lem_3432 {l lm g r σ J : ℝ} (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ matrix_eq_zero_lem_168)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem core_arithmetic_le_lem_6800 {Γ X io Ψ₁ h_eq_hyp_2736 e σ J ε : ℝ} (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J) (h_le_hyp_2316 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_eq_hyp_2736 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ matrix_eq_zero_lem_168
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have coreArithmeticDef_1016 : σ * J * (0 - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε) = -Ψ₁ - h_eq_hyp_2736 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, coreArithmeticDef_1016]
  linarith

theorem core_arithmetic_le_lem_2150 {h_step_hyp_59640 g σ J PolynomialRingsNs712 artinGaloisDef_1300 h_step_hyp_47284 len io X Γ Ψ₁ h_eq_hyp_2736 e e' ε : ℝ} (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J)
    (h_step_hyp_61424 : 0 ≤ X) (hX1 : X ≤ 1) (h_step_hyp_10218 : 0 ≤ h_step_hyp_59640) (hG : 0 ≤ PolynomialRingsNs712) (h_le_hyp_7330 : 0 ≤ artinGaloisDef_1300) (hx : g * σ ≤ PolynomialRingsNs712 + 1)
    (h_coeff_eq_hyp_48 : PolynomialRingsNs712 * (h_step_hyp_59640 - artinGaloisDef_1300) ≤ h_step_hyp_47284) (hix : h_step_hyp_47284 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_eq_hyp_2736 + e)
    (h_step_hyp_22378 : PolynomialRingsNs712 * artinGaloisDef_1300 + h_step_hyp_59640 ≤ e') (h_sum_hyp_8 : e + e' ≤ ε * (σ * J)) :
    (h_step_hyp_59640 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ matrix_eq_zero_lem_168
  have h1 : h_step_hyp_59640 * (g * σ) * X ≤ h_step_hyp_59640 * (PolynomialRingsNs712 + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h_step_hyp_10218) h_step_hyp_61424
  have h2 : PolynomialRingsNs712 * (h_step_hyp_59640 - artinGaloisDef_1300) * X ≤ h_step_hyp_47284 * X := mul_le_mul_of_nonneg_right h_coeff_eq_hyp_48 h_step_hyp_61424
  have h3 : (PolynomialRingsNs712 * artinGaloisDef_1300 + h_step_hyp_59640) * X ≤ PolynomialRingsNs712 * artinGaloisDef_1300 + h_step_hyp_59640 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG h_le_hyp_7330) h_step_hyp_10218) hX1
  have e1 : h_step_hyp_59640 * (PolynomialRingsNs712 + 1) * X = PolynomialRingsNs712 * (h_step_hyp_59640 - artinGaloisDef_1300) * X + (PolynomialRingsNs712 * artinGaloisDef_1300 + h_step_hyp_59640) * X := by ring
  have key : h_step_hyp_59640 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - h_eq_hyp_2736 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((h_step_hyp_59640 / J * g - Γ) * X) = h_step_hyp_59640 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have coreArithmeticDef_1016 : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε) =
      len - Ψ₁ - h_eq_hyp_2736 + ε * (σ * J) := by field_simp
  rw [eL, coreArithmeticDef_1016]
  exact key

section CoreArithmeticNs2644
variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

theorem core_arithmetic_le_lem_2298 (h : K.CoreArithmeticNs1444) : K.coreArithmeticDef_1504 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.core_arithmetic_le_lem_5902.1
  have hl := h.tendsto_eventually_lem_46
  have hQ := h.core_arithmetic_le_lem_4584 2
  have e : K.coreArithmeticDef_1504 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.combinatorics_graph_le_lem_2554 hQ, e]
  linarith

theorem core_arithmetic_le_lem_6382 (h : K.CoreArithmeticNs1444) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.core_arithmetic_le_lem_5902.1
  have hl := h.convex_measure_eventually_lem_86
  have hQ := h.core_arithmetic_le_lem_4584 2
  have matrix_eq_zero_lem_168 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.witt_subspace_le_of_submodule_lem_4 (by norm_num : 2 < 60)).trans h.combinatorics_graph_le_lem_480
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have h_le_hyp_6006 : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.core_arithmetic_le_lem_4924.le
  rw [div_le_div_iff₀ (mul_pos h.combinatorics_graph_le_lem_2554 h.core_arithmetic_le_lem_4924) hQ]
  linarith

theorem core_arithmetic_le_lem_3126 {m : ℕ} (h : K.CoreArithmeticNs1444) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.prop_fld_278
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have h_eq_hyp_6570 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have core_arithmetic_eq_lem_23628 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [h_eq_hyp_6570, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem core_arithmetic_le_lem_3174 {m : ℕ} (h : K.CoreArithmeticNs1444) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.coreArithmeticDef_1504 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := core_arithmetic_le_lem_2298 h
  have a2 := core_arithmetic_le_lem_6382 h
  have a3 := core_arithmetic_le_lem_3126 h hQ
  have hσ := h.combinatorics_graph_le_lem_2554
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have hc : 0 < K.sig * K.J := mul_pos hσ matrix_eq_zero_lem_168
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have mvpoly_poly_eq_lem_1986 : K.coreArithmeticDef_1504 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have polynomial_rings_eq_lem_4406 : K.coreArithmeticDef_1504 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 matrix_eq_zero_lem_168.le
    have polynomial_rings_eq_lem_3516 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have mvpoly_poly_eq_lem_1986 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have polynomial_rings_eq_lem_4406 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem core_arithmetic_le_lem_2804 (h : K.CoreArithmeticNs1444) : K.Q * K.sig * K.S.artinGaloisDef_1300 + K.J / 2 ≤ 2 * (K.coreArithmeticDef_1504 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.core_arithmetic_le_lem_5902.2, h.tendsto_eventually_lem_46]
  have h_le_hyp_7330 := h.IsSchemesCurvesNeZeroPred10.2.1
  have h_le_hyp_9084 : K.S.artinGaloisDef_1300 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.IsSchemesCurvesNeZeroPred10.1, h.IsSchemesCurvesNeZeroPred10.2.2.1]
  have hQ := h.core_arithmetic_le_lem_6550
  have a1 : K.Q * K.sig * K.S.artinGaloisDef_1300 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) h_le_hyp_9084 h_le_hyp_7330 (mul_nonneg hQ.le h.tendsto_eventually_lem_46.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.coreArithmeticDef_1504 60 * K.J := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    ring
  have a2 : K.Q * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 59 := h.core_arithmetic_eq_lem_21514 59
  have a3 : K.coreArithmeticDef_1504 59 ≤ K.coreArithmeticDef_1504 2 := h.convex_measure_le_lem_3740 (by norm_num)
  have polynomial_rings_le_lem_1128 : 1 ≤ K.coreArithmeticDef_1504 2 := h.core_arithmetic_le_lem_5704 (by norm_num)
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have polynomial_rings_le_lem_1056 : K.coreArithmeticDef_1504 59 * K.J ≤ K.coreArithmeticDef_1504 2 * K.J := mul_le_mul_of_nonneg_right a3 matrix_eq_zero_lem_168.le
  have polynomial_rings_exists_lem_148 : K.J ≤ K.coreArithmeticDef_1504 2 * K.J := le_mul_of_one_le_left matrix_eq_zero_lem_168.le polynomial_rings_le_lem_1128
  rw [e, a2] at a1
  linarith

end CoreArithmeticNs2644

section CMFieldProperties
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}

theorem core_arithmetic_eq_lem_21718 (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → K.C → ℤ)) : A.ConvexMeasureNs104 (V.val x) :=
  ConvexMeasureReductionNs.convex_measure_mem_lem_258 _ ((V.fin _ _).2 _)

theorem core_arithmetic_prop_lem_664 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.ConvexMeasureNs104 (f i)) (x : ArtinGaloisJoinNs α) :
    A.ConvexMeasureNs104 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact ConvexMeasureReductionNs.convex_measure_eq_lem_6516 ih ih'
  | inf x y ih ih' => exact ConvexMeasureReductionNs.convex_measure_eq_lem_690 ih ih'

theorem core_arithmetic_le_lem_808 (S S' : A.M.Sub Unit) : 0 ≤ ConvexMeasureNs2062.rel S S' ∧ ConvexMeasureNs2062.rel S S' ≤ 1 := by
  have h1 : ConvexMeasureNs2062.val (S ⊓ S') ≤ ConvexMeasureNs2062.val S := ConvexMeasureNs2062.strict.monotone inf_le_left
  have h2 : ConvexMeasureNs2062.val S ≤ ConvexMeasureNs2062.val (⊤ : A.M.Sub Unit) := ConvexMeasureNs2062.strict.monotone le_top
  have h3 : ConvexMeasureNs2062.val (⊥ : A.M.Sub Unit) ≤ ConvexMeasureNs2062.val (S ⊓ S') := ConvexMeasureNs2062.strict.monotone bot_le
  have h4 : ConvexMeasureNs2062.val (⊥ : A.M.Sub Unit) = 0 := CoreArithmeticExtendNs4.val_bot
  have h5 : ConvexMeasureNs2062.val (⊤ : A.M.Sub Unit) = 1 := A.mass_2
  unfold ConvexMeasureNs2062.rel
  constructor <;> linarith

end CMFieldProperties

section WittSubspaceNs848
variable {A : ConvexMeasureReductionNs} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 A T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def coreArithmeticDef_2920 (x : E.CoreArithmeticNs2322.ArtinGaloisNs1958 T) : G.CoreArithmeticModNs T.dep (T.ι → K.C → ℤ) :=
  G.CoreArithmeticModNs.map (fun v : E.CoreArithmeticNs2322.ArtinGaloisNs1088 T => c v.1) x

def coreArithmeticDef_604 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem core_arithmetic_eq_lem_866 (V : a.CoreArithmeticLawsNs8) (x : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T)) :
    A.ConvexMeasureNs104 (x.eval fun b => V.val (coreArithmeticDef_2920 c b)) :=
  core_arithmetic_prop_lem_664 (fun _ => core_arithmetic_eq_lem_21718 V _) x

theorem core_arithmetic_eq_lem_21686 (hz : c T.o = 0) (s t : WittSubspaceNs122 T.dep → ℝ≥0) (β : ℝ) :
    coreArithmeticDef_2920 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.CoreArithmeticModNs T.dep (T.ι → K.C → ℤ))) hz

theorem core_arithmetic_mem_lem_1144 (hz : c T.o = 0) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (ϖ : T.ι) (g θ : ℝ) :
    coreArithmeticDef_2920 c (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : E.CoreArithmeticNs2322.ArtinGaloisNs1088 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.absDef T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.absDef T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.CoreArithmeticModNs T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem core_arithmetic_prop_of_abs_lem (hadm : ∀ v, a.ConvexMeasureNs1540 (c v)) : ∀ o, a.ConvexMeasureNs1540 (coreArithmeticDef_604 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem core_arithmetic_prop_lem_508 {m : ℕ} (hadm : ∀ v, a.ConvexMeasureNs1540 (c v)) {b : E.CoreArithmeticNs2322.ArtinGaloisNs1958 T}
    (hb : E.CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m b) : a.ConvexMeasureSitesNs2 (coreArithmeticDef_2920 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem core_arithmetic_prop_lem_998 {m : ℕ} (hadm : ∀ v, a.ConvexMeasureNs1540 (c v)) {x : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T)}
    (hx : x.CoreArithmeticNs186 (E.CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) : (x.map (coreArithmeticDef_2920 c)).CoreArithmeticNs186 a.ConvexMeasureSitesNs2 :=
  ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q' := a.ConvexMeasureSitesNs2) (g := fun b => ArtinGaloisJoinNs.atom (coreArithmeticDef_2920 c b))
    (fun _ hb => core_arithmetic_prop_lem_508 hadm hb) hx

theorem abs_eq_zero_lem_410 {m : ℕ} (hz : c T.o = 0) (h_step_hyp_47216 : ∀ v ∈ T.small, IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (c v)) :
    ∀ (o : Option T.V) (b : E.CoreArithmeticNs2322.ArtinGaloisNs1958 T), E.CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m b → E.CoreArithmeticNs2322.ArtinGaloisNs1958.absDef_18 T o b →
      (coreArithmeticDef_2920 c b).y = coreArithmeticDef_604 c o ∨ ((coreArithmeticDef_2920 c b).y = 0 ∧ (coreArithmeticDef_2920 c b).s ≤ (coreArithmeticDef_2920 c b).t) ∨
        (coreArithmeticDef_604 c o = 0 ∧ IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_2920 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_step_hyp_47216 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.CoreArithmeticNs2322.ArtinGaloisNs1958.ArtinGaloisNs22 T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem core_arithmetic_le_lem_468 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T)}
    (hw : absDef_456 x ≤ 35 * m ^ 3) :
    absDef_456 (x.map (coreArithmeticDef_2920 c)) ≤ K.Q := by
  rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem core_arithmetic_le_lem_3984 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T)}
    (hw : absDef_456 x + absDef_456 x' ≤ 35 * m ^ 3) :
    absDef_456 (x.map (coreArithmeticDef_2920 c)) + absDef_456 (x'.map (coreArithmeticDef_2920 c)) ≤ K.Q := by
  rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end WittSubspaceNs848


section WittSubspaceNs360
variable {A : ConvexMeasureReductionNs} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 A T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ} {Q' : ℕ} {M : A.CoreArithmeticNs16}
  {y : T.V → T.ι → A.CoreArithmeticNs16} {e : T.V → T.ι → ℕ}

def coreArithmeticDef_2470 (s : MatrixLinearNs1650.CoreArithmeticNs3364) (K : CoreArithmeticNs104 A T.n) (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def coreArithmeticDef_1444 (y : T.V → T.ι → A.CoreArithmeticNs16) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (K : CoreArithmeticNs104 A T.n) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V)
    (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V) : A.CoreArithmeticNs16 :=
  y r.z f.ϖ ^ coreArithmeticDef_2470 s K f

theorem core_arithmetic_dvd_lem_74 (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr) f hf).1

theorem core_arithmetic_ne_zero_lem_534 (hM : M ≠ 0) (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ core_arithmetic_dvd_lem_74 core_arithmetic_eq_lem_15176 hr hf))

theorem core_arithmetic_ne_zero_lem_410 {s : MatrixLinearNs1650.CoreArithmeticNs3364} (hM : M ≠ 0) (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) :
    coreArithmeticDef_1444 y s K r f ≠ 0 :=
  pow_ne_zero _ (core_arithmetic_ne_zero_lem_534 hM core_arithmetic_eq_lem_15176 hr hf)

theorem core_arithmetic_le_lem_938 {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hK : K.CoreArithmeticNs1444) (hT : E.CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) : logNorm (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left matrix_eq_zero_lem_168.le (by linarith)
  linarith

theorem core_arithmetic_le_lem_3488 (s : MatrixLinearNs1650.CoreArithmeticNs3364) (K : CoreArithmeticNs104 A T.n) (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (coreArithmeticDef_2470 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ coreArithmeticDef_2470 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.CoreArithmeticNs16} {coreArithmeticDef_680 : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem core_arithmetic_eq_zero_lem_272 (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) (hc : CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun core_arithmetic_eq_lem_15176.zero l)

theorem core_arithmetic_eq_zero_lem_632 (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) (hc : CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases core_arithmetic_eq_lem_15176.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem core_arithmetic_ne_zero_lem_230 (hM : M ≠ 0) (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) (hc : CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ coreArithmeticDef_680) {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (core_arithmetic_ne_zero_lem_534 hM core_arithmetic_eq_lem_15176 hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end WittSubspaceNs360

section Laws
variable {A : ConvexMeasureReductionNs} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 A T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ} {Q' : ℕ} {M m₀ : A.CoreArithmeticNs16}
  {coreArithmeticDef_680 : List T.V} {y : T.V → T.ι → A.CoreArithmeticNs16} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem core_arithmetic_prop_lem_1200 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (hK : K.CoreArithmeticNs1444)
    (hT : E.CoreArithmeticNs2322.MatrixLinearNs104 T s m) (matrix_linear_le_lem_796 : IsWittSubspaceLePred48 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_coeff_eq_hyp_48 : IsPrimeLePred98 K a.q M)
    (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ coreArithmeticDef_680 ∧ a.IsLogExistsPred52 r.ω)
    (hc : CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c) (h_eq_hyp_7418 : IsCoreArithmeticEqZeroPred34 V) (diff_on_diff_exists_lem_8 : ∀ x : A.CoreArithmeticNs16, 0 ≤ logNorm x)
    (h_mem_hyp_1694 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (x x' : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T))
    (hx : x.CoreArithmeticNs186 (E.CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hx' : x'.CoreArithmeticNs186 (E.CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    (hw : absDef_456 x + absDef_456 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (coreArithmeticDef_2920 c b)) ≤
      V.val (coreArithmeticDef_2920 c ⟨0, 0, Pi.single β 1, 0⟩))
    (h_eq_hyp_4572 : ((x.eval fun b => V.val (coreArithmeticDef_2920 c b)) ⊔ (x'.eval fun b => V.val (coreArithmeticDef_2920 c b))) ⊓
      V.val (coreArithmeticDef_2920 c (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (coreArithmeticDef_2920 c b))) :
    ((r.pl.map fun f => logNorm (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ConvexMeasureNs2062.rel (x.eval fun b => V.val (coreArithmeticDef_2920 c b)) (x'.eval fun b => V.val (coreArithmeticDef_2920 c b)) ≤
      (r.pl.map fun f => A.B.logPrimeSumDef_12 a.q (coreArithmeticDef_1444 y s K r f) (x.eval fun b => V.val (coreArithmeticDef_2920 c b))
          (x'.eval fun b => V.val (coreArithmeticDef_2920 c b)) / (K.sig * K.J)).sum -
        a.coreArithmeticDef_44 (c r.z) (x.eval fun b => V.val (coreArithmeticDef_2920 c b)) / (K.sig * K.J) -
        a.coreArithmeticDef_44 0 (x'.eval fun b => V.val (coreArithmeticDef_2920 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := core_arithmetic_eq_zero_lem_272 core_arithmetic_eq_lem_15176 hc
  have hβ' : ∀ β, (x.map (coreArithmeticDef_2920 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← core_arithmetic_eq_lem_21686 hz]
    exact hβ β
  have h_step_hyp_56646 : ((x.map (coreArithmeticDef_2920 c)).eval V.val ⊔ (x'.map (coreArithmeticDef_2920 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), r.γ * s.N⟩ ≤ (x'.map (coreArithmeticDef_2920 c)).eval V.val := by
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← core_arithmetic_eq_lem_21686 hz]
    exact h_eq_hyp_4572
  have hL := h_eq_hyp_7418 (c r.z) r.ω (r.γ * s.N) (x.map (coreArithmeticDef_2920 c)) (x'.map (coreArithmeticDef_2920 c)) (hc.adm r.z)
    (hS r hr).2 (h_mem_hyp_1694 r hr).1 (core_arithmetic_eq_zero_lem_632 core_arithmetic_eq_lem_15176 hc hr) (core_arithmetic_prop_lem_998 hc.adm hx)
    (core_arithmetic_prop_lem_998 hc.adm hx') (core_arithmetic_le_lem_3984 hQ hw) hβ' h_step_hyp_56646
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at hL
  have hW := core_arithmetic_eq_lem_866 (c := c) V x
  have hW' := core_arithmetic_eq_lem_866 (c := c) V x'
  have h_le_hyp_2316 := (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.matrix_linear_le_of_matrix_lem_70 a.q a.Λ _ _ hW hW').1
  have h_sum_hyp_8 := (core_arithmetic_le_lem_3174 hK hQ).1
  have matrix_linear_eq_lem_4016 := mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le
  have hlen := matrix_linear_le_lem_796 r hr
  rcases matrix_linear_eq_lem_8968 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact core_arithmetic_le_lem_6800 hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924 h_le_hyp_2316 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [matrix_linear_eq_lem_8968]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, h_step_hyp_18892⟩ := (h_mem_hyp_1694 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.combinatorics_graph_le_lem_2554.le
    obtain ⟨val_fld_2938, val_fld_4718⟩ := core_arithmetic_le_lem_3488 s K f hx0
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ coreArithmeticDef_2470 s K f := Nat.cast_nonneg _
    have h_le_hyp_7330 := hK.IsSchemesCurvesNeZeroPred10.2.1
    have h_eq_hyp_8180 := (h_coeff_eq_hyp_48 _ (coreArithmeticDef_2470 s K f) (core_arithmetic_dvd_lem_74 core_arithmetic_eq_lem_15176 hr hf)).2
    have hix := (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.len.index a.q (coreArithmeticDef_1444 y s K r f) _ _ ⊥
      (core_arithmetic_ne_zero_lem_410 hM core_arithmetic_eq_lem_15176 hr hf) hW hW').2.2
    have h_step_hyp_10218 := core_arithmetic_le_lem_938 hK hT core_arithmetic_eq_lem_15176 hr hf
    have h_le_hyp_3070 : (coreArithmeticDef_2470 s K f : ℝ) * K.S.artinGaloisDef_1300 ≤ K.Q * K.sig * K.S.artinGaloisDef_1300 :=
      mul_le_mul_of_nonneg_right (val_fld_2938.trans (mul_le_mul_of_nonneg_right h_step_hyp_18892 hK.combinatorics_graph_le_lem_2554.le)) h_le_hyp_7330
    have h_step_hyp_22378 := core_arithmetic_le_lem_2804 hK
    obtain ⟨h_step_hyp_61424, hX1⟩ := core_arithmetic_le_lem_808 (x.eval fun b => V.val (coreArithmeticDef_2920 c b))
      (x'.eval fun b => V.val (coreArithmeticDef_2920 c b))
    exact core_arithmetic_le_lem_2150 hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924 h_step_hyp_61424 hX1 (diff_on_diff_exists_lem_8 _) h_ne_zero_hyp_1506 h_le_hyp_7330 val_fld_4718 h_eq_hyp_8180 hix hL
      (e' := 2 * (K.coreArithmeticDef_1504 2 * K.J)) (by linarith) (by linarith)
  · rw [matrix_linear_eq_lem_8968] at hlen
    simp at hlen

def coreArithmeticDef_1488 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (hK : K.CoreArithmeticNs1444)
    (hT : E.CoreArithmeticNs2322.MatrixLinearNs104 T s m) (matrix_linear_le_lem_796 : IsWittSubspaceLePred48 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_coeff_eq_hyp_48 : IsPrimeLePred98 K a.q M)
    (core_arithmetic_eq_lem_15176 : LogStruct30 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ coreArithmeticDef_680 ∧ a.IsLogExistsPred52 r.ω)
    (hc : CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c) (htop : IsCoreArithmeticLePred360 V) (h_step_hyp_62602 : IsCoreArithmeticEqZeroPred46 V) (hcon : IsCoreArithmeticNeZeroPred22 V)
    (h_eq_hyp_7418 : IsCoreArithmeticEqZeroPred34 V) (diff_on_diff_exists_lem_8 : ∀ x : A.CoreArithmeticNs16, 0 ≤ logNorm x)
    (h_mem_hyp_1694 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.CoreArithmeticNs2322.CoreArithmeticNs940 T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (coreArithmeticDef_2920 c b)
  Ψ o S := a.coreArithmeticDef_44 (coreArithmeticDef_604 c o) S / (K.sig * K.J)
  io S S' := A.B.logPrimeDef_2 a.q S S' / (K.sig * K.J)
  primeDef_258 r f S S' := A.B.logPrimeSumDef_12 a.q (coreArithmeticDef_1444 y s K r f) S S' / (K.sig * K.J)
  prop_fld_1432 x x' := div_nonneg (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.matrix_linear_le_of_matrix_lem_70 a.q a.Λ _ _ (core_arithmetic_eq_lem_866 V x)
      (core_arithmetic_eq_lem_866 V x')).1 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924).le
  convex_measure_le_lem_498 r hr f hf S S' := by
    have hle := (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.len.le a.q (coreArithmeticDef_1444 y s K r f) S S' (core_arithmetic_ne_zero_lem_410 hM core_arithmetic_eq_lem_15176 hr hf)).2
    rw [coreArithmeticDef_1444, (h_coeff_eq_hyp_48 _ _ (core_arithmetic_dvd_lem_74 core_arithmetic_eq_lem_15176 hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((h_mem_hyp_1694 r hr).2 f hf).2.1 hK.combinatorics_graph_le_lem_2554.le
    refine core_arithmetic_le_lem_3432 hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (core_arithmetic_le_lem_808 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3488 s K f hx0).1 (diff_on_diff_exists_lem_8 _)
  convex_measure_le_lem_3112 r hr f hf S S' S'' := core_arithmetic_le_lem_6640 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.len.det_eq_lem_342 a.q _ S S' S'' (core_arithmetic_ne_zero_lem_410 hM core_arithmetic_eq_lem_15176 hr hf))
  convex_measure_le_lem_1374 r hr f hf x x' S := core_arithmetic_le_lem_2456 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.len.index a.q _ _ _ S (core_arithmetic_ne_zero_lem_410 hM core_arithmetic_eq_lem_15176 hr hf) (core_arithmetic_eq_lem_866 V x)
        (core_arithmetic_eq_lem_866 V x')).1
  convex_measure_le_lem_662 r hr f hf x x' S := core_arithmetic_le_lem_2456 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.len.index a.q _ _ _ S (core_arithmetic_ne_zero_lem_410 hM core_arithmetic_eq_lem_15176 hr hf) (core_arithmetic_eq_lem_866 V x)
        (core_arithmetic_eq_lem_866 V x')).2.1
  top o x hx hw := by
    have h := htop (coreArithmeticDef_604 c o) (x.map (coreArithmeticDef_2920 c)) (core_arithmetic_prop_of_abs_lem hc.adm o)
      (core_arithmetic_prop_lem_998 hc.adm hx) (core_arithmetic_le_lem_468 hQ hw)
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at h
    exact core_arithmetic_le_lem_2114 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le) h (core_arithmetic_le_lem_3174 hK hQ).1
  matrix_linear_le_of_matrix_lem_70 o x x' := core_arithmetic_le_lem_5904 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.matrix_linear_le_of_matrix_lem_70 a.q (a.mv (coreArithmeticDef_604 c o) • a.Λ) _ _ (core_arithmetic_eq_lem_866 V x)
        (core_arithmetic_eq_lem_866 V x')).2 (core_arithmetic_le_lem_3174 hK hQ).2
  matrix_linear_eq_zero_lem_1696 o b hb hf := core_arithmetic_le_lem_5814 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le)
      (h_step_hyp_62602 (coreArithmeticDef_604 c o) (coreArithmeticDef_2920 c b) (core_arithmetic_prop_of_abs_lem hc.adm o) (core_arithmetic_prop_lem_508 hc.adm hb)
        (abs_eq_zero_lem_410 (core_arithmetic_eq_zero_lem_272 core_arithmetic_eq_lem_15176 hc) hc.small o b hb hf)) (core_arithmetic_le_lem_3174 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, matrix_linear_eq_lem_8968⟩ := h_mem_hyp_1694 r hr
    obtain ⟨h_lin_indep_not_hyp, hg0, h_step_hyp_18892⟩ := matrix_linear_eq_lem_8968 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.combinatorics_graph_le_lem_2554.le
    obtain ⟨coeff_ne_zero_of_val_lem, hdvd⟩ := core_arithmetic_ne_zero_lem_230 hM core_arithmetic_eq_lem_15176 hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (coreArithmeticDef_2470 s K f) (f.g * s.N)
      (G.absDef T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) h_lin_indep_not_hyp coeff_ne_zero_of_val_lem hdvd (h_coeff_eq_hyp_48 _ _ (core_arithmetic_dvd_lem_74 core_arithmetic_eq_lem_15176 hr hf)).1 h_step_hyp_18892 (core_arithmetic_le_lem_3488 s K f hx0).1
      (core_arithmetic_le_lem_3488 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← core_arithmetic_mem_lem_1144 (core_arithmetic_eq_zero_lem_272 core_arithmetic_eq_lem_15176 hc) s f.ϖ f.g r.θ] at h
    exact core_arithmetic_le_lem_722 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924) h (core_arithmetic_le_lem_3174 hK hQ).1
  convex_measure_eq_lem_632 r hr x x' hx hx' _ _ hw hβ h_eq_hyp_4572 :=
    core_arithmetic_prop_lem_1200 V s m hK hT matrix_linear_le_lem_796 hQ hM h_coeff_eq_hyp_48 core_arithmetic_eq_lem_15176 hS hc h_eq_hyp_7418 diff_on_diff_exists_lem_8 h_mem_hyp_1694 hr x x' hx hx' hw hβ h_eq_hyp_4572

end Laws

end CoreArithmeticLawsNs6

open CoreArithmeticLawsNs6 in
theorem core_arithmetic_eq_lem_4268 : IsCoreArithmeticEqPred528 := by
  intro h_step_hyp_7268 h_step_hyp_22504 A T K a V s m Q' M m₀ coreArithmeticDef_680 y e c hK hT matrix_linear_le_lem_796 hQ hM h_coeff_eq_hyp_48 core_arithmetic_eq_lem_15176 hS hc htop h_step_hyp_62602 hcon
    h_eq_hyp_7418
  obtain ⟨-, -, -, h_mem_hyp_1694, -⟩ := h_step_hyp_22504 T K s m hT hQ
  exact ⟨coreArithmeticDef_1488 V s m hK hT matrix_linear_le_lem_796 hQ hM h_coeff_eq_hyp_48 core_arithmetic_eq_lem_15176 hS hc htop h_step_hyp_62602 hcon h_eq_hyp_7418
      (fun x => (h_step_hyp_7268 x x).1) h_mem_hyp_1694,
    fun x => congrArg ConvexMeasureNs2062.val (ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12 V.val (coreArithmeticDef_2920 c) x).symm⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
