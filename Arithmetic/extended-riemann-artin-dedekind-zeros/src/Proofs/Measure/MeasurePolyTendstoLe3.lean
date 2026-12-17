module
public import Proofs.Measure.MeasureIntegralPoly6
import Proofs.Measure.MeasureIntegrableIntegralLe73

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs4528
variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F)
theorem aux_lem_32638 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ dist η (c'.auxDef_782 Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((AuxNs6356.eventually_filter_le_lem_68 ξ hε).and
    (AuxNs6356.eventually_filter_le_lem_68 η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem dist_le_lem_9 (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤ ξ.aux_sym_92 + ε :=
  ((eventually_ge_atTop f₀).and (AuxNs6356.eventually_filter_le_lem_123 h hε)).exists
theorem filter_le_of_tendsto_nhds_lem_2 (x : ℕ → AuxNs4528 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.aux_sym_235 ≤ liminf (fun n => (x n).aux_sym_235) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (AuxNs6356.ennreal_nnreal_lem ξ d hd)).mono fun _ => le_of_lt)
theorem aux_lem_27678 : (ξ.aux_sym_347 s).aux_decl_3 = ξ.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ ξ
theorem aux_eq_lem_8989 : aux_sym_2804 (ξ.aux_sym_347 s) = aux_sym_2804 ξ := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2
theorem aux_eq_lem_6979 (a : ℝ≥0) : (a • ξ).aux_sym_347 s = a • ξ.aux_sym_347 s := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ a ξ
theorem aux_le_lem_412 : aux_sym_6129 ξ η ≤ aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s) := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ η).1
theorem dist_le_lem_139 : dist (ξ.aux_sym_347 s) (η.aux_sym_347 s) ≤ dist ξ η := by
  simpa [AuxNs4528.aux_sym_347] using (aux_sym_6440.aux_lem_22837 (aux_sym_8690.ev s) (aux_sym_8690.aux_sym_4922 s) (aux_sym_8690.aux_eq_lem_975 s)).dist_le_mul ξ η
theorem tendsto_nhds_lem_252 : Tendsto (fun s => aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s)) cofinite (𝓝 (aux_sym_6129 ξ η)) :=
  aux_sym_6440.tendsto_nhds_lem_89 (fun s : OnePoint K => aux_sym_8690.ev (Λ := Λ) (M := M) s) aux_sym_8690.aux_sym_4922 aux_sym_8690.aux_eq_lem_975
    aux_sym_8690.tendsto_nhds_lem_5 ξ η
theorem aux_eq_lem_11007 (h : aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s) ≤ aux_sym_6129 ξ η) : aux_sym_347 (ξ ⊞₂ η) s = ξ.aux_sym_347 s ⊞₂ η.aux_sym_347 s :=
  aux_sym_6440.aux_eq_lem_12610 _ _ _ ξ η (h.antisymm (aux_le_lem_412 ξ η s))
theorem aux_eq_lem_763 (h : ∀ s, ξ.aux_sym_347 s = η.aux_sym_347 s) : ξ = η :=
  aux_sym_6440.ext (funext fun a => aux_sym_8690.ext fun s => congrArg (aux_sym_6440.step · a) (h s))
theorem aux_eq_lem_12057 : (aux_sym_2745 Λ z).aux_sym_347 s = z := aux_sym_6440.ext (funext fun a => (aux_sym_6440.aux_sym_824 _ _ _ _ a).trans rfl)
theorem aux_eq_lem_8995 : aux_sym_6129 (aux_sym_2745 Λ z) (aux_sym_2745 Λ z') = aux_sym_6129 z z' := aux_sym_6440.aux_eq_lem_433 _ _ _ (fun a b => aux_sym_8690.aux_eq_lem_15572 a b) z z'
theorem eq_of_nnreal_lem_331 (a : ℝ≥0) : aux_sym_2745 Λ (a • z) = a • aux_sym_2745 Λ z := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ a z
theorem aux_eq_zero_lem_167 : (aux_sym_2745 Λ z).aux_sym_235 = 0 :=
  (lintegral_congr fun a => aux_sym_8690.aux_sym_6204 (z.step a)).trans lintegral_zero
end AuxNs4528
namespace AuxStruct209
variable (c c' : AuxStruct209 M) (f : ℕ)
theorem aux_eq_lem_3806 (s : OnePoint K) : (c.auxDef_782 Λ f).aux_sym_347 s = c.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s)) :=
  aux_sym_6440.ext (funext fun a => (aux_sym_6440.aux_sym_824 _ _ _ _ a).trans rfl)
theorem aux_eq_lem_862 : aux_sym_6129 (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) = c.auxDef_7978 c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [AuxNs1460.aux_eq_lem_7641] using congrArg (Λ.aux_sym_196 f) e
  have lim := (AuxNs4528.tendsto_nhds_lem_252 (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f)).comp inj.tendsto_cofinite
  rw [AuxStruct209.auxDef_7978]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [aux_eq_lem_3806, AuxNs1460.aux_eq_lem_7641]
  rfl
theorem aux_eq_lem_4000 (s : OnePoint K) (z : M.F) :
    AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) = c.aux_sym_281 (aux_sym_439 (Λ.aux_sym_196 f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [AuxNs1460.Q, Λ.q_pos.ne']
  set g := aux_sym_439 (Λ.aux_sym_196 f s)
  have e : ∀ a, (c.step a).aux_sym_281 g (Λ.Q f • z) = aux_sym_8690.aux_sym_281 s z ((c.auxDef_782 Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, AuxStruct209.auxDef_782, aux_sym_8690.aux_eq_lem_3269, AuxNs4727.auxDef_6051, hQ]
  have aux_sym_2745 : ∀ a S, c.step a = AuxNs4727.const S → (AuxNs4727.const S).aux_sym_281 g (Λ.Q f • z) = Λ.Q f * aux_sym_6129 (aux_sym_6440.aux_sym_294
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [AuxStruct209.auxDef_782, AuxNs6356.aux_eq_lem_15147 hS, aux_sym_8690.aux_eq_lem_1582, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (aux_sym_2745 a₀ ⊤ h₀).trans (by rw [aux_sym_6440.aux_eq_lem_4633])
  have bot : (AuxNs4727.const ⊥ : AuxNs4727 M).aux_sym_281 g (Λ.Q f • z) = 0 := by simp [aux_sym_2745 a₁ ⊥ h₁, aux_sym_6440.aux_eq_zero_lem_892]
  have eq : ∀ a, aux_sym_8690.aux_sym_281 s z ((c.auxDef_782 Λ f).step a) - (if a ≤ 0 then aux_sym_8690.aux_sym_281 s z (⊤ : aux_sym_8690 Λ M) else
      0) =
      ((c.step a).aux_sym_281 g (Λ.Q f • z) - if a ≤ 0 then (AuxNs4727.const ⊤ : AuxNs4727 M).aux_sym_281 g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
      split_ifs <;> simp [sub_div, hQ]
  have int := (AuxNs6356.integrable_lem_91 c (fun b => b.aux_sym_281 g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [AuxNs4528.aux_sym_281, aux_sym_6440.integral_le_of_integrable_lem_4 (int.congr (ae_of_all _ fun a => (eq a).symm)), AuxStruct209.aux_sym_281, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, aux_sym_6440.aux_sym_1080]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem aux_le_lem_6552 : (c.auxDef_782 Λ f).AuxNs1207 ∧ (c.auxDef_782 Λ f).aux_sym_92 ≤ c.aux_sym_92 / Λ.Q f := by
  have le : (c.auxDef_782 Λ f).aux_sym_235 ≤ ENNReal.ofReal (c.aux_sym_92 / Λ.Q f) := by
    rw [AuxStruct209.aux_sym_92, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((AuxNs6356.integrable_lem_10
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).aux_le_lem_6648 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => aux_sym_8690.ennreal_le_lem_5 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).aux_le_lem_6648) (Λ.Q f).coe_nonneg) le⟩
end AuxStruct209
end aux_sym_10033
end aux_sym_4249
