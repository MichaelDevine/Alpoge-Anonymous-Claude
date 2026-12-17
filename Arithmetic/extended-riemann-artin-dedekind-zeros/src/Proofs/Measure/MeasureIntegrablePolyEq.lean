module
public import Proofs.Polynomial.PolyRingHomAlgHom18
public import Proofs.Measure.MeasurableMeasureIntegrable113
public import Proofs.Measure.MeasurePolyDetEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrable62
public import Proofs.Measure.MeasurableMeasureIntegrableEq42
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ aux_sym_6382 f g)

theorem aux_eq_lem_11383 (ξ : aux_sym_3096 p M) (a : ℝ) :
    (auxDef_8607 f g hfg hδ ξ).step a = auxDef_1187 f g hfg hδ (ξ.step a) := by
  simp [auxDef_8607]

theorem aux_eq_lem_6561 (ξ : aux_sym_3096 p M) (s : OnePoint (aux_sym_7932 p)) :
    (auxDef_8607 f g hfg hδ ξ).aux_sym_347 s = ξ.aux_sym_347 (aux_decl_216 f g s) := by
  ext a
  simp only [AuxNs4528.aux_sym_347, aux_eq_lem_11383]
  rfl

theorem ennreal_nnreal_le_lem_25 (ξ : aux_sym_3096 p M) :
    (auxDef_8607 f g hfg hδ ξ).aux_sym_235 ≤ (aux_sym_6382 f g : ℝ≥0∞) * ξ.aux_sym_235 := by
  simp only [AuxNs4528.aux_sym_235, aux_eq_lem_11383]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => ennreal_nnreal_le_lem_26 f g hfg hδ _

theorem aux_lem_1894 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : (auxDef_8607 f g hfg hδ ξ).AuxNs1207 :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (ennreal_nnreal_le_lem_25 f g hfg hδ ξ)

theorem aux_le_lem_9186 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : (auxDef_8607 f g hfg hδ ξ).aux_sym_92 ≤ aux_sym_6382 f g * ξ.aux_sym_92 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (ennreal_nnreal_le_lem_25 f g hfg hδ ξ)
  simpa [AuxNs4528.aux_sym_92, ENNReal.toReal_mul] using h

theorem nnreal_le_lem_9 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) (s : OnePoint (aux_sym_7932 p)) (z : M.F) :
    (zmodDef_205 f g s : ℝ) * AuxNs4528.aux_sym_281 (aux_decl_216 f g s) z ξ ≤ AuxNs4528.aux_sym_281 s ((zmodDef_205 f g s : ℝ≥0) • z) (auxDef_8607 f g hfg hδ ξ) := by
  have hl := AuxNs768.integrable_lem_82 ξ (aux_decl_216 f g s) z
  have hr := AuxNs768.integrable_lem_82 (auxDef_8607 f g hfg hδ ξ) s ((zmodDef_205 f g s : ℝ≥0) • z)
  have key : ∀ a, aux_sym_6440.auxDef_13798 (fun S => (zmodDef_205 f g s : ℝ) * aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z S) ξ a =
      (zmodDef_205 f g s : ℝ) * aux_sym_6440.auxDef_13798 (aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z) ξ a := by
    intro a
    simp only [aux_sym_6440.auxDef_13798]
    split_ifs <;> ring
  have hl' : Integrable (aux_sym_6440.auxDef_13798 (fun S => (zmodDef_205 f g s : ℝ) * aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z S) ξ) :=
    (hl.const_mul (zmodDef_205 f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (zmodDef_205 f g s : ℝ) * aux_sym_8690.aux_sym_281 (aux_decl_216 f g s) z (⊤ : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) =
      aux_sym_8690.aux_sym_281 s ((zmodDef_205 f g s : ℝ≥0) • z) (⊤ : aux_sym_8690 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) M) := by
    rw [AuxNs768.aux_eq_lem_6729, AuxNs768.aux_eq_lem_6729, aux_sym_6440.aux_sym_1080]
    simp
  unfold AuxNs4528.aux_sym_281
  rw [← aux_sym_6440.aux_eq_lem_2115, aux_sym_6440.integral_eq_of_integrable_lem_4 hl', aux_sym_6440.integral_eq_of_integrable_lem_4 hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := nnreal_le_lem_29 f g hfg hδ (ξ.step a) s z
  simp only [aux_sym_6440.auxDef_13798, aux_eq_lem_11383]
  split_ifs <;> linarith

include hfg hδ in
theorem aux_ne_zero_lem_445 (t : OnePoint (aux_sym_7932 p)) : aux_sym_5435 t (algHomZmodDef_3 f) (algHomZmodDef_3 g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (algHomZmodDef_3 f) (algHomZmodDef_3 g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (aux_sym_7932 p)))
  have hF : (algHomZmodDef_3 f).natDegree = f.natDegree := natDegree_map _
  have hG : (algHomZmodDef_3 g).natDegree = g.natDegree := natDegree_map _
  have aux_sym_8921 : (algHomZmodDef_3 f).natDegree = 0 ∧ (algHomZmodDef_3 g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have h_step_51736 : algHomZmodDef_3 f = 0 := h0
      rw [h_step_51736] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have h_step_51736 : algHomZmodDef_3 g - C w * algHomZmodDef_3 f = 0 := h0
      have h_step_52251 : algHomZmodDef_3 g = C w * algHomZmodDef_3 f := sub_eq_zero.1 h_step_51736
      have hu : IsUnit (algHomZmodDef_3 f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [h_step_52251, mul_comm]⟩
      have aux_sym_706 := natDegree_eq_zero_of_isUnit hu
      refine ⟨aux_sym_706, ?_⟩
      rw [h_step_52251]
      exact Nat.le_zero.1 (aux_sym_706 ▸ natDegree_C_mul_le w _)
  have : aux_sym_6382 f g = 0 := by
    unfold aux_sym_6382
    rw [← hF, ← hG, aux_sym_8921.1, aux_sym_8921.2]
    rfl
  omega

include hfg hδ in
theorem aux_lem_30068 (t : OnePoint (aux_sym_7932 p)) : (aux_decl_216 f g ⁻¹' {t}).Finite := by
  have hq := aux_ne_zero_lem_445 f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : aux_sym_7932 p → OnePoint (aux_sym_7932 p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : aux_sym_177 ((algHomZmodDef_3 f).eval v) ((algHomZmodDef_3 g).eval v) = t := hs
    show (aux_sym_5435 t (algHomZmodDef_3 f) (algHomZmodDef_3 g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold aux_sym_177 at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold aux_sym_177 at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (algHomZmodDef_3 g).eval v / (algHomZmodDef_3 f).eval v = w := OnePoint.coe_injective hs'
        show (algHomZmodDef_3 g - C w * algHomZmodDef_3 f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem tendsto_lem_2 : Tendsto (aux_decl_216 f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => aux_lem_30068 f g hfg hδ t

theorem aux_eq_lem_11822 (ξ : aux_sym_3096 p M) (u : M.F) :
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) (auxDef_8607 f g hfg hδ ξ) = aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) ξ := by
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) (auxDef_8607 f g hfg hδ ξ)
  have h2 := (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) u) ξ).comp (tendsto_lem_2 f g hfg hδ)
  simp only [aux_eq_lem_6561, AuxNs4528.aux_eq_lem_12057, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem aux_eq_lem_2498 (ξ : aux_sym_3096 p M) : aux_sym_2804 (auxDef_8607 f g hfg hδ ξ) = aux_sym_2804 ξ := by
  unfold auxDef_8607
  exact (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2

end aux_sym_10207.AuxNs1905
