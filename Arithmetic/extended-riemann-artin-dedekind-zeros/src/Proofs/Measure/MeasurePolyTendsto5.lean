module
public import Proofs.Measure.MeasurePolyTendstoLe4
public import Proofs.Measure.MeasurePolyPrimeLt
import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
namespace AuxNs2833
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (Λ : AuxNs1460 K)

def aux_sym_5829 (f : ℕ) (x : aux_sym_6424 M) : aux_sym_6424 M := (Λ.Q f)⁻¹ • aux_decl_664 (f * Λ.q ^ f) (Λ.Q f • x)

theorem aux_eq_lem_14205 (f : ℕ) (x : aux_sym_6424 M) : Λ.Q f • aux_sym_5829 Λ f x = aux_decl_664 (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [aux_sym_5829, smul_smul, mul_inv_cancel₀ (Λ.aux_lt_lem_1298 f).ne', one_smul]

theorem dist_le_lem_40 (f : ℕ) (x : aux_sym_6424 M) : dist (aux_sym_5829 Λ f x) x ≤
    √M.aux_sym_127 / Λ.Q f + dist (x.aux_decl_133 f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.aux_lt_lem_1298 f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [AuxNs1460.Q, mul_comm]
  have h1 : dist (aux_sym_5829 Λ f x) (x.aux_decl_133 f) ≤ √M.aux_sym_127 / Λ.Q f := by
    calc dist (aux_sym_5829 Λ f x) (x.aux_decl_133 f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.aux_decl_133 f).aux_decl_82 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.aux_decl_133 f) := by
          rw [aux_sym_5829, aux_decl_664, hR, aux_sym_6440.eq_of_nnreal_lem_516 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.aux_decl_133 f) ((Λ.Q f • x.aux_decl_133 f).aux_decl_82 1 0 one_pos) := by
          rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.aux_sym_127) := by
          gcongr
          exact aux_sym_6440.dist_le_lem_299 one_pos _
      _ = √M.aux_sym_127 / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (aux_sym_5829 Λ f x) (x.aux_decl_133 f) x]

theorem tendsto_nhds_lem_99 (hq : 1 < Λ.q) (x : aux_sym_6424 M) : Tendsto (aux_sym_5829 Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [AuxNs1460.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have h_step_23054 : Tendsto (fun f : ℕ => dist (x.aux_decl_133 f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((aux_sym_6440.tendsto_nhds_lem_256 x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => dist_le_lem_40 Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.aux_sym_127)).div_atTop hQ).add h_step_23054)

private theorem tendsto_nhds_of_nnreal_lem_11 {a : ℝ≥0} {u : ℕ → aux_sym_6424 M} {y : aux_sym_6424 M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [aux_sym_10020.dist_eq_of_nnreal_lem] using hu.const_mul (a : ℝ)

private theorem aux_eq_zero_lem_1957 (u : OnePoint K) : aux_sym_439 u 0 0 * (aux_sym_283 u).1 + aux_sym_439 u 0
    1 * (aux_sym_283 u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [aux_sym_439, aux_sym_283]

private theorem aux_ne_zero_lem_720 (t : OnePoint K) : aux_sym_1536 (aux_sym_439 t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [aux_sym_1536, aux_sym_439, Prod.ext_iff]

private theorem aux_ne_zero_lem_701 {u t : OnePoint K} (h : u ≠ t) :
    aux_sym_439 u 0 0 * (aux_sym_1536 (aux_sym_439 t)).1 + aux_sym_439 u 0 1 * (aux_sym_1536 (aux_sym_439 t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [aux_sym_1536, aux_sym_439, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M)

def aux_sym_387 (f : ℕ) : AuxNs4528 Λ M := (Λ.Q f)⁻¹ • (auxDef_3380 Λ N z f).aux_sym_228.auxDef_782 Λ f

theorem aux_eq_lem_13192 (f : ℕ) (s : OnePoint K) : (aux_sym_387 Λ N z f).aux_sym_347 s = aux_sym_4697 Λ N z s f := by
  rw [aux_sym_387, AuxNs4528.aux_eq_lem_6979, AuxStruct209.aux_eq_lem_3806, aux_sym_4697]

theorem aux_lem_16205 (f : ℕ) : AuxNs4528.AuxNs3240 N (fun v => aux_sym_5829 Λ f (z v)) (aux_sym_387 Λ N z f) := by
  classical
  have h_step_34589 : Λ.Q f • AuxNs4528.aux_decl_111^[f] (aux_sym_387 Λ N z f) = (auxDef_3380 Λ N z f).aux_sym_228.auxDef_782 Λ 0 := by
    refine AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
    rw [AuxNs4528.aux_eq_lem_6979, aux_sym_10033.AuxNs2833.aux_eq_lem_14746, aux_eq_lem_13192, aux_sym_4697, smul_smul,
      mul_inv_cancel₀ (Λ.aux_lt_lem_1298 f).ne', one_smul, AuxNs1460.aux_eq_lem_7641, AuxStruct209.aux_eq_lem_3806]
    simp
  have H := AuxStruct29.aux_lem_29606 (auxDef_3380 Λ N z f) Λ (N.image (Λ.aux_sym_196 f))
      (fun v => Λ.Q f • aux_sym_5829 Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.aux_sym_196 f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun aux_sym_6589 => ⟨(N.image (Λ.aux_sym_196 f)).equivFin ⟨v, aux_sym_6589⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.aux_sym_196 f)).equivFin.symm w).2⟩)
    (fun v => aux_eq_zero_lem_1957 _) (fun v => (aux_eq_lem_14205 Λ f _).symm)
  rw [← h_step_34589] at H
  exact aux_sym_10033.AuxNs2833.aux_lem_6501 f H

omit [Infinite K] in
theorem aux_eq_lem_2473 (c : AuxStruct209 M) (s : OnePoint K) : c.aux_sym_347 (aux_sym_1536 (aux_sym_439 s)) = c.aux_sym_347 (aux_sym_283 s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : aux_sym_1536 (aux_sym_439 (OnePoint.infty : OnePoint K)) = (-1 : K) • aux_sym_283 OnePoint.infty := by
      simp [aux_sym_1536, aux_sym_439, aux_sym_283]
    refine aux_sym_6440.ext (funext fun a => ?_)
    simp only [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662, h]
    exact AuxNs4727.aux_eq_lem_6979 _ _ (by norm_num)
  | coe a => simp [aux_sym_1536, aux_sym_439, aux_sym_283]

omit [Infinite K] in
theorem aux_lem_649 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (auxDef_3380 Λ N z f).aux_sym_10349 (aux_sym_1536 (aux_sym_439 (Λ.aux_sym_196 f s))) := by
  classical
  refine ⟨aux_ne_zero_lem_720 _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.aux_sym_196 f)).equivFin.symm v).2
  show aux_sym_439 _ 0 0 * _ + aux_sym_439 _ 0 1 * _ ≠ 0
  refine aux_ne_zero_lem_701 ?_
  rw [← hwv]
  exact fun e => hs (aux_sym_10033.AuxNs2833.aux_injective_lem_236 f e ▸ hw)

theorem le_of_nnreal_card_lem_2 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : AuxStruct209 M) :
    aux_sym_6129 (aux_sym_387 Λ N z f) (c.auxDef_782 Λ f) / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • aux_sym_4697 Λ N z s f) (c.auxDef_782 Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.aux_lt_lem_1298 f
  have hcard : (N.image (Λ.aux_sym_196 f)).card = N.card :=
    Finset.card_image_of_injective _ (aux_sym_10033.AuxNs2833.aux_injective_lem_236 f)
  have key := aux_le_lem_2016 (auxDef_3380 Λ N z f) (by rw [hcard]; exact h2)
      (by rw [det_eq_lem_43]; exact one_ne_zero)
    (aux_lem_649 Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [aux_eq_lem_2473] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.aux_lt_lem_1298 f).ne']
  rw [aux_sym_387, aux_sym_10020.aux_sym_1725, AuxStruct209.aux_eq_lem_862, AuxStruct209.aux_eq_lem_4000, aux_sym_4697, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem tendsto_nhds_exists_lem_16 (η : AuxNs4528 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → AuxStruct209 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).auxDef_782 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => AuxNs4528.aux_lem_32638 η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem le_of_tendsto_nhds_lem_22 {h : AuxNs4528 Λ M} (hh : Tendsto (aux_sym_387 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : aux_sym_6424 M} (hx : Tendsto (aux_sym_4697 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : AuxNs4528 Λ M) : aux_sym_6129 h η / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendsto_nhds_exists_lem_16 Λ η
  have hl : Tendsto (fun n => aux_sym_6129 (aux_sym_387 Λ N z (f n)) ((c n).auxDef_782 Λ (f n)) / ξ) atTop
      (𝓝 (aux_sym_6129 h η / ξ)) :=
    (aux_sym_10033.AuxNs2833.tendsto_nhds_lem_260 (hh.comp hf) hc).div_const _
  have hr := aux_sym_10033.AuxNs2833.tendsto_nhds_lem_195 s (tendsto_nhds_of_nnreal_lem_11 (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => le_of_nnreal_card_lem_2 Λ N z h2 hs hξ h0 (f n) (c n)

end AuxNs2833
end aux_sym_4249.aux_sym_1256
