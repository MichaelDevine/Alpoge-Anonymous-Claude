module

public import Proofs.Measure.MeasurePolyTendstoLe
public import Proofs.Measure.MeasurePolyPrimeLe
import Proofs.Measure.MeasureIntegrableIntegral28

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
  rw [aux_sym_5829, ← mul_smul, mul_inv_cancel₀ (Λ.aux_lt_lem_1298 f).ne', one_smul]

theorem dist_le_lem_40 (f : ℕ) (x : aux_sym_6424 M) : dist (aux_sym_5829 Λ f x) x ≤ √M.aux_sym_127 / Λ.Q f + dist (x.aux_decl_133 f) x := by
  have Q := (Λ.aux_lt_lem_1298 f).ne'
  have clip : (Λ.Q f • x).aux_decl_133 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.aux_decl_133 f := by
    rw [← aux_sym_6440.eq_of_nnreal_lem_516 Q, AuxNs1460.Q, Nat.cast_mul, mul_comm]
  have round := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos (Λ.Q f • x.aux_decl_133 f)
  refine (dist_triangle _ (x.aux_decl_133 f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.aux_lt_lem_1298 f)), ← aux_sym_10020.dist_eq_of_nnreal_lem, aux_eq_lem_14205, aux_decl_664, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_nhds_lem_99 (hq : 1 < Λ.q) (x : aux_sym_6424 M) : Tendsto (aux_sym_5829 Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [AuxNs1460.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((aux_sym_6440.tendsto_nhds_lem_256 x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (dist_le_lem_40 Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.aux_sym_127).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M)

def aux_sym_387 (f : ℕ) : AuxNs4528 Λ M := (Λ.Q f)⁻¹ • (auxDef_3380 Λ N z f).aux_sym_228.auxDef_782 Λ f

theorem aux_eq_lem_13192 (f : ℕ) (s : OnePoint K) : (aux_sym_387 Λ N z f).aux_sym_347 s = aux_sym_4697 Λ N z s f := by
  rw [aux_sym_387, AuxNs4528.aux_eq_lem_6979, AuxStruct209.aux_eq_lem_3806, aux_sym_4697]

theorem aux_lem_16205 (f : ℕ) : AuxNs4528.AuxNs3240 N (fun v => aux_sym_5829 Λ f (z v)) (aux_sym_387 Λ N z f) := by
  classical
  refine aux_sym_10033.AuxNs2833.aux_lem_6501 f ?_
  have e : Λ.Q f • AuxNs4528.aux_decl_111^[f] (aux_sym_387 Λ N z f) = (auxDef_3380 Λ N z f).aux_sym_228.auxDef_782 Λ 0 := AuxNs4528.aux_eq_lem_763 _ _ fun s => by
    rw [AuxNs4528.aux_eq_lem_6979, aux_sym_10033.AuxNs2833.aux_eq_lem_14746, aux_eq_lem_13192, aux_sym_4697, ← mul_smul, mul_inv_cancel₀ (Λ.aux_lt_lem_1298 f).ne', one_smul,
      Λ.aux_eq_lem_7641, AuxStruct209.aux_eq_lem_3806, Λ.aux_eq_lem_237]
  rw [e]
  refine AuxStruct29.aux_lem_29606 _ Λ _ _ (fun v => ((N.image (Λ.aux_sym_196 f)).equivFin.symm v).1) (fun v => ⟨fun aux_sym_6589 => ?_, ?_⟩)
    (fun v => (aux_iff_lem_201 _ _).2 rfl) fun v => (aux_eq_lem_14205 ..).symm
  · exact ⟨(N.image (Λ.aux_sym_196 f)).equivFin ⟨v, aux_sym_6589⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem aux_eq_lem_2473 (c : AuxStruct209 M) (s : OnePoint K) : c.aux_sym_347 (aux_sym_1536 (aux_sym_439 s)) = c.aux_sym_347 (aux_sym_283 s) := by
  rcases aux_sym_6708 s with e | e
  · rw [e]
  · refine aux_sym_6440.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).aux_eq_lem_6979 _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem aux_lem_649 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (auxDef_3380 Λ N z f).aux_sym_10349 (aux_sym_1536 (aux_sym_439 (Λ.aux_sym_196 f s))) := by
  classical
  have off : (auxDef_3380 Λ N z f).aux_sym_10349 (aux_sym_283 (Λ.aux_sym_196 f s)) := ⟨aux_ne_zero_lem_515 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.aux_sym_196 f)).equivFin.symm v).2
    exact aux_sym_10033.AuxNs2833.aux_injective_lem_236 f (e.trans ((aux_iff_lem_201 _ _).1 h)) ▸ hw⟩
  rcases aux_sym_6708 (Λ.aux_sym_196 f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [AuxStruct29.aux_sym_378, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem le_of_nnreal_card_lem_2 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : AuxStruct209 M) :
    aux_sym_6129 (aux_sym_387 Λ N z f) (c.auxDef_782 Λ f) / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • aux_sym_4697 Λ N z s f) (c.auxDef_782 Λ f) := by
  classical
  have card : (N.image (Λ.aux_sym_196 f)).card = N.card := Finset.card_image_of_injective N (aux_sym_10033.AuxNs2833.aux_injective_lem_236 f)
  have aux_sym_1771 := aux_le_lem_2016 (auxDef_3380 Λ N z f) (by convert card ▸ h2) (by rw [det_eq_lem_43]; exact one_ne_zero)
    (aux_lem_649 Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [aux_eq_lem_2473] at aux_sym_1771
  rw [aux_sym_387, aux_sym_1725, AuxStruct209.aux_eq_lem_862, AuxStruct209.aux_eq_lem_4000, aux_sym_4697, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.aux_lt_lem_1298 f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right aux_sym_1771 (Λ.Q f).coe_nonneg

theorem tendsto_nhds_exists_lem_16 (η : AuxNs4528 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → AuxStruct209 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).auxDef_782 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ aux_sym_3679 _ using fun n : ℕ => η.aux_lem_32638 η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (aux_sym_3679 n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem le_of_tendsto_nhds_lem_22 {h : AuxNs4528 Λ M} (hh : Tendsto (aux_sym_387 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : aux_sym_6424 M} (hx : Tendsto (aux_sym_4697 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : AuxNs4528 Λ M) : aux_sym_6129 h η / ξ ≤ AuxNs4528.aux_sym_281 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendsto_nhds_exists_lem_16 Λ η
  have aux_sym_5829 : Tendsto (fun n => ξ⁻¹ • aux_sym_4697 Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × aux_sym_6424 M => p.1 • p.2) (aux_sym_10020.continuous_lem_7.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((aux_sym_10033.AuxNs2833.tendsto_nhds_lem_260 (hh.comp hf) hc).div_const _) (aux_sym_10033.AuxNs2833.tendsto_nhds_lem_195 s aux_sym_5829 hc)
    fun n => le_of_nnreal_card_lem_2 Λ N z h2 hs hξ h0 (f n) (c n)

end AuxNs2833
end aux_sym_4249.aux_sym_1256
