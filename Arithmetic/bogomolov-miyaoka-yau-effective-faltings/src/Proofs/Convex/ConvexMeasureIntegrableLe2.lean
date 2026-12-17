module

public import Proofs.Measure.MeasureIntegrableIntegralDefs4
import Proofs.Measure.MeasureIntegrableTendsto
import Proofs.Convex.ConvexContinuous

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxStruct315 AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L] (F G H : AuxNs423 L)

theorem aux_le_lem_9916 (r : ℝ) : 0 ≤ aux_sym_3447 F G r := aux_le_lem_9282 _ _

theorem aux_lem_12356 : Antitone (aux_sym_3447 F G) := fun _ _ h => aux_le_lem_9646 _ (G.aux_mono_lem_124 h)

theorem aux_le_lem_9467 (r r' : ℝ) : aux_sym_3447 F H (r + r') ≤ aux_sym_3447 F G r + aux_sym_3447 G H r' := by
  have := aux_le_lem_7259 F.pt (AuxNs3889.shift r G.pt) (AuxNs3889.shift (r + r') H.pt)
  rwa [shift_add, aux_eq_lem_7064, ← shift_add] at this

theorem aux_eq_lem_8425 (r : ℝ) : aux_sym_3447 F G (-r) = aux_sym_3447 G F r + (F.aux_sym_10069 - G.aux_sym_10069) + r * rank L := by
  have h := aux_eq_lem_9494 F.pt (AuxNs3889.shift (-r) G.pt)
  have back : AuxNs3889.shift r (AuxNs3889.shift (-r) G.pt) = G.pt := by rw [aux_eq_lem_10226, aux_eq_lem_9899]
  rw [aux_sym_5165, ← aux_eq_lem_7064 r (AuxNs3889.shift (-r) G.pt), back] at h
  simp only [aux_sym_3447, aux_sym_10069]
  linarith

theorem aux_eq_zero_lem_1007 {r : ℝ} (hr : 0 ≤ r) : aux_sym_3447 F F r = 0 := aux_sym_7315 (F.chain r hr)

theorem aux_le_lem_5492 {r r' : ℝ} (h : r ≤ r') : aux_sym_3447 F G r - aux_sym_3447 F G r' ≤ (r' - r) * rank L := by
  have h₁ := aux_le_lem_9467 F G G r' (-(r' - r))
  rw [aux_eq_lem_8425, aux_eq_zero_lem_1007 G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous_lem_52 : Continuous (aux_sym_3447 F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg aux_le_lem_7854 dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [aux_le_lem_5492 F G h]
  · linarith [aux_lem_12356 F G h]

theorem aux_le_lem_8961 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ' G.pt) + val (AuxNs3889.shift β' F.pt ⊓ AuxNs3889.shift γ G.pt) ≤
    val (AuxNs3889.shift β' F.pt ⊓ AuxNs3889.shift γ' G.pt) + val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt) := by
  have hF := F.aux_mono_lem_124 hβ
  have hG := G.aux_mono_lem_124 hγ
  rw [← aux_sym_4634, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (aux_sym_5520 (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem aux_lem_14872 (β γ : ℝ) : val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt) =
    F.aux_sym_10069 + β * rank L - aux_sym_3447 F G (γ - β) := by
  rw [aux_sym_3447, ← aux_eq_lem_7064 β, ← shift_add, add_sub_cancel, rel, aux_sym_5165, aux_sym_10069, sub_sub_cancel]

theorem convex_lem_18 : ConvexOn ℝ univ (aux_sym_3447 F G) := by
  refine convex_of_continuous_lem_2 (continuous_lem_52 F G) fun r h pos => ?_
  have := aux_le_lem_8961 F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [aux_lem_14872, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrable_lem_52 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrable_lem_74 : IntegrableOn (aux_sym_3447 F G) (Ioi 0) := by
  have aux_sym_8482 : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrable_lem_52 F.aux_sym_4056 aux_sym_8482).add (integrable_lem_52 G.aux_sym_2722 aux_sym_8482)).mono_nonneg
    (continuous_lem_52 F G).aestronglyMeasurable (.of_forall (aux_le_lem_9916 F G)) (.of_forall fun r => ?_)
  have := aux_le_lem_9467 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_nhds_lem_232 : Tendsto (aux_sym_3447 F G) atTop (𝓝 0) :=
  tendsto_nhds_of_integrable_lem_2 (aux_lem_12356 F G) (aux_le_lem_9916 F G) (integrable_lem_74 F G)

theorem tendsto_nhds_lem_303 : Tendsto (fun r => aux_sym_3447 F G r + r * rank L) atBot (𝓝 (F.aux_sym_10069 - G.aux_sym_10069)) := by
  have := ((tendsto_nhds_lem_232 G F).comp tendsto_neg_atBot_atTop).add_const (F.aux_sym_10069 - G.aux_sym_10069)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := aux_eq_lem_8425 F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem aux_sym_8853 : 0 ≤ aux_sym_6416 F G := Real.sqrt_nonneg _

theorem integral_eq_lem_103 : aux_sym_6416 F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (aux_le_lem_9916 F G r) (aux_le_lem_9916 G F r)))

theorem le_of_sum_lem_26 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    aux_sym_6416 F H ^ 2 ≤ aux_sym_6416 F G ^ 2 / t + aux_sym_6416 G H ^ 2 / t' := by
  have int : ∀ F G : AuxNs423 L, IntegrableOn (fun r => aux_sym_3447 F G r + aux_sym_3447 G F r) (Ioi 0) := fun F G =>
    (integrable_lem_74 F G).add (integrable_lem_74 G F)
  have scale : ∀ (F G : AuxNs423 L) {t : ℝ}, 0 < t →
      aux_sym_6416 F G ^ 2 / t = 2 * ∫ r in Ioi 0, (aux_sym_3447 F G (t * r) + aux_sym_3447 G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => aux_sym_3447 F G r + aux_sym_3447 G F r) 0 ht, mul_zero, integral_eq_lem_103, smul_eq_mul]
    ring
  have i₁ := integrable_lem_52 (int F G) ht
  have i₂ := integrable_lem_52 (int G H) ht'
  rw [scale F G ht, scale G H ht', integral_eq_lem_103, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := aux_le_lem_9467 F G H (t * r) (t' * r)
  have h₂ := aux_le_lem_9467 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem aux_le_lem_9061 (h₁ : 0 < aux_sym_6416 F G) (h₂ : 0 < aux_sym_6416 G H) : aux_sym_6416 F H ≤ aux_sym_6416 F G + aux_sym_6416 G H := by
  have pos := add_pos h₁ h₂
  have := le_of_sum_lem_26 F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end AuxNs423
end aux_sym_4249
