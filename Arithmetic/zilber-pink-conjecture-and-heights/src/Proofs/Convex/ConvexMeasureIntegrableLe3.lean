module

public import Proofs.Measure.MeasureIntegrableIntegralDefs11
import Proofs.Measure.MeasureIntegrableTendsto2
import Proofs.Convex.ConvexContinuous2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxStruct315 AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L] (F G H : AuxNs423 L)

theorem aux_le_lem_9916 (r : ℝ) : 0 ≤ aux_sym_3447 F G r := aux_le_lem_9282 _ _

theorem aux_lem_12356 : Antitone (aux_sym_3447 F G) := fun _ _ h => aux_le_lem_9646 _ (AuxNs423.aux_mono_lem_124 G h)

theorem aux_le_lem_9467 (r r' : ℝ) : aux_sym_3447 F H (r + r') ≤ aux_sym_3447 F G r + aux_sym_3447 G H r' := by
  have h := aux_le_lem_7259 F.pt (AuxNs3889.shift r G.pt) (AuxNs3889.shift r (AuxNs3889.shift r' H.pt))
  rw [aux_eq_lem_7064] at h
  simpa only [aux_sym_3447, AuxNs3889.shift_add] using h

theorem aux_eq_lem_8425 (r : ℝ) : aux_sym_3447 F G (-r) = aux_sym_3447 G F r + (F.aux_sym_10069 - G.aux_sym_10069) + r * rank L := by
  have h := aux_eq_lem_7064 r F.pt (AuxNs3889.shift (-r) G.pt)
  rw [AuxNs3889.aux_eq_lem_10226, AuxNs3889.aux_eq_lem_9899] at h
  unfold aux_sym_3447 aux_sym_10069
  linarith [aux_eq_lem_9494 (AuxNs3889.shift r F.pt) G.pt, AuxNs3889.aux_sym_5165 r F.pt]

theorem aux_eq_zero_lem_1007 {r : ℝ} (hr : 0 ≤ r) : aux_sym_3447 F F r = 0 := aux_sym_7315 (F.chain r hr)

theorem aux_le_lem_5492 {r r' : ℝ} (h : r ≤ r') : aux_sym_3447 F G r - aux_sym_3447 F G r' ≤ (r' - r) * rank L := by
  have h1 := aux_le_lem_7259 F.pt (AuxNs3889.shift r' G.pt) (AuxNs3889.shift r G.pt)
  have h2 := aux_eq_lem_9494 (AuxNs3889.shift r' G.pt) (AuxNs3889.shift r G.pt)
  rw [aux_sym_7315 (AuxNs423.aux_mono_lem_124 G h), AuxNs3889.aux_sym_5165, AuxNs3889.aux_sym_5165] at h2
  unfold aux_sym_3447
  linarith

theorem continuous_lem_52 : Continuous (aux_sym_3447 F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [aux_le_lem_5492 F G hxy]
  · nlinarith [aux_lem_12356 F G hxy, AuxNs3889.aux_le_lem_7854 (L := L), dist_nonneg (x := x) (y := y)]

private theorem aux_le_lem_8746 {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := AuxStruct315.aux_sym_4634 (a ⊓ b') (a' ⊓ b)
  have := aux_sym_5520 (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := aux_sym_5520 (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem aux_le_lem_8961 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ' G.pt)
      + val (AuxNs3889.shift β' F.pt ⊓ AuxNs3889.shift γ G.pt) ≤
    val (AuxNs3889.shift β' F.pt ⊓ AuxNs3889.shift γ' G.pt)
      + val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt) :=
  aux_le_lem_8746 (AuxNs423.aux_mono_lem_124 F hβ) (AuxNs423.aux_mono_lem_124 G hγ)

theorem aux_lem_14872 (β γ : ℝ) : val (AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt) =
    F.aux_sym_10069 + β * rank L - aux_sym_3447 F G (γ - β) := by
  have e : AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt =
      AuxNs3889.shift β (F.pt ⊓ AuxNs3889.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← AuxNs3889.shift_add, show β + (γ - β) = γ by ring]
  rw [e, AuxNs3889.aux_sym_5165]
  unfold aux_sym_3447 AuxStruct315.rel aux_sym_10069
  ring

theorem convex_lem_18 : ConvexOn ℝ univ (aux_sym_3447 F G) := by
  refine convex_of_continuous_lem_2 (continuous_lem_52 F G) fun z h hh => ?_
  have e1 := aux_lem_14872 F G 0 (z + h)
  have e2 := aux_lem_14872 F G h z
  have aux_sym_7858 := aux_lem_14872 F G h (z + h)
  have aux_sym_755 := aux_lem_14872 F G 0 z
  have t := aux_le_lem_8961 F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 aux_sym_7858 aux_sym_755
  linarith

theorem integrable_lem_52 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrable_lem_74 : IntegrableOn (aux_sym_3447 F G) (Ioi 0) := by
  refine ((integrable_lem_52 F.aux_sym_4056 one_half_pos).add
    (integrable_lem_52 G.aux_sym_2722 one_half_pos)).mono'
      (continuous_lem_52 F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (aux_le_lem_9916 F G r)]
  have h := aux_le_lem_9467 F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem tendsto_nhds_lem_232 : Tendsto (aux_sym_3447 F G) atTop (𝓝 0) :=
  tendsto_nhds_of_integrable_lem_2 (aux_lem_12356 F G) (aux_le_lem_9916 F G) (integrable_lem_74 F G)

theorem tendsto_nhds_lem_303 :
    Tendsto (fun r => aux_sym_3447 F G r + r * rank L) atBot (𝓝 (F.aux_sym_10069 - G.aux_sym_10069)) := by
  have h := ((tendsto_nhds_lem_232 G F).comp tendsto_neg_atBot_atTop).add_const (F.aux_sym_10069 - G.aux_sym_10069)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := aux_eq_lem_8425 F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem aux_sym_8853 : 0 ≤ aux_sym_6416 F G := Real.sqrt_nonneg _

theorem integral_eq_lem_103 : aux_sym_6416 F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (aux_le_lem_9916 F G r) (aux_le_lem_9916 G F r)))

theorem le_of_sum_lem_26 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    aux_sym_6416 F H ^ 2 ≤ aux_sym_6416 F G ^ 2 / t + aux_sym_6416 G H ^ 2 / t' := by
  have iA := integrable_lem_52 ((integrable_lem_74 F G).add (integrable_lem_74 G F)) ht
  have aux_sym_6562 :=
    integrable_lem_52 ((integrable_lem_74 G H).add (integrable_lem_74 H G)) ht'
  have aux_sym_10311 := integral_comp_mul_left_Ioi (fun r => aux_sym_3447 F G r + aux_sym_3447 G F r) 0 ht
  have aux_sym_519 := integral_comp_mul_left_Ioi (fun r => aux_sym_3447 G H r + aux_sym_3447 H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at aux_sym_10311 aux_sym_519 iA aux_sym_6562
  have key : ∫ r in Ioi (0:ℝ), (aux_sym_3447 F H r + aux_sym_3447 H F r) ≤
      ∫ r in Ioi (0:ℝ), ((aux_sym_3447 F G (t * r) + aux_sym_3447 G F (t * r))
        + (aux_sym_3447 G H (t' * r) + aux_sym_3447 H G (t' * r))) := by
    refine setIntegral_mono ((integrable_lem_74 F H).add (integrable_lem_74 H F))
      (iA.add aux_sym_6562) fun r => ?_
    have h1 := aux_le_lem_9467 F G H (t * r) (t' * r)
    have h2 := aux_le_lem_9467 H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA aux_sym_6562, aux_sym_10311, aux_sym_519] at key
  simp only [integral_eq_lem_103, div_eq_mul_inv]
  linarith

theorem aux_le_lem_9061 (h₁ : 0 < aux_sym_6416 F G) (h₂ : 0 < aux_sym_6416 G H) :
    aux_sym_6416 F H ≤ aux_sym_6416 F G + aux_sym_6416 G H := by
  have hab := add_pos h₁ h₂
  have h := le_of_sum_lem_26 F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [aux_sym_8853 F H]

end AuxNs423
end aux_sym_4249
