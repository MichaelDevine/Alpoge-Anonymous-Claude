module
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Galois.GaloisNumberFieldLog10
public import Proofs.Galois.GaloisNumberFieldAlgHom39
public import Proofs.NumberField.NumberFieldPlaceFinrank74

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs119
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}

theorem aux_lt_lem_1048 [NeZero Y] : 0 < w.aux_sym_10653 Y := by
  unfold AuxNs1686.aux_sym_10653
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem aux_ne_zero_lem_444 (T : w.AuxNs6106 ω Y ζ) [NeZero Y] (hc : 0 < w.aux_sym_9065) :
    house ((T.H : L)⁻¹) ≤ w.aux_sym_9065 / w.aux_sym_10653 Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.aux_sym_10653 Y := aux_lt_lem_1048
  have hH : ∀ φ : L →+* ℂ, w.aux_sym_10653 Y / w.aux_sym_9065 ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [aux_sym_9833.ring_hom_complex_iff_lem_10 (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem le_of_alg_hom_lem_5 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : aux_sym_1797) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.aux_sym_9065 ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.fld_2853.of_galois_number_field_lem_11 β
  have hj : ∀ j, (|(w.aux_decl_33 β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.aux_decl_33 β).repr (T.U' β N' o) j = ((T.algHomDef_73 β N' o j).val : ℤ) := aux_eq_lem_9834 _ _ _
    have e2 : (w.aux_decl_33 β).repr (T.U β N' o) j = ((T.algHomDef_98 β N' o j).val : ℤ) := aux_eq_lem_9834 _ _ _
    have h1 : ((T.algHomDef_73 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.algHomDef_73 β N' o j)
    have h2 : ((T.algHomDef_98 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.algHomDef_98 β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.algHomDef_73 β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.algHomDef_98 β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.aux_sym_7599 _).trans ?_
  calc w.aux_sym_9065 * ∑ j, (|(w.aux_decl_33 β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.aux_sym_9065 * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.aux_sym_9065 * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.aux_sym_9065 * (w.aux_sym_9065 * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.aux_sym_9065 ^ 2 * ((Y : ℝ) * N') := by ring

theorem le_of_alg_hom_lem_87 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : aux_sym_1797) :
    house ((T.aux_sym_3093 β N' o : 𝓞 L) : L) ≤ w.aux_sym_9065 ^ 4 * ((Y : ℝ) * N') / w.aux_sym_10653 Y := by
  classical
  have hb := w.fld_2853.of_galois_number_field_lem_11 β
  have hc : 0 < w.aux_sym_9065 := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.aux_sym_10653 Y := aux_lt_lem_1048
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.aux_sym_9065 ^ 4 * ((Y : ℝ) * N') / w.aux_sym_10653 Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨h_step_40777, h_step_8519⟩ := aux_ne_zero_lem_444 T hc
  unfold AuxNs1686.AuxNs6106.aux_sym_3093
  split_ifs with h_step_37899
  · have hspec := h_step_37899.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((h_step_37899.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((h_step_37899.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ h_step_8519 ((h_step_37899.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have aux_sym_7472 : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.aux_sym_9065 * (w.aux_sym_9065 ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.fld_110 (le_of_alg_hom_lem_5 T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.aux_sym_9065 / w.aux_sym_10653 Y) * (w.aux_sym_9065 * (w.aux_sym_9065 ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul h_step_40777 aux_sym_7472 (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.aux_sym_9065 ^ 4 * ((Y : ℝ) * N') / w.aux_sym_10653 Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem le_of_number_field_alg_hom_lem (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S) (o : aux_sym_1797) (j : w.D) :
    (|(w.aux_decl_33 β).repr (u * T.aux_sym_3093 β N' o) j| : ℝ) ≤ 4 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.aux_decl_33 β).repr ((u + T.u P) * T.aux_sym_3093 β N' o) j| : ℝ) ≤ 4 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.fld_2853.of_galois_number_field_lem_11 β
  have hc1 : 1 ≤ w.aux_sym_9065 := hb.one_le
  have hc : 0 < w.aux_sym_9065 := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.aux_sym_10653 Y := aux_lt_lem_1048
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have h_step_47210 : (w.auxDef_7095 Y S : ℝ) ≤ w.aux_sym_10653 Y * S⁻¹ ^ 200 := by
    unfold AuxNs1686.auxDef_7095
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have h_step_4577 := le_of_alg_hom_lem_87 T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.aux_sym_10653 Y →
      (|(w.aux_decl_33 β).repr (x * T.aux_sym_3093 β N' o) j| : ℝ) ≤ w.aux_sym_9065 ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.aux_sym_9849 _ j).trans ?_
    have hm : ((x * T.aux_sym_3093 β N' o : 𝓞 L) : L) = (x : L) * ((T.aux_sym_3093 β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.aux_sym_3093 β N' o : 𝓞 L) : L) ≤ (K * w.aux_sym_10653 Y) * (w.aux_sym_9065 ^ 4 * ((Y : ℝ) * N') / w.aux_sym_10653 Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx h_step_4577 (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.aux_sym_10653 Y) * (w.aux_sym_9065 ^ 4 * ((Y : ℝ) * N') / w.aux_sym_10653 Y) = w.aux_sym_9065 ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.aux_sym_9065 * house ((x * T.aux_sym_3093 β N' o : 𝓞 L) : L) ≤ w.aux_sym_9065 * (w.aux_sym_9065 ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.aux_sym_9065 ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200) * w.aux_sym_10653 Y := by
    calc house (u : L) ≤ 3 * w.aux_sym_9065 ^ 2 * w.auxDef_7095 Y S := hu
      _ ≤ 3 * w.aux_sym_9065 ^ 2 * (w.aux_sym_10653 Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200) * w.aux_sym_10653 Y := by ring
  have h_step_33448 : w.aux_sym_9065 ^ 5 ≤ w.aux_sym_9065 ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_step_21260 : 0 ≤ w.aux_sym_9065 ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.aux_sym_9065 ^ 5 * (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200) = 3 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.aux_sym_10653 Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have aux_sym_10764 : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.aux_sym_10653 Y :=
        (T.number_field_fld_2 P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200) * w.aux_sym_10653 Y + S⁻¹ ^ 300 * w.aux_sym_10653 Y := add_le_add hu' aux_sym_10764
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have h_step_28065 : w.aux_sym_9065 ^ 5 * S⁻¹ ^ 300 ≤ w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 := mul_le_mul h_step_33448 hs' (by positivity) (by positivity)
    have : w.aux_sym_9065 ^ 5 * (3 * w.aux_sym_9065 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.aux_sym_9065 ^ 7 * S⁻¹ ^ 200 + w.aux_sym_9065 ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs119
