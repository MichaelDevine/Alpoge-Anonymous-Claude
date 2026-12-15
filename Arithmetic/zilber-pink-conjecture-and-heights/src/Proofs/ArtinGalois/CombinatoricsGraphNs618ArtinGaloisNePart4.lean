module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois842
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2
public import Proofs.WittSubspace.AnalyticZeroFreeInfPlace32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}

theorem artin_galois_ne_zero_lem_690 [NeZero Y] : 0 < w.cardDef_120 Y := by
  unfold CombinatoricsGraphNs232.cardDef_120
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem artin_galois_ne_zero_lem_316 (T : w.ArtinGaloisNs2816 ω Y ζ) [NeZero Y] (hc : 0 < w.artinGaloisDef_1328) :
    house ((T.H : L)⁻¹) ≤ w.artinGaloisDef_1328 / w.cardDef_120 Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.cardDef_120 Y := artin_galois_ne_zero_lem_690
  have hH : ∀ φ : L →+* ℂ, w.cardDef_120 Y / w.artinGaloisDef_1328 ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [AnalyticZeroFree.norm_le_lem_936 (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem artin_galois_le_lem_66 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : towerBound) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.artinGaloisDef_1328 ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 β
  have hj : ∀ j, (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.U' β N' o) j = ((T.artinGaloisDef_460 β N' o j).val : ℤ) := artin_galois_eq_lem_6138 _ _ _
    have e2 : (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.U β N' o) j = ((T.artinGaloisDef_634 β N' o j).val : ℤ) := artin_galois_eq_lem_6138 _ _ _
    have h1 : ((T.artinGaloisDef_460 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.artinGaloisDef_460 β N' o j)
    have h2 : ((T.artinGaloisDef_634 β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.artinGaloisDef_634 β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.artinGaloisDef_460 β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.artinGaloisDef_634 β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.inf_place_exp_le_lem_6 _).trans ?_
  calc w.artinGaloisDef_1328 * ∑ j, (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.artinGaloisDef_1328 * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.artinGaloisDef_1328 ^ 2 * ((Y : ℝ) * N') := by ring

theorem artin_galois_le_lem_3530 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : towerBound) :
    house ((T.IsArtinGaloisLtPred22 β N' o : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 ^ 4 * ((Y : ℝ) * N') / w.cardDef_120 Y := by
  classical
  have hb := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 β
  have hc : 0 < w.artinGaloisDef_1328 := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.cardDef_120 Y := artin_galois_ne_zero_lem_690
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.artinGaloisDef_1328 ^ 4 * ((Y : ℝ) * N') / w.cardDef_120 Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨h_mem_hyp_3154, h_ne_zero_hyp_280⟩ := artin_galois_ne_zero_lem_316 T hc
  unfold CombinatoricsGraphNs232.ArtinGaloisNs2816.IsArtinGaloisLtPred22
  split_ifs with h_step_hyp_42908
  · have hspec := h_step_hyp_42908.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((h_step_hyp_42908.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((h_step_hyp_42908.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ h_ne_zero_hyp_280 ((h_step_hyp_42908.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have core_arithmetic_prop_lem_2620 : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.prop_fld_100 (artin_galois_le_lem_66 T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.artinGaloisDef_1328 / w.cardDef_120 Y) * (w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul h_mem_hyp_3154 core_arithmetic_prop_lem_2620 (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.artinGaloisDef_1328 ^ 4 * ((Y : ℝ) * N') / w.cardDef_120 Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem abs_le_of_prime_lem_6 (T : w.ArtinGaloisNs2816 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S) (o : towerBound) (j : w.D) :
    (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (u * T.IsArtinGaloisLtPred22 β N' o) j| : ℝ) ≤ 4 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr ((u + T.u P) * T.IsArtinGaloisLtPred22 β N' o) j| : ℝ) ≤ 4 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 β
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := hb.one_le
  have hc : 0 < w.artinGaloisDef_1328 := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.cardDef_120 Y := artin_galois_ne_zero_lem_690
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have h_lt_hyp_1960 : (w.artinGaloisDef_842 Y S : ℝ) ≤ w.cardDef_120 Y * S⁻¹ ^ 200 := by
    unfold CombinatoricsGraphNs232.artinGaloisDef_842
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have h_step_hyp_5208 := artin_galois_le_lem_3530 T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.cardDef_120 Y →
      (|(w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (x * T.IsArtinGaloisLtPred22 β N' o) j| : ℝ) ≤ w.artinGaloisDef_1328 ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.sum_le_lem_1390 _ j).trans ?_
    have hm : ((x * T.IsArtinGaloisLtPred22 β N' o : 𝓞 L) : L) = (x : L) * ((T.IsArtinGaloisLtPred22 β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.IsArtinGaloisLtPred22 β N' o : 𝓞 L) : L) ≤ (K * w.cardDef_120 Y) * (w.artinGaloisDef_1328 ^ 4 * ((Y : ℝ) * N') / w.cardDef_120 Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx h_step_hyp_5208 (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.cardDef_120 Y) * (w.artinGaloisDef_1328 ^ 4 * ((Y : ℝ) * N') / w.cardDef_120 Y) = w.artinGaloisDef_1328 ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.artinGaloisDef_1328 * house ((x * T.IsArtinGaloisLtPred22 β N' o : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.artinGaloisDef_1328 ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200) * w.cardDef_120 Y := by
    calc house (u : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S := hu
      _ ≤ 3 * w.artinGaloisDef_1328 ^ 2 * (w.cardDef_120 Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200) * w.cardDef_120 Y := by ring
  have h_le_hyp_9398 : w.artinGaloisDef_1328 ^ 5 ≤ w.artinGaloisDef_1328 ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_eq_hyp_3754 : 0 ≤ w.artinGaloisDef_1328 ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.artinGaloisDef_1328 ^ 5 * (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200) = 3 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.cardDef_120 Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have mvpoly_poly_ideal_exists_lem_42 : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.cardDef_120 Y :=
        (T.prop_fld_808 P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200) * w.cardDef_120 Y + S⁻¹ ^ 300 * w.cardDef_120 Y := add_le_add hu' mvpoly_poly_ideal_exists_lem_42
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have h_step_hyp_31818 : w.artinGaloisDef_1328 ^ 5 * S⁻¹ ^ 300 ≤ w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 := mul_le_mul h_le_hyp_9398 hs' (by positivity) (by positivity)
    have : w.artinGaloisDef_1328 ^ 5 * (3 * w.artinGaloisDef_1328 ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 + w.artinGaloisDef_1328 ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1616
