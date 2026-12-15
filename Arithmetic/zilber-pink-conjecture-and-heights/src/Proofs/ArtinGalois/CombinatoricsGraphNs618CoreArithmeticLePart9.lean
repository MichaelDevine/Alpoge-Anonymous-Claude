module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart22
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs16
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs1272
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_le_lem_6044 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zmod_eq_lem_74 {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem card_le_lem_56 (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.sumDef_290 β j = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold CombinatoricsGraphNs232.sumDef_290 core_arithmetic_iff_lem_206
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.card_le_lem_210 β _

end ArtinGaloisNs1272

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

theorem artin_galois_le_of_prime_card_lem (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328) (hζ : ζ ≤ S⁻¹ ^ 300) (h_lt_hyp_1960 : 1 ≤ w.artinGaloisDef_842 Y S)
    (j : w.D → Fin (w.artinGaloisDef_842 Y S)) :
    NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ∧
      NumberField.house ((w.sumDef_290 β j - T.u P : 𝓞 L) : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S := by
  have hr : 0 ≤ w.cardDef_120 Y := by unfold CombinatoricsGraphNs232.cardDef_120; positivity
  have hfl : w.cardDef_120 Y * S⁻¹ ^ 200 < (w.artinGaloisDef_842 Y S : ℝ) + 1 := by
    unfold CombinatoricsGraphNs232.artinGaloisDef_842; exact Nat.lt_floor_add_one _
  have h_le_hyp_1782 : (1 : ℝ) ≤ w.artinGaloisDef_842 Y S := by exact_mod_cast h_lt_hyp_1960
  have h_step_hyp_60012 : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have h_integrable_hyp_6 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_mem_hyp_3180 : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one h_step_hyp_60012 h_integrable_hyp_6 (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.artinGaloisDef_842 Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.cardDef_120 Y := T.prop_fld_808 P hP
      _ ≤ S⁻¹ ^ 300 * w.cardDef_120 Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.cardDef_120 Y := mul_le_mul_of_nonneg_right h_mem_hyp_3180 hr
      _ ≤ (w.artinGaloisDef_842 Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.artinGaloisDef_842 Y S := by linarith
  have matrix_eq_zero_lem_168 := ArtinGaloisNs1272.card_le_lem_56 w β j
  push_cast at matrix_eq_zero_lem_168
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  have hcd : w.artinGaloisDef_1328 * Fintype.card w.D ≤ w.artinGaloisDef_1328 * w.artinGaloisDef_1328 := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L) ≤ 2 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S := by
    calc NumberField.house ((w.sumDef_290 β j : 𝓞 L) : L) ≤ w.artinGaloisDef_1328 * Fintype.card w.D * ((w.artinGaloisDef_842 Y S : ℝ) + 1) := matrix_eq_zero_lem_168
      _ ≤ (w.artinGaloisDef_1328 * w.artinGaloisDef_1328) * (2 * w.artinGaloisDef_842 Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S := by ring
  have norm_le_lem_26 : 2 ≤ w.artinGaloisDef_1328 ^ 2 := by nlinarith
  have h_le_hyp_11060 : 2 * (w.artinGaloisDef_842 Y S : ℝ) ≤ w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S :=
    mul_le_mul_of_nonneg_right norm_le_lem_26 (by linarith)
  have h_le_hyp_14576 : 0 ≤ w.artinGaloisDef_1328 ^ 2 * (w.artinGaloisDef_842 Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.sumDef_290 β j - T.u P : 𝓞 L) : L) = ((w.sumDef_290 β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := ArtinGaloisNs1272.core_arithmetic_le_lem_6044 ((w.sumDef_290 β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem artin_galois_prop_of_prime_card_lem_22 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_hyp_31808 : Y < (P : ℕ))
    (h_step_hyp_49020 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)} (hE : w.CombinatoricsGraphNs150 P n (CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N') E (T.V β N'))
    (hτ : w.cardDef_68 S P n Y N' ≤ 1) (h_lt_hyp_1960 : 1 ≤ w.artinGaloisDef_842 Y S) (h3 : 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y)
    (h_le_hyp_12056 : (2 * w.artinGaloisDef_1328 ^ 3 * w.artinGaloisDef_842 Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.artinGaloisDef_842 Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (h_step_hyp_16176 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N')) ≤ S) :
    GeneralPosition.ConvexMeasureNs16 (w.core P).W' n (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) (w.artinGaloisDef_768 Y N') (T.IsPrimeCardZmodLePred β P n (w.artinGaloisDef_842 Y S) k)
      (w.logDef_14 S P n Y N') (w.IsCardLePred22 Y S) (1 / (w.artinGaloisDef_842 Y S : ℝ)) S
      (w.IsAbsEventuallyPred10 β (H' := w.artinGaloisDef_842 Y S)) (w.galoisPrimeDef_2 β (H' := w.artinGaloisDef_842 Y S)) (T.primeZmodPrimeDef_4 β P (H' := w.artinGaloisDef_842 Y S))
      (T.idealIdealDef P n) (T.ConvexMeasureSitesNs β N') := by
  have h0 : 0 < w.artinGaloisDef_842 Y S := h_lt_hyp_1960
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have h_step_hyp_3190 : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have h_step_hyp_6826 := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S) =>
    T.artin_galois_prop_of_prime_zmod_lem_24 β hIn hP hn hY hN h_step_hyp_31808 h_step_hyp_49020 hQ hS hc hζ hE hτ hu
  have polynomial_rings_eq_lem_5442 : ∀ u : 𝓞 L, ((T.idealIdealDef P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.idealIdealDef P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.zmod_eq_lem_774 hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have h_step_hyp_16250 : ∀ u : 𝓞 L, ((T.idealIdealDef P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.idealIdealDef P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := ArtinGaloisNs1272.zmod_eq_lem_74 hdP (polynomial_rings_eq_lem_5442 u)
    rwa [ZMod.natCast_self, add_zero] at e
  have h_step_hyp_17288 : ∀ u : 𝓞 L, ((T.idealIdealDef P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.idealIdealDef P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := ArtinGaloisNs1272.zmod_eq_lem_74 h_step_hyp_3190 (polynomial_rings_eq_lem_5442 u)
    push_cast
    exact e
  have h_step_hyp_34716 : ∀ j : w.D → Fin (w.artinGaloisDef_842 Y S), Nonempty (ConvexMeasureNs1686 (w.core P).W' n
      (T.idealIdealDef P n (false, w.sumDef_290 β j - T.u P)) (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) (w.artinGaloisDef_768 Y N')
      (T.ConvexMeasureSitesNs β N' (false, w.sumDef_290 β j - T.u P)) (T.ConvexMeasureSitesNs β N' (true, w.sumDef_290 β j)) (w.logDef_14 S P n Y N')) := by
    intro j
    have e := h_step_hyp_6826 _ (T.artin_galois_le_of_prime_card_lem β hP hS hc1 hd hζ h_lt_hyp_1960 j).2
    rwa [sub_add_cancel] at e
  refine
    { val_fld_5632 := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      val_fld_4728 := ⟨fun _ => ⟨0, h0⟩⟩
      statement_type_bridge := ?_, edge := ?_, coreArithmeticDef_324 := ?_, law := ?_, atom := ?_, off := ?_, prop_fld_622 := ?_, prop_fld_172 := ?_ }
  · intro j
    have e := h_step_hyp_16250 (w.sumDef_290 β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact h_step_hyp_6826 _ (T.artin_galois_le_of_prime_card_lem β hP hS hc1 hd hζ h_lt_hyp_1960 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.idealIdealDef P n (false, w.sumDef_290 β j), T.ConvexMeasureSitesNs β N' (true, w.sumDef_290 β j + T.u P), rfl,
        Or.inl (h_step_hyp_6826 _ (T.artin_galois_le_of_prime_card_lem β hP hS hc1 hd hζ h_lt_hyp_1960 j).1)⟩
    | true =>
      exact ⟨T.idealIdealDef P n (false, w.sumDef_290 β j - T.u P), T.ConvexMeasureSitesNs β N' (false, w.sumDef_290 β j - T.u P),
        (h_step_hyp_16250 (w.sumDef_290 β j)).symm, Or.inr (h_step_hyp_34716 j)⟩
  · intro f C hf
    exact T.artin_galois_prop_of_prime_abs_lem β hIn hP hS hc hζ h_lt_hyp_1960 f C hf
  · intro c
    exact T.card_zmod_le_of_prime_lem β hIn hP hn h_lt_hyp_1960 (by linarith) h_le_hyp_12056 c
  · intro θ
    exact (T.zmod_prop_of_prime_card_lem_2 β P n (w.artinGaloisDef_842 Y S) k hk).2 θ
  · intro l
    exact (T.log_sqrt_le_lem_48 (w.core P).W' β hY hN l).trans h_step_hyp_16176
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.idealIdealDef P n (false, w.sumDef_290 β j), T.ConvexMeasureSitesNs β N' (true, w.sumDef_290 β j + T.u P),
        Or.inl ⟨rfl, h_step_hyp_6826 _ (T.artin_galois_le_of_prime_card_lem β hP hS hc1 hd hζ h_lt_hyp_1960 j).1⟩⟩
    | true =>
      exact ⟨T.idealIdealDef P n (false, w.sumDef_290 β j - T.u P), T.ConvexMeasureSitesNs β N' (false, w.sumDef_290 β j - T.u P),
        Or.inr ⟨(h_step_hyp_17288 (w.sumDef_290 β j)).symm, h_step_hyp_34716 j⟩⟩

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
