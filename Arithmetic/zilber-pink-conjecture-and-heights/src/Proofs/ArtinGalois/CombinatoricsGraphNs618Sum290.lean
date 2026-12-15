module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois842
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs106AbsSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def sumDef_290 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem β c

def IsAbsEventuallyPred10 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.sumDef_290 β θ.2)

def galoisPrimeDef_2 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.sumDef_290 β j)

end CombinatoricsGraphNs232

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

def primeZmodPrimeDef_4 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.sumDef_290 β j + T.u P)

def IsPrimeDisjointCardExistsPred (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P)

theorem disjoint_card_eq_of_prime_lem (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.IsPrimeDisjointCardExistsPred β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.IsPrimeDisjointCardExistsPred β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.IsPrimeDisjointCardExistsPred β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', h_step_hyp_56322, h_coeff_hyp_74⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', h_coeff_hyp_74, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (h_step_hyp_56322 hx)).2 hm⟩

open Classical in
def IsPrimeCardZmodLePred (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.IsPrimeDisjointCardExistsPred β P n H').card + k ≤ (P : ℕ) then (T.disjoint_card_eq_of_prime_lem β P n H' k h).choose else ∅

theorem card_le_of_prime_lem_14 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.IsPrimeDisjointCardExistsPred β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold IsPrimeDisjointCardExistsPred
  refine Finset.card_image_le.trans ?_
  simp

theorem zmod_prop_of_prime_card_lem_2 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.IsPrimeCardZmodLePred β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P) ∉ T.IsPrimeCardZmodLePred β P n H' k := by
  have h' : (T.IsPrimeDisjointCardExistsPred β P n H').card + k ≤ (P : ℕ) := by
    have := T.card_le_of_prime_lem_14 β P n H'
    omega
  have hoff : T.IsPrimeCardZmodLePred β P n H' k = (T.disjoint_card_eq_of_prime_lem β P n H' k h').choose := by
    unfold IsPrimeCardZmodLePred
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.disjoint_card_eq_of_prime_lem β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P) ∈ T.IsPrimeDisjointCardExistsPred β P n H' := by
    unfold IsPrimeDisjointCardExistsPred
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem artin_galois_prop_of_prime_abs_lem (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.artinGaloisDef_1328 ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (h_lt_hyp_1960 : 1 ≤ w.artinGaloisDef_842 Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S)), f (w.IsAbsEventuallyPred10 β θ) ≤
      𝔼 j : w.D → Fin (w.artinGaloisDef_842 Y S), (f (w.galoisPrimeDef_2 β j) + f (T.primeZmodPrimeDef_4 β P j)) / 2 + C * w.IsCardLePred22 Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.matrix_linear_eq_of_mvpoly_poly_lem β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have hr0 : 0 ≤ w.cardDef_120 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold CombinatoricsGraphNs232.IsCardLePred22
  set H' := w.artinGaloisDef_842 Y S with h_step_hyp_9856
  have h_le_hyp_1942 : (1 : ℝ) ≤ H' := by exact_mod_cast h_lt_hyp_1960
  have prop_fld_520 : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.matrix_linear_eq_of_mvpoly_poly_lem β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.sumDef_290 β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, CombinatoricsGraphNs232.sumDef_290]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.primeZmodPrimeDef_4 β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, CombinatoricsGraphNs232.ArtinGaloisNs2816.primeZmodPrimeDef_4, CombinatoricsGraphNs232.sumDef_290]
    congr 2
    conv_lhs => rw [← (w.matrix_linear_eq_of_mvpoly_poly_lem β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have prod_prop_lem := CombinatoricsGraphNs106.card_abs_sum_le_lem_18 H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.artinGaloisDef_1328 * (S⁻¹ ^ 300 * w.cardDef_120 Y)) := by
    have hu := T.prop_fld_808 P hP
    have hzr : ζ * w.cardDef_120 Y ≤ S⁻¹ ^ 300 * w.cardDef_120 Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.artinGaloisDef_1328 * (S⁻¹ ^ 300 * w.cardDef_120 Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.val_fld_6436.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.IsAbsEventuallyPred10 β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.galoisPrimeDef_2 β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [CombinatoricsGraphNs232.IsAbsEventuallyPred10, CombinatoricsGraphNs232.galoisPrimeDef_2, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.galoisPrimeDef_2 β j) + f (T.primeZmodPrimeDef_4 β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.galoisPrimeDef_2 β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.galoisPrimeDef_2 β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set polynomialRingsDef_896 := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * polynomialRingsDef_896 * M := (le_abs_self _).trans prod_prop_lem
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have linear_recurrence_eq_lem_500 : (B - B') / (2 * (H' * M)) ≤ C * polynomialRingsDef_896 / H' := by
    rw [div_le_div_iff₀ (by positivity) prop_fld_520]
    have := mul_le_mul_of_nonneg_right habs prop_fld_520.le
    nlinarith
  have linear_recurrence_eq_lem_320 : C * polynomialRingsDef_896 / H' ≤ C * ((Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 * S⁻¹ ^ 300 * w.cardDef_120 Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ prop_fld_520.le
    linarith [hT]
  linarith

private theorem artin_galois_eq_lem_786 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold CombinatoricsGraphNs232.sumDef_290
  exact congrFun ((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr_sum_self _) c

open Classical in
theorem card_zmod_le_of_prime_lem (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (h_lt_hyp_1960 : 1 ≤ H') (hc : 1 ≤ w.artinGaloisDef_1328) (h_le_hyp_12056 : (2 * w.artinGaloisDef_1328 ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.matrix_linear_eq_of_mvpoly_poly_lem β).index_nonempty
  have h_le_hyp_1942 : (1 : ℝ) ≤ H' := by exact_mod_cast h_lt_hyp_1960
  have hc3 : 1 ≤ w.artinGaloisDef_1328 ^ 3 := one_le_pow₀ hc
  have hcc : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.artinGaloisDef_1328 ^ 3 * H' := by nlinarith
  have h_le_hyp_6960 : 2 * w.artinGaloisDef_1328 ^ 3 * H' ≤ (2 * w.artinGaloisDef_1328 ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have h_lt_hyp_2006 : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.artinGaloisDef_1328 ≤ 2 * w.artinGaloisDef_1328 ^ 3 * H' := by nlinarith
    linarith [T.prop_fld_100]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β (b, j)) : ℤ) : ZMod P) = ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' polynomial_rings_eq_lem_148
    have hι : w.ι P h_step_hyp_36616 (T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (b, j))) = w.ι P h_step_hyp_36616 (T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (b, j'))) := by
      rw [T.artin_galois_eq_lem_1390 hIn hP hn, T.artin_galois_eq_lem_1390 hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)) polynomial_rings_eq_lem_148
      simpa only [map_intCast] using this
    have coreArithmeticDef_2740 : T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (b, j)) - T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.sumDef_290 β j - w.sumDef_290 β j') := by
      cases b <;> simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.coreArithmeticDef_22, CombinatoricsGraphNs232.IsAbsEventuallyPred10, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P h_step_hyp_36616 ((T.m₀ : 𝓞 L) * (w.sumDef_290 β j - w.sumDef_290 β j')) = 0 := by
      rw [← coreArithmeticDef_2740, map_sub, hι, sub_self]
    have hx : w.matrix_linear_exists_lem_470 P 1 (w.sumDef_290 β j - w.sumDef_290 β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.artin_galois_iff_lem_18 h_step_hyp_36616, w.zmod_le_lem_70 h_step_hyp_36616] at h
        have h_step_hyp_42908 := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at h_step_hyp_42908
        have := Nat.le_of_dvd T.val_fld_2620 h_step_hyp_42908
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.artin_galois_iff_lem_18 h_step_hyp_36616 _).1 h
    by_contra coeff_ne_zero_of_val_lem
    have hx0 : w.sumDef_290 β j - w.sumDef_290 β j' ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, artin_galois_eq_lem_786, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.artin_galois_mem_lem_360 h_step_hyp_36616 hx
    have h_step_hyp_32686 : Algebra.norm ℤ (w.sumDef_290 β j - w.sumDef_290 β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have h_abs_le_hyp_186 : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.sumDef_290 β j - w.sumDef_290 β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd h_step_hyp_32686
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have h_step_hyp_40776 : ∀ c, |(((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j - w.sumDef_290 β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, artin_galois_eq_lem_786, artin_galois_eq_lem_786]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j - w.sumDef_290 β j') c : ℤ) : ℝ)| ≤ w.artinGaloisDef_1328 * H' := by
      calc ∑ c, |(((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j - w.sumDef_290 β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => h_step_hyp_40776 c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.artinGaloisDef_1328 * H' := mul_le_mul_of_nonneg_right w.val_fld_6436.convex_measure_le_lem_1108 (by linarith)
    have h_step_hyp_7268 : NumberField.house ((w.sumDef_290 β j - w.sumDef_290 β j' : 𝓞 L) : L) ≤ 2 * w.artinGaloisDef_1328 ^ 3 * H' := by
      have h1 := (w.val_fld_6436.house β (w.sumDef_290 β j - w.sumDef_290 β j')).2
      have h2 : w.artinGaloisDef_1328 * ∑ c, |(((w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (w.sumDef_290 β j - w.sumDef_290 β j') c : ℤ) : ℝ)| ≤ w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.artinGaloisDef_1328 * (w.artinGaloisDef_1328 * H') ≤ 2 * w.artinGaloisDef_1328 ^ 3 * H' := by nlinarith
      linarith
    have deriv_coeff_nat_deg_le_lem_6 := pow_le_pow_left₀ (NumberField.house_nonneg _) h_step_hyp_7268 (Fintype.card w.D)
    have hN := ideal_norm_ideal_card_le_lem_2 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.sumDef_290 β j - w.sumDef_290 β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have linear_recurrence_eq_lem_486 : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := linear_recurrence_eq_lem_486 true
    have := linear_recurrence_eq_lem_486 false
    omega
  have deriv_coeff_nat_deg_le_lem_6 : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ h_le_hyp_1942 (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
