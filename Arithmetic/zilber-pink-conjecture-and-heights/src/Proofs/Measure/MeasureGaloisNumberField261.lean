module
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Galois.GaloisNumberFieldLog10
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Finset.FinsetCardSumLe17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def algHomSumDef_3 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.aux_decl_33 β c

def auxDef_10354 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.algHomSumDef_3 β θ.2)

def aux_sym_10696 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.algHomSumDef_3 β j)

end AuxNs1686

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

def algHomDef_253 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.algHomSumDef_3 β j + T.u P)

def algHomZmodFinsetDef_2 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P)

theorem zmod_finset_eq_of_alg_hom_lem (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.algHomZmodFinsetDef_2 β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.algHomZmodFinsetDef_2 β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.algHomZmodFinsetDef_2 β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', h_step_49848, h_step_42975⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', h_step_42975, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (h_step_49848 hx)).2 hm⟩

open Classical in
def algHomZmodFinsetDef (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.algHomZmodFinsetDef_2 β P n H').card + k ≤ (P : ℕ) then (T.zmod_finset_eq_of_alg_hom_lem β P n H' k h).choose else ∅

theorem card_le_of_alg_hom_lem_4 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.algHomZmodFinsetDef_2 β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold algHomZmodFinsetDef_2
  refine Finset.card_image_le.trans ?_
  simp

theorem zmod_card_eq_of_alg_hom_lem (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.algHomZmodFinsetDef β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P) ∉ T.algHomZmodFinsetDef β P n H' k := by
  have h' : (T.algHomZmodFinsetDef_2 β P n H').card + k ≤ (P : ℕ) := by
    have := T.card_le_of_alg_hom_lem_4 β P n H'
    omega
  have hoff : T.algHomZmodFinsetDef β P n H' k = (T.zmod_finset_eq_of_alg_hom_lem β P n H' k h').choose := by
    unfold algHomZmodFinsetDef
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.zmod_finset_eq_of_alg_hom_lem β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P) ∈ T.algHomZmodFinsetDef_2 β P n H' := by
    unfold algHomZmodFinsetDef_2
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem le_of_alg_hom_lem_7 (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.aux_sym_9065 ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (h_step_47210 : 1 ≤ w.auxDef_7095 Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.auxDef_7095 Y S)), f (w.auxDef_10354 β θ) ≤
      𝔼 j : w.D → Fin (w.auxDef_7095 Y S), (f (w.aux_sym_10696 β j) + f (T.algHomDef_253 β P j)) / 2 + C * w.cardDef_33 Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.aux_decl_33 β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have hr0 : 0 ≤ w.aux_sym_10653 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold AuxNs1686.cardDef_33
  set H' := w.auxDef_7095 Y S with h_step_8668
  have h_step_7167 : (1 : ℝ) ≤ H' := by exact_mod_cast h_step_47210
  have aux_sym_2871 : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.aux_decl_33 β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.aux_decl_33 β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.algHomSumDef_3 β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, AuxNs1686.algHomSumDef_3]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.algHomDef_253 β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, AuxNs1686.AuxNs6106.algHomDef_253, AuxNs1686.algHomSumDef_3]
    congr 2
    conv_lhs => rw [← (w.aux_decl_33 β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have aux_sym_903 := FinsetCardNs.card_sum_le_lem_29 H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.aux_sym_9065 * (S⁻¹ ^ 300 * w.aux_sym_10653 Y)) := by
    have hu := T.number_field_fld_2 P hP
    have hzr : ζ * w.aux_sym_10653 Y ≤ S⁻¹ ^ 300 * w.aux_sym_10653 Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.aux_sym_9065 * (S⁻¹ ^ 300 * w.aux_sym_10653 Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.fld_2853.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.auxDef_10354 β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.aux_sym_10696 β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [AuxNs1686.auxDef_10354, AuxNs1686.aux_sym_10696, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.aux_sym_10696 β j) + f (T.algHomDef_253 β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.aux_sym_10696 β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.aux_sym_10696 β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set aux_sym_7788 := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * aux_sym_7788 * M := (le_abs_self _).trans aux_sym_903
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have aux_sym_5555 : (B - B') / (2 * (H' * M)) ≤ C * aux_sym_7788 / H' := by
    rw [div_le_div_iff₀ (by positivity) aux_sym_2871]
    have := mul_le_mul_of_nonneg_right habs aux_sym_2871.le
    nlinarith
  have aux_sym_3657 : C * aux_sym_7788 / H' ≤ C * ((Fintype.card w.D : ℝ) * w.aux_sym_9065 * S⁻¹ ^ 300 * w.aux_sym_10653 Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ aux_sym_2871.le
    linarith [hT]
  linarith

private theorem eq_of_alg_hom_lem_19 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.aux_decl_33 β).repr (w.algHomSumDef_3 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold AuxNs1686.algHomSumDef_3
  exact congrFun ((w.aux_decl_33 β).repr_sum_self _) c

open Classical in
theorem zmod_finset_le_of_alg_hom_lem (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (h_step_47210 : 1 ≤ H') (hc : 1 ≤ w.aux_sym_9065) (h_step_43303 : (2 * w.aux_sym_9065 ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have h_step_32314 : P ∈ w.aux_sym_5458 := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.aux_decl_33 β).index_nonempty
  have h_step_7167 : (1 : ℝ) ≤ H' := by exact_mod_cast h_step_47210
  have hc3 : 1 ≤ w.aux_sym_9065 ^ 3 := one_le_pow₀ hc
  have hcc : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.aux_sym_9065 ^ 3 * H' := by nlinarith
  have h_step_24984 : 2 * w.aux_sym_9065 ^ 3 * H' ≤ (2 * w.aux_sym_9065 ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have h_step_48306 : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.aux_sym_9065 ≤ 2 * w.aux_sym_9065 ^ 3 * H' := by nlinarith
    linarith [T.fld_110]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.aux_sym_120 P n (w.auxDef_10354 β (b, j)) : ℤ) : ZMod P) = ((T.aux_sym_120 P n (w.auxDef_10354 β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' aux_sym_446
    have hι : w.ι P h_step_32314 (T.aux_sym_118 (w.auxDef_10354 β (b, j))) = w.ι P h_step_32314 (T.aux_sym_118 (w.auxDef_10354 β (b, j'))) := by
      rw [T.aux_eq_lem_2407 hIn hP hn, T.aux_eq_lem_2407 hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)) aux_sym_446
      simpa only [map_intCast] using this
    have aux_sym_10268 : T.aux_sym_118 (w.auxDef_10354 β (b, j)) - T.aux_sym_118 (w.auxDef_10354 β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') := by
      cases b <;> simp only [AuxNs1686.AuxNs6106.aux_sym_118, AuxNs1686.auxDef_10354, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P h_step_32314 ((T.m₀ : 𝓞 L) * (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j')) = 0 := by
      rw [← aux_sym_10268, map_sub, hι, sub_self]
    have hx : w.aux_sym_3555 P 1 (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.aux_iff_lem_32 h_step_32314, w.zmod_eq_lem_144 h_step_32314] at h
        have h_step_37899 := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at h_step_37899
        have := Nat.le_of_dvd T.fld_1166 h_step_37899
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.aux_iff_lem_32 h_step_32314 _).1 h
    by_contra aux_sym_8036
    have hx0 : w.algHomSumDef_3 β j - w.algHomSumDef_3 β j' ≠ 0 := by
      intro h0
      apply aux_sym_8036
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.aux_decl_33 β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, eq_of_alg_hom_lem_19, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.norm_lem_7 h_step_32314 hx
    have h_step_28807 : Algebra.norm ℤ (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have h_step_39703 : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.algHomSumDef_3 β j - w.algHomSumDef_3 β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd h_step_28807
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have h_step_36023 : ∀ c, |(((w.aux_decl_33 β).repr (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, eq_of_alg_hom_lem_19, eq_of_alg_hom_lem_19]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.aux_decl_33 β).repr (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') c : ℤ) : ℝ)| ≤ w.aux_sym_9065 * H' := by
      calc ∑ c, |(((w.aux_decl_33 β).repr (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => h_step_36023 c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.aux_sym_9065 * H' := mul_le_mul_of_nonneg_right w.fld_2853.aux_sym_2988 (by linarith)
    have h_step_6378 : NumberField.house ((w.algHomSumDef_3 β j - w.algHomSumDef_3 β j' : 𝓞 L) : L) ≤ 2 * w.aux_sym_9065 ^ 3 * H' := by
      have h1 := (w.fld_2853.house β (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j')).2
      have h2 : w.aux_sym_9065 * ∑ c, |(((w.aux_decl_33 β).repr (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j') c : ℤ) : ℝ)| ≤ w.aux_sym_9065 * (w.aux_sym_9065 * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.aux_sym_9065 * (w.aux_sym_9065 * H') ≤ 2 * w.aux_sym_9065 ^ 3 * H' := by nlinarith
      linarith
    have aux_sym_5406 := pow_le_pow_left₀ (NumberField.house_nonneg _) h_step_6378 (Fintype.card w.D)
    have hN := number_field_ideal_le_lem_2 (w.aux_decl_33 β) (w.algHomSumDef_3 β j - w.algHomSumDef_3 β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have aux_sym_5336 : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.aux_sym_120 P n (w.auxDef_10354 β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := aux_sym_5336 true
    have := aux_sym_5336 false
    omega
  have aux_sym_5406 : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ h_step_7167 (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.aux_sym_120 P n (w.auxDef_10354 β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
