import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem abelian_heights_eq_lem_2368 (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem complex_analytic_ne_zero_lem {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem abelian_heights_ne_zero_lem_38 (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← abelian_heights_eq_lem_2368]
  exact complex_analytic_ne_zero_lem (X_sub_C_ne_zero a)

private theorem abelian_heights_eq_zero_lem_10 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) {F : Type} [Field F]
    [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F) {c : k} (hc : c ≠ 0) {v : F} (core_arithmetic_eq_lem_15176 : P.suppSumProdDef 1 v) :
    P.nat_deg_exists_lem (algebraMap k F c + v) = 0 := by
  have h0 : P.suppSumProdDef 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.artin_galois_eq_lem_1500 hC c) (P.sum_mem_lem_1812 (by norm_num) core_arithmetic_eq_lem_15176)
  have coeff_ne_zero_of_val_lem : algebraMap k F c + v ≠ 0 := by
    intro h
    have h_exp_le_hyp_16 : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.abs_eq_zero_lem_240 hC
    rw [h_exp_le_hyp_16]
    exact P.matrix_linear_eq_lem_9004 hM core_arithmetic_eq_lem_15176
  rcases h0 with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  by_contra h1
  have IsSumExistsPred28 : P.suppSumProdDef 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.matrix_linear_eq_lem_4472 hM hA IsSumExistsPred28 core_arithmetic_eq_lem_15176
  rw [add_sub_cancel_right] at hsub
  exact hc (P.abs_eq_zero_lem_240 hC hsub)

private theorem matrix_linear_eq_lem_3540 (hD : ArtinGaloisStruct336) {F : Type} [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (P : Place k F) : ∃ z : F, P.nat_deg_exists_lem z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold Place.nat_deg_exists_lem
  simp only [hmem, ↓reduceIte]
  unfold Place.IsIdealAbsExistsPred6
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have matrix_linear_le_lem_796 : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero matrix_linear_le_lem_796))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [MatrixLinearNs232 k (RatFunc k)]

private theorem abelian_heights_eq_lem_2990 (hM : ArtinGaloisStruct316) (P : Place k (RatFunc k)) (s : Multiset k) :
    P.nat_deg_exists_lem (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.artin_galois_eq_zero_lem_10 hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (complex_analytic_ne_zero_lem (X_sub_C_ne_zero a)) (complex_analytic_ne_zero_lem hs),
      abelian_heights_eq_lem_2368, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem abelian_heights_eq_lem_1396 (hM : ArtinGaloisStruct316) (P : Place k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.nat_deg_exists_lem f = P.nat_deg_exists_lem (algebraMap k[X] (RatFunc k) f.num) -
      P.nat_deg_exists_lem (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.sum_prod_ne_zero_lem_10 hM (complex_analytic_ne_zero_lem (RatFunc.num_ne_zero hf))
    (complex_analytic_ne_zero_lem (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem abelian_heights_eq_lem_936 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.nat_deg_exists_lem (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (complex_analytic_ne_zero_lem (C_ne_zero.mpr hl)) (complex_analytic_ne_zero_lem hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    abelian_heights_eq_lem_2990 hM P]

private theorem abelian_heights_dvd_lem_116 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (P : Place k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.nat_deg_exists_lem f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [abelian_heights_eq_lem_1396 hM P hf, abelian_heights_eq_lem_936 hM hC P (RatFunc.num_ne_zero hf),
    abelian_heights_eq_lem_936 hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem abelian_heights_eq_lem_240 (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296)
    (P Q : Place k (RatFunc k))
    (h : ∀ a : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have h_step_hyp_30152 : ∀ f : RatFunc k, f ≠ 0 → P.nat_deg_exists_lem f = Q.nat_deg_exists_lem f := by
    intro f hf
    rw [abelian_heights_eq_lem_1396 hM P hf, abelian_heights_eq_lem_1396 hM Q hf,
      abelian_heights_eq_lem_936 hM hC P (RatFunc.num_ne_zero hf),
      abelian_heights_eq_lem_936 hM hC P (RatFunc.denom_ne_zero f),
      abelian_heights_eq_lem_936 hM hC Q (RatFunc.num_ne_zero hf),
      abelian_heights_eq_lem_936 hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply Place.matrix_linear_eq_lem_12806
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.matrix_linear_iff_lem_570 hf, Q.matrix_linear_iff_lem_570 hf, h_step_hyp_30152 f hf]

private theorem abelian_heights_eq_lem_1826 (hD : ArtinGaloisStruct336) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) (P : Place k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := matrix_linear_eq_lem_3540 hD P
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [P.artin_galois_eq_zero_lem_4] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.suppSumProdDef 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.matrix_linear_eq_lem_4472 hM hA hX (P.artin_galois_eq_lem_1500 hC b) with h | h
      · exact absurd h (abelian_heights_ne_zero_lem_38 b)
      · exact h
    have hex : ∃ a : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := abelian_heights_dvd_lem_116 hM hC P 0 (fun a => by rw [core_arithmetic_eq_lem_7230 a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have h_norm_ne_hyp : ∀ b : k, b ≠ a → P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact abelian_heights_eq_zero_lem_10 hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.nat_deg_exists_lem z := by
      refine abelian_heights_dvd_lem_116 hM hC P _ (fun b => ?_) h_step_hyp_21172
      by_cases hb : b = a
      · rw [hb]
      · rw [h_norm_ne_hyp b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact h_norm_ne_hyp b hb
  · right
    have h_step_hyp_61424 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.nat_deg_exists_lem (RatFunc.X : RatFunc k) < 0 := by
      rw [P.matrix_linear_iff_lem_570 h_step_hyp_61424] at hX
      omega
    have core_arithmetic_eq_lem_7230 : ∀ b : k, P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.nat_deg_exists_lem (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.suppSumProdDef 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.suppSumProdDef 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.artin_galois_eq_lem_9850 hM h_step_hyp_61424]; omega)
        simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have coeff_ne_zero_of_val_lem : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact abelian_heights_ne_zero_lem_38 b heq
      rw [heq, hM k _ P _ _ h_step_hyp_61424 coeff_ne_zero_of_val_lem, abelian_heights_eq_zero_lem_10 hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.nat_deg_exists_lem (RatFunc.X : RatFunc k) ∣ P.nat_deg_exists_lem z :=
      abelian_heights_dvd_lem_116 hM hC P _ (fun b => by rw [core_arithmetic_eq_lem_7230 b]) h_step_hyp_21172
    rw [hz] at hdvd
    have hle : -P.nat_deg_exists_lem (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [core_arithmetic_eq_lem_7230 b]
    omega

end Rat

private noncomputable def primeSpectrumIdealDef_8 (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem val_le_lem_284 (a c : k) :
    (primeSpectrumIdealDef_8 a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem val_lt_lem_288 (a : k) :
    (primeSpectrumIdealDef_8 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← abelian_heights_eq_lem_2368, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem val_le_lem_60 (a : k) :
    ¬ (primeSpectrumIdealDef_8 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (abelian_heights_ne_zero_lem_38 a)), inv_inv]
  exact val_lt_lem_288 a

private noncomputable def abelianHeightsDef_778 (a : k) : Place k (RatFunc k) where
  R := ((primeSpectrumIdealDef_8 a).valuation (RatFunc k)).valuationSubring
  prop_fld_770 c := val_le_lem_284 a c
  ne_top h := val_le_lem_60 a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((primeSpectrumIdealDef_8 a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def abelianHeightsDef_558 : Place k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  prop_fld_770 c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section h_step_hyp_45082

variable [MatrixLinearNs232 k (RatFunc k)] [IsAlgClosed k]

private theorem abelian_heights_eq_lem_1536 (hD : ArtinGaloisStruct336) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) (P : Place k (RatFunc k)) {a : k}
    (ha : P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases abelian_heights_eq_lem_1826 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have prop_fld_1970 : a = a' := by
      by_contra coeff_ne_zero_of_val_lem
      rw [h a] at ha
      simp [coeff_ne_zero_of_val_lem] at ha
    subst prop_fld_1970
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem abelian_heights_eq_lem_1140 (hD : ArtinGaloisStruct336) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) (P : Place k (RatFunc k)) (hX : P.nat_deg_exists_lem (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases abelian_heights_eq_lem_1826 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem abelian_heights_eq_lem_2650 (hD : ArtinGaloisStruct336) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) (a : k) :
    (abelianHeightsDef_778 a).nat_deg_exists_lem (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (abelianHeightsDef_778 a).suppSumProdDef 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (abelianHeightsDef_778 a) _).mp (val_lt_lem_288 a).le
  have hinv : ¬ (abelianHeightsDef_778 a).suppSumProdDef 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    val_le_lem_60 a ((hR k _ (abelianHeightsDef_778 a) _).mpr h)
  have coeff_ne_zero_of_val_lem := abelian_heights_ne_zero_lem_38 a
  rw [(abelianHeightsDef_778 a).matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem] at hmem
  rw [(abelianHeightsDef_778 a).matrix_linear_iff_lem_570 (inv_ne_zero coeff_ne_zero_of_val_lem), (abelianHeightsDef_778 a).artin_galois_eq_lem_9850 hM coeff_ne_zero_of_val_lem] at hinv
  rcases abelian_heights_eq_lem_1826 hD hM hA hC hR (abelianHeightsDef_778 a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem abelian_heights_prop_lem_206 (hD : ArtinGaloisStruct336) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hR : ArtinGaloisStruct296) : (abelianHeightsDef_558 (k := k)).nat_deg_exists_lem RatFunc.X = -1 := by
  have hX : ¬ (abelianHeightsDef_558 (k := k)).suppSumProdDef 0 RatFunc.X := fun h => by
    have hm := (hR k _ abelianHeightsDef_558 _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases abelian_heights_eq_lem_1826 hD hM hA hC hR (abelianHeightsDef_558 (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end h_step_hyp_45082

theorem abelian_heights_eq_lem_2704 : IsArtinGaloisEqPred1168 := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases abelian_heights_eq_lem_1826 hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨abelianHeightsDef_778 a, abelian_heights_eq_lem_2650 hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply abelian_heights_eq_lem_240 hM hC hR
    intro b
    rw [abelian_heights_eq_lem_1536 hD hM hA hC hR Q hQ b,
      abelian_heights_eq_lem_1536 hD hM hA hC hR (abelianHeightsDef_778 a) (abelian_heights_eq_lem_2650 hD hM hA hC hR a) b]
  · refine ⟨abelianHeightsDef_558, abelian_heights_prop_lem_206 hD hM hA hC hR, fun Q hQ => ?_⟩
    apply abelian_heights_eq_lem_240 hM hC hR
    intro b
    rw [abelian_heights_eq_lem_1140 hD hM hA hC hR Q hQ b,
      abelian_heights_eq_lem_1140 hD hM hA hC hR abelianHeightsDef_558 (abelian_heights_prop_lem_206 hD hM hA hC hR) b]

end Arithmetic2.CoreArithmeticNs3662
