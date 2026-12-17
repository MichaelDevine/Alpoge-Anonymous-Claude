import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem poly_alg_hom_eq_lem_46 (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem aux_ne_zero_lem_21 {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem alg_hom_ne_zero_lem_6 (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← poly_alg_hom_eq_lem_46]
  exact aux_ne_zero_lem_21 (X_sub_C_ne_zero a)

private theorem alg_hom_eq_zero_lem (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) {F : Type} [Field F]
    [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F) {c : k} (hc : c ≠ 0) {v : F} (aux_sym_6589 : P.aux_decl_218 1 v) :
    P.aux_sym_61 (algebraMap k F c + v) = 0 := by
  have h0 : P.aux_decl_218 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.aux_sym_1816 hC c) (P.aux_lem_27824 (by norm_num) aux_sym_6589)
  have aux_sym_8036 : algebraMap k F c + v ≠ 0 := by
    intro h
    have h_step_8070 : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.eq_zero_of_alg_hom_lem_28 hC
    rw [h_step_8070]
    exact P.aux_sym_7075 hM aux_sym_6589
  rcases h0 with h | h
  · exact absurd h aux_sym_8036
  by_contra h1
  have aux_sym_1561 : P.aux_decl_218 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.aux_sym_3675 hM hA aux_sym_1561 aux_sym_6589
  rw [add_sub_cancel_right] at hsub
  exact hc (P.eq_zero_of_alg_hom_lem_28 hC hsub)

private theorem aux_eq_lem_4278 (hD : auxDef_7063) {F : Type} [Field F] [Algebra k F] [AuxNs699 k F]
    (P : aux_sym_9762 k F) : ∃ z : F, P.aux_sym_61 z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold aux_sym_9762.aux_sym_61
  simp only [hmem, ↓reduceIte]
  unfold aux_sym_9762.localRingDef_6
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have aux_sym_3753 : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero aux_sym_3753))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [AuxNs699 k (RatFunc k)]

private theorem poly_alg_hom_of_multiset_lem (hM : auxDef_6758) (P : aux_sym_9762 k (RatFunc k)) (s : Multiset k) :
    P.aux_sym_61 (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.aux_lem_603 hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (aux_ne_zero_lem_21 (X_sub_C_ne_zero a)) (aux_ne_zero_lem_21 hs),
      poly_alg_hom_eq_lem_46, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem poly_alg_hom_eq_lem_33 (hM : auxDef_6758) (P : aux_sym_9762 k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.aux_sym_61 f = P.aux_sym_61 (algebraMap k[X] (RatFunc k) f.num) -
      P.aux_sym_61 (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.aux_eq_lem_10546 hM (aux_ne_zero_lem_21 (RatFunc.num_ne_zero hf))
    (aux_ne_zero_lem_21 (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem poly_alg_hom_lem_10 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.aux_sym_61 (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (aux_ne_zero_lem_21 (C_ne_zero.mpr hl)) (aux_ne_zero_lem_21 hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    poly_alg_hom_of_multiset_lem hM P]

private theorem of_alg_hom_lem_131 (hM : auxDef_6758) (hC : algHomDef_173) (P : aux_sym_9762 k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.aux_sym_61 f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [poly_alg_hom_eq_lem_33 hM P hf, poly_alg_hom_lem_10 hM hC P (RatFunc.num_ne_zero hf),
    poly_alg_hom_lem_10 hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem eq_of_alg_hom_lem_22 (hM : auxDef_6758) (hC : algHomDef_173) (hR : auxDef_6227)
    (P Q : aux_sym_9762 k (RatFunc k))
    (h : ∀ a : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have h_step_26621 : ∀ f : RatFunc k, f ≠ 0 → P.aux_sym_61 f = Q.aux_sym_61 f := by
    intro f hf
    rw [poly_alg_hom_eq_lem_33 hM P hf, poly_alg_hom_eq_lem_33 hM Q hf,
      poly_alg_hom_lem_10 hM hC P (RatFunc.num_ne_zero hf),
      poly_alg_hom_lem_10 hM hC P (RatFunc.denom_ne_zero f),
      poly_alg_hom_lem_10 hM hC Q (RatFunc.num_ne_zero hf),
      poly_alg_hom_lem_10 hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply aux_sym_9762.aux_eq_lem_15170
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.aux_iff_lem_967 hf, Q.aux_iff_lem_967 hf, h_step_26621 f hf]

private theorem aux_sym_6341 (hD : auxDef_7063) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) (P : aux_sym_9762 k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := aux_eq_lem_4278 hD P
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    rw [P.aux_sym_210] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.aux_decl_218 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.aux_sym_3675 hM hA hX (P.aux_sym_1816 hC b) with h | h
      · exact absurd h (alg_hom_ne_zero_lem_6 b)
      · exact h
    have hex : ∃ a : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := of_alg_hom_lem_131 hM hC P 0 (fun a => by rw [aux_sym_3246 a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have h_step_14495 : ∀ b : k, b ≠ a → P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact alg_hom_eq_zero_lem hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.aux_sym_61 z := by
      refine of_alg_hom_lem_131 hM hC P _ (fun b => ?_) h_step_18726
      by_cases hb : b = a
      · rw [hb]
      · rw [h_step_14495 b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact h_step_14495 b hb
  · right
    have h_step_54353 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.aux_sym_61 (RatFunc.X : RatFunc k) < 0 := by
      rw [P.aux_iff_lem_967 h_step_54353] at hX
      omega
    have aux_sym_3246 : ∀ b : k, P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.aux_sym_61 (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.aux_decl_218 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.aux_decl_218 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.aux_eq_lem_15486 hM h_step_54353]; omega)
        simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have aux_sym_8036 : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact alg_hom_ne_zero_lem_6 b heq
      rw [heq, hM k _ P _ _ h_step_54353 aux_sym_8036, alg_hom_eq_zero_lem hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.aux_sym_61 (RatFunc.X : RatFunc k) ∣ P.aux_sym_61 z :=
      of_alg_hom_lem_131 hM hC P _ (fun b => by rw [aux_sym_3246 b]) h_step_18726
    rw [hz] at hdvd
    have hle : -P.aux_sym_61 (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [aux_sym_3246 b]
    omega

end Rat

private noncomputable def polyIdealDef_3 (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem alg_hom_le_lem_42 (a c : k) :
    (polyIdealDef_3 a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem alg_hom_lt_lem_19 (a : k) :
    (polyIdealDef_3 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← poly_alg_hom_eq_lem_46, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem alg_hom_le_lem_10 (a : k) :
    ¬ (polyIdealDef_3 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (alg_hom_ne_zero_lem_6 a)), inv_inv]
  exact alg_hom_lt_lem_19 a

private noncomputable def aux_sym_10054 (a : k) : aux_sym_9762 k (RatFunc k) where
  R := ((polyIdealDef_3 a).valuation (RatFunc k)).valuationSubring
  alg_hom_fld_13 c := alg_hom_le_lem_42 a c
  ne_top h := alg_hom_le_lem_10 a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((polyIdealDef_3 a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def aux_sym_7161 : aux_sym_9762 k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  alg_hom_fld_13 c := by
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

section h_step_39808

variable [AuxNs699 k (RatFunc k)] [IsAlgClosed k]

private theorem alg_hom_eq_lem_182 (hD : auxDef_7063) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) (P : aux_sym_9762 k (RatFunc k)) {a : k}
    (ha : P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases aux_sym_6341 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have aux_sym_9233 : a = a' := by
      by_contra aux_sym_8036
      rw [h a] at ha
      simp [aux_sym_8036] at ha
    subst aux_sym_9233
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem alg_hom_eq_lem_133 (hD : auxDef_7063) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) (P : aux_sym_9762 k (RatFunc k)) (hX : P.aux_sym_61 (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases aux_sym_6341 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem alg_hom_eq_lem_336 (hD : auxDef_7063) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) (a : k) :
    (aux_sym_10054 a).aux_sym_61 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (aux_sym_10054 a).aux_decl_218 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (aux_sym_10054 a) _).mp (alg_hom_lt_lem_19 a).le
  have hinv : ¬ (aux_sym_10054 a).aux_decl_218 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    alg_hom_le_lem_10 a ((hR k _ (aux_sym_10054 a) _).mpr h)
  have aux_sym_8036 := alg_hom_ne_zero_lem_6 a
  rw [(aux_sym_10054 a).aux_iff_lem_967 aux_sym_8036] at hmem
  rw [(aux_sym_10054 a).aux_iff_lem_967 (inv_ne_zero aux_sym_8036), (aux_sym_10054 a).aux_eq_lem_15486 hM aux_sym_8036] at hinv
  rcases aux_sym_6341 hD hM hA hC hR (aux_sym_10054 a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem aux_eq_lem_4725 (hD : auxDef_7063) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hR : auxDef_6227) : (aux_sym_7161 (k := k)).aux_sym_61 RatFunc.X = -1 := by
  have hX : ¬ (aux_sym_7161 (k := k)).aux_decl_218 0 RatFunc.X := fun h => by
    have hm := (hR k _ aux_sym_7161 _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases aux_sym_6341 hD hM hA hC hR (aux_sym_7161 (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end h_step_39808

theorem aux_lem_27980 : auxDef_7649 := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases aux_sym_6341 hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨aux_sym_10054 a, alg_hom_eq_lem_336 hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply eq_of_alg_hom_lem_22 hM hC hR
    intro b
    rw [alg_hom_eq_lem_182 hD hM hA hC hR Q hQ b,
      alg_hom_eq_lem_182 hD hM hA hC hR (aux_sym_10054 a) (alg_hom_eq_lem_336 hD hM hA hC hR a) b]
  · refine ⟨aux_sym_7161, aux_eq_lem_4725 hD hM hA hC hR, fun Q hQ => ?_⟩
    apply eq_of_alg_hom_lem_22 hM hC hR
    intro b
    rw [alg_hom_eq_lem_133 hD hM hA hC hR Q hQ b,
      alg_hom_eq_lem_133 hD hM hA hC hR aux_sym_7161 (aux_eq_lem_4725 hD hM hA hC hR) b]

end aux_sym_5167.AuxNs6291
