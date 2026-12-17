module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs6018
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem AuxNs2464.of_sum_lem_41 {t : K} {ω ω' : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    (h_step_22505 : AuxNs4343 k t ω')
    (hle : ∑ l, auxDef_10480 k t (ω' l) ≤ ∑ l, auxDef_10480 k t (ω l)) : AuxNs2464 k t ω' :=
  ⟨h_step_22505, fun h_step_19949 h'' => hle.trans (aux_sym_2099.2 h_step_19949 h'')⟩

theorem alg_hom_eq_lem_134
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : auxDef_10480 k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := aux_lem_29392 (aux_ne_zero_lem_1125 ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (aux_lem_11664 ht hw hB)

theorem eq_of_finrank_alg_hom_lem_2
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    (i0 : ι) : ∃ ω' : ι → K, AuxNs2464 k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := aux_sym_2099.1.aux_sym_2770 1 isIntegral_one
  obtain ⟨aux_sym_7933, h_step_17229⟩ : ∃ aux_sym_7933, c aux_sym_7933 ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    simp [aux_sym_3246] at hc
  have aux_sym_8921 := aux_sym_2099.poly_le_of_finrank_alg_hom_lem hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    aux_sym_7933 h_step_17229
  obtain ⟨a, ha⟩ := alg_hom_eq_lem_134 hK ht (aux_sym_2099.1.integral aux_sym_7933)
    (by omega)
  have hli := aux_sym_2099.1.lin_indep_lem hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero aux_sym_7933 (by rw [← ha, map_zero])
  have h_step_28212 : AuxNs4343 k t (Function.update ω aux_sym_7933 1) := by
    convert aux_sym_2099.1.aux_lem_416 aux_sym_7933 (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have h_step_48220 : AuxNs2464 k t (Function.update ω aux_sym_7933 1) := by
    refine aux_sym_2099.aux_sym_224 h_step_28212 fun l => ?_
    rcases eq_or_ne l aux_sym_7933 with rfl | hl
    · rw [Function.update_self, aux_eq_zero_lem_1026]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω aux_sym_7933 1 ∘ Equiv.swap i0 aux_sym_7933,
    h_step_48220.of_sum_lem_41 (h_step_28212.aux_lem_610 _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 aux_sym_7933)
    fun l => auxDef_10480 k t (Function.update ω aux_sym_7933 1 l))

theorem trace_eq_zero_lem [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (aux_sym_2099 : AuxNs2464 k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, AuxNs2464 k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => poly_trace_lem_3 ht k⟮t⟯ rfl (aux_sym_2099.1.integral l)
  choose p hp using hp
  have aux_sym_8921 : ∀ l, (p l).natDegree ≤ auxDef_10480 k t (ω l) := by
    intro l
    have hB := aux_lem_29392 aux_sym_9449 (aux_sym_2099.1.integral l)
    obtain ⟨q, hq⟩ := poly_trace_lem_3 (aux_lem_4827 ht) k⟮t⟯ (aux_eq_lem_5905 t).symm hB
    have hmem : t⁻¹ ^ auxDef_10480 k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have aux_sym_4595 : ω l * t⁻¹ ^ auxDef_10480 k t (ω l) =
        (⟨t⁻¹ ^ auxDef_10480 k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [aux_eq_lem_11664, mul_comm]
    rw [aux_sym_4595, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply poly_le_of_aeval_lem_2 ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ aux_sym_9449, one_pow,
      mul_one]
  have aux_sym_1930 : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have h_step_22505 := aux_sym_2099.1.aux_sym_4519 i0 r hr0
  have h_step_48220 := aux_sym_2099.aux_sym_224 h_step_22505 fun l => by
    apply aux_le_lem_6419
    rw [add_mul]
    refine (aux_lem_29392 aux_sym_9449 (aux_sym_2099.1.integral l)).add ?_
    refine aeval_of_poly_lem_8 aux_sym_9449 (aux_sym_2099.1.integral i0) ?_
    rw [h1, aux_eq_zero_lem_1026, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (aux_sym_8921 l)
  refine ⟨_, h_step_48220, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), aeval_mem_of_poly_lem_15 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have h_step_53006 : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ h_step_53006, one_mul, add_neg_cancel]

theorem AuxNs2464.lt_of_finrank_alg_hom_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < auxDef_10480 k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := alg_hom_eq_lem_134 hK ht (aux_sym_2099.1.integral l) h0
  have hli := aux_sym_2099.1.lin_indep_lem hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem AuxNs2464.poly_aeval_eq_of_finrank_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (aux_sym_2099 : AuxNs2464 k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ auxDef_10480 k t (ω l)) := by
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := aux_exists_lem_543 (inv_ne_zero aux_sym_9449) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := aux_sym_2099.1.aux_sym_2770 _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow, mul_one]
  have aux_sym_8921 := aux_sym_2099.poly_le_of_finrank_alg_hom_lem hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - auxDef_10480 k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases aux_sym_446 : c l = 0
  · simp [aux_sym_446]
  have hl := aux_sym_8921 l aux_sym_446
  rw [← aeval_eq_of_poly_lem_63 aux_sym_9449 (show (c l).natDegree ≤ N - auxDef_10480 k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + auxDef_10480 k t (ω l) := ⟨N - auxDef_10480 k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ aux_sym_9449, one_pow, mul_one]

end AuxNs3019.AuxNs6255.AuxNs6018
