module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma aux_le_lem_2435 {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ aux_sym_61 q (x - y)) (h₂ : n ≤ aux_sym_61 q (y - z)) : n ≤ aux_sym_61 q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have h_step_14128 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have aux_sym_6589 : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold aux_sym_61 at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (aux_sym_6589 _ h_step_14128) (aux_sym_6589 _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (aux_sym_6589 _ h_step_14128) (aux_sym_6589 _ hyz)).2 h
    omega

private lemma subset_of_finset_lem {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ aux_sym_61 q (x - x') ∧ n q ≤ aux_sym_61 q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    aux_sym_269 P n x q ⊆ aux_sym_269 P n x' q := by
  unfold aux_sym_269
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (aux_le_lem_2435 hyx hy (h q).1)
  · exact subset_rfl

private lemma eq_of_finset_lem_96 {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ aux_sym_61 q (x - x') ∧ n q ≤ aux_sym_61 q (x' - x)) : aux_sym_269 P n x = aux_sym_269 P n x' :=
  funext fun q => (subset_of_finset_lem h q).antisymm (subset_of_finset_lem (fun q => (h q).symm) q)

private lemma sum_mem_of_finset_lem_32 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    aux_sym_269 P (fun q => -∑ p ∈ A ×ˢ A, |aux_sym_61 q (p.1 - p.2)|) a =
      aux_sym_269 P (fun q => -∑ p ∈ A ×ˢ A, |aux_sym_61 q (p.1 - p.2)|) a' := by
  refine eq_of_finset_lem_96 fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |aux_sym_61 q (p.1 - p.2)| ≤ aux_sym_61 q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |aux_sym_61 q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma of_finset_lem_132 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_step_48375 : Setoid K) : (AuxNs343.aux_decl_134 A n₀ h_step_48375).AuxNs91 P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => h_step_48375.iseqv.refl c⟩

theorem aux_sym_2879 : numberFieldLogFinsetDef := by
  intro h_step_43318 h_step_16863 h_step_22293 η κ R₀ K _ _ P A B C N h_step_48375 hη h_step_21851 hκ h_step_38926 hR₀ hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 hP _
    h_step_33487 h_step_33088 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, h_step_19785⟩ := h_step_16863 h_step_43318 (η / 70) κ R₀ K P A B C
    (AuxNs343.aux_decl_134 A (fun q => -∑ p ∈ A ×ˢ A, |aux_sym_61 q (p.1 - p.2)|) h_step_48375) (by positivity) hκ h_step_38926 hB hC hP
    (of_finset_lem_132 P A C hA _ h_step_48375)
  by_contra hno
  push Not at hno
  exact h_step_22293 h_step_43318 η κ R₀ K P A B C N _ h_step_48375 L hη h_step_21851 hκ h_step_38926 hR₀ hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 h_step_33487 h_step_33088
    hstart hAB hAC (fun a ha a' ha' => sum_mem_of_finset_lem_32 P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover h_step_19785

end AuxNs3019.AuxNs6261
