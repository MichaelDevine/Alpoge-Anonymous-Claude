import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlaceEq18
import Proofs.Galois.GaloisNumberFieldPlaceEq24
import Proofs.Galois.GaloisNumberFieldPlaceNeZero3

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma aux_sym_8080 (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra aux_sym_8036
  exact hm (le_sup_right.trans_eq (hp.eq_of_le aux_sym_8036 le_sup_left).symm)

private lemma ne_zero_of_ideal_lem_3 (c e f : aux_sym_851 K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.aux_sym_72) (p : Ideal (𝓞 K))
    (aux_sym_6094 : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField aux_sym_6094 (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (aux_sym_8080 p c.modulus aux_sym_6094 h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (aux_sym_8080 p f.modulus aux_sym_6094 h2)
  have aux_sym_8036 : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact aux_sym_8036 ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem card_eq_of_ideal_complex_lem (hr : galoisNumberFieldPlaceDef) (hhk : numberFieldComplexDerivDef_4)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : aux_sym_851 K) (c' : aux_sym_851 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → aux_sym_851 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (AuxNs4586.aux_sym_857 hr χ).toFun I) :
    ((AuxNs4586.aux_decl_572 K K').filter fun χ ↦ (d χ).aux_sym_72).card = if c'.aux_sym_72 then 1 else 0 := by
  have key : ∀ χ, (d χ).aux_sym_72 → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (AuxNs4586.aux_sym_857 hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (AuxNs4586.aux_sym_857 hr χ).modulus, ?_, fun p hp hle ↦
      ne_zero_of_ideal_lem_3 c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.aux_sym_10837, (AuxNs4586.aux_sym_857 hr χ).aux_sym_10837⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := complex_exists_of_ideal_lem hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine eq_of_ideal_complex_lem_3 hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [AuxNs4586.aux_decl_572], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (of_ideal_complex_lem hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end AuxNs288.AuxNs3937
