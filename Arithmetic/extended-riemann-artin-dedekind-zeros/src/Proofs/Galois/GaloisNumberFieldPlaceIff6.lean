import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq32
import Proofs.Galois.GaloisNumberFieldPlaceEq21
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq22

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_iff_of_galois_number_field_lem_3 (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13)
    (h₂ : galoisNumberFieldFinrankDef_19) {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_step_21208 : 2 < Q) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_20500 : ∀ g : Gal(L/E), g • ζ = ζ → g = 1) :
    ∃ m₀ : Ideal (𝓞 E), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 E), p.IsMaximal → (m₀ ≤ p ↔ idealDef_114 E L p)) ∧
      ∀ m : Ideal (𝓞 E), m ≠ ⊥ → m ≤ m₀ → m ≤ Ideal.span {(Q : 𝓞 E)} →
        ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I m →
          (idealComplexProdDef_2 E L ψ I = 1 ↔ idealAlgHomDef E L m I ⊤) := by
  have hab : ∀ a b : Gal(L/E), a * b = b * a := fun a b =>
    hψ (by rw [map_mul, map_mul, mul_comm])
  have hc : IsCyclic Gal(L/E) := of_complex_lem_147 ψ hψ
  obtain ⟨m₀, hm₀, hsupp, h_step_46216⟩ := h₁ E L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm h_step_9665 h_step_40041
  have hidx : idealCardDef_2 E L m = Module.finrank E L :=
    le_antisymm (h₂ E L m hm) (h_step_46216 m hm h_step_9665)
  have h_step_51797 : ∀ p : Ideal (𝓞 E), p.IsMaximal → idealDef_114 E L p → m ≤ p :=
    fun p hp hr => h_step_9665.trans ((hsupp p hp).2 hr)
  have hsurj := ideal_subgroup_eq_of_galois_lem h₁ hc m hm
  have aux_sym_3246 : ∀ v : {v : InfinitePlace E // v.IsReal}, v ∈ placeAlgHomFinsetDef E L := by
    intro v
    obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) (k := E) v.1
    simp only [placeAlgHomFinsetDef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, of_number_field_place_lem_5 h_step_21208 hζ w⟩
  have h_step_16802 : ∀ c : 𝓞 E, AuxNs6473 E L m c → idealComplexProdDef_2 E L ψ (Ideal.span {c}) = 1 := by
    rintro c ⟨hc0, hc1, hcpos⟩
    have h_step_36346 : c - 1 ∈ Ideal.span {(Q : 𝓞 E)} := h_step_40041 hc1
    have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (c : E) :=
      fun w hw => hcpos ⟨w, hw⟩ (aux_sym_3246 ⟨w, hw⟩)
    have aux_sym_3024 := ideal_zmod_eq_of_number_field_lem hc0 h_step_36346 hpos
    have hcop : IsCoprime (Ideal.span {c}) (Ideal.span {(Q : 𝓞 E)}) := by
      rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one]
      have h1 : (1 : 𝓞 E) = c + -(c - 1) := by ring
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (neg_mem h_step_36346)
    have h_step_26873 : Ideal.span {c} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨g, hg1, hg2⟩ := ideal_eq_of_galois_number_field_lem_4 ψ hQ hζ.pow_eq_one h_step_26873 hcop
    have hN : Ideal.absNorm (Ideal.span {c}) % Q = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (Ideal.absNorm (Ideal.span {c})) 1 Q).1
        (by simpa using aux_sym_3024)
      unfold Nat.ModEq at h
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    have aux_sym_5406 : ζ ^ Ideal.absNorm (Ideal.span {c}) = ζ := by
      calc ζ ^ Ideal.absNorm (Ideal.span {c})
          = ζ ^ (Q * (Ideal.absNorm (Ideal.span {c}) / Q) +
              Ideal.absNorm (Ideal.span {c}) % Q) := by rw [Nat.div_add_mod]
        _ = ζ := by rw [hN, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
    have hg : g = 1 := h_step_20500 g (hg2.trans aux_sym_5406)
    rw [hg1, hg, map_one, Units.val_one]
  refine ideal_iff_of_finrank_subgroup_lem_2 ψ hψ hm h_step_51797 hidx hsurj ?_
  intro I hI hIm hrel
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_5902, aux_sym_6184, heq⟩ := hrel
  rw [Ideal.mul_top] at heq
  have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
  have aux_sym_8090 : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
  have hnA : Ideal.relNorm (𝓞 E) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have hnB : Ideal.relNorm (𝓞 E) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
  have key := congrArg (idealComplexProdDef_2 E L ψ) heq
  rw [eq_of_ideal_complex_lem_7 ψ (mul_ne_zero hsa hnA) hI, eq_of_ideal_complex_lem_7 ψ hsa hnA,
    eq_of_ideal_complex_lem_7 ψ aux_sym_8090 hnB, h_step_16802 a ha, h_step_16802 b hb, ideal_eq_of_galois_number_field_lem_9 hab ψ h_step_51797 hA h_step_5902,
    ideal_eq_of_galois_number_field_lem_9 hab ψ h_step_51797 hB aux_sym_6184] at key
  simpa using key

end

end AuxNs3766

end AuxNs288
