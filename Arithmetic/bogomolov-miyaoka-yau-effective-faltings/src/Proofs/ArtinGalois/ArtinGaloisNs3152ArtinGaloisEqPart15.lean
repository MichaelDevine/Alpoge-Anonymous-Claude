import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3152AbsEq1306

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_1344 : IsArtinGaloisEqPred40 := by
  intro hC hG hK h_card_hyp_78 L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := h_card_hyp_78 L Ω F b S V hb hV f hf
  have sh : ∀ w, ArtinGaloisNs1820 b w (f - IsAbelianHeightsLePred24 Ω l) ↔ ArtinGaloisNs1820 b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.abelian_heights_le_lem_6 l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.abelian_heights_le_lem_6 (-l))⟩
  have hf' : IsMatrixIffPred b V.v (f - IsAbelianHeightsLePred24 Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_card_hyp_78 L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - IsAbelianHeightsLePred24 Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.matrix_linear_dvd_of_ideal_prime_lem i))).1
  have r1 : ∀ i, V.red i (f - IsAbelianHeightsLePred24 Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.core_arithmetic_eq_lem_7778 (ch.self.2 i) (by rw [hV.ext]; exact hb.abelian_heights_le_lem_6 l), hV.val_iff_lem_208]
  have abelianHeightsDef_526 : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (ch.matrix_linear_dvd_of_ideal_prime_lem i)).2 l)
  have p1 : ∀ β, V.MatrixLinearNs2330 (f - IsAbelianHeightsLePred24 Ω l)⁻¹ β ↔ ¬(V.MatrixLinearNs2330 f β ∧ V.ev β f = l) := fun β => by
    unfold CoreArithmeticNs3360.MatrixLinearNs2330 CoreArithmeticNs3360.ev
    rw [hV.core_arithmetic_ne_zero_lem_542 (u1 _), r1, ← artin_galois_iff_lem_208 hC, ← artin_galois_iff_lem_38 hC _ (abelianHeightsDef_526 _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold CoreArithmeticNs3360.MatrixLinearNs2330 CoreArithmeticNs3360.ev
    rw [← artin_galois_iff_lem_208 hC, map_zero, sub_zero, hV.core_arithmetic_ne_zero_lem_542 (u1 _), r1, ← artin_galois_iff_lem_38 hC _ (inv_ne_zero (abelianHeightsDef_526 _)), inv_inv,
      artin_galois_iff_lem_54 hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := artin_galois_prop_lem_204 hC (sub_ne_zero.2 (ch.matrix_linear_ne_lem_12 _)) ha.1
    have hp : ∀ i, V.v i ((f - IsAbelianHeightsLePred24 Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.MatrixLinearNs2330 f γ → V.ev γ f ≠ l → V.ev γ (a * (f - IsAbelianHeightsLePred24 Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (artin_galois_iff_lem_54 hC γ.2 _ l).2 h1
        unfold CoreArithmeticNs3360.ev
        rw [hV.zmod_le_lem_74 _ _ _ (ha.2 _) (hp _), hV.abs_sum_le_lem_66 (u1 _).le, r1, γ.2.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270
          hC.val_fld_4816 (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.artin_galois_prop_lem_1450 hC h3 n), γ.2.artin_galois_eq_zero_lem_8 hC h3,
          γ.2.artin_galois_mem_lem_14 hC h1 (γ.2.artin_galois_eq_lem_1500 hC.val_fld_270 l), γ.2.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    have := h.2.2 _ ⟨fun x hx => hn x ((artin_galois_iff_lem_54 hC x f _).2 hx), fun i => hV.core_arithmetic_le_lem_4136 (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
