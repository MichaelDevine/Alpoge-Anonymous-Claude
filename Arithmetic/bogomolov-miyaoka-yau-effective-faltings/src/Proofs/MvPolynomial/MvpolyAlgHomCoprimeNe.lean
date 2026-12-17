import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq40
import Proofs.MvPolynomial.MvpolyPolyMatrixEq45

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486

open aux_sym_5167.AuxNs6291

theorem alg_hom_ne_lem_5 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (P : aux_sym_9762 k F) {t : F} (ht : P.aux_sym_61 t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.aux_sym_210] at ht
    exact lt_irrefl _ ht
  · rw [hL.fld_124 k F P c hc] at ht
    exact lt_irrefl _ ht

theorem aux_lem_12774 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (P : aux_sym_9762 k F) {t : F} (ht : P.aux_sym_61 t < 0) : ¬ P.aux_decl_218 0 t := by
  rintro (h | h)
  · rw [h, P.aux_sym_210] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem alg_hom_eq_of_coprime_lem {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : aux_sym_9762 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : AuxNs4657.AuxNs3650 F a b c x y P)
    (p : Fin 2 → k) (hp : AuxNs4657.auxDef_6742 (AuxNs4657.aux_sym_3472 a b c) p) :
    (∃ Q : aux_sym_9762 k F, ∀ i, Q.aux_decl_218 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : aux_sym_9762 k F, (∀ i, Q.aux_decl_218 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : aux_sym_9762 k F, (∀ i, Q'.aux_decl_218 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.aux_decl_218 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.aux_sym_61 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.aux_sym_61 y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 0 x → Q.aux_decl_218 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (aux_lem_12774 Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 0 y → Q.aux_decl_218 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (aux_lem_12774 Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := ne_zero_of_coprime_lem_2 hL ha hb hab hIs
  obtain ⟨hm1, aux_sym_1538⟩ := poly_eq_lem_136 (a := a) (b := b) c
  obtain ⟨hm0, aux_sym_6653⟩ := mvpoly_poly_eq_lem_87 (a := a) c (by omega) (by omega) hc
  have hpx := aux_eq_lem_13449 hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := aux_eq_lem_13449 hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (AuxNs4657.aux_sym_3472 a b c) = 0 := hIs.eq
  have hX := mvpoly_alg_hom_eq_zero_of_intermediate_field_lem hL 0 1 (by decide) ![x, y] (AuxNs4657.aux_sym_3472 a b c) heq hm1
    (by rw [aux_sym_1538]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using alg_hom_ne_lem_5 hL P hxa) p hp.1
  have hY := mvpoly_alg_hom_eq_zero_of_intermediate_field_lem hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * AuxNs4657.aux_sym_3472 a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [aux_sym_6653]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using alg_hom_ne_lem_5 hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486
