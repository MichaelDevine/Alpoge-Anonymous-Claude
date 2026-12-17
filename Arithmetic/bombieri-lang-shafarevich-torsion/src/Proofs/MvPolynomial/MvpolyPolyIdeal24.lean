module
public import Proofs.MvPolynomial.MvpolyPolyIdealNeZero3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs5268
open MvPolynomial

theorem poly_ideal_of_mvpoly_lem {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    mvpolyIdealRingHomDef_15 V den num (X l) =
      mvpolyRingHomAlgHomDef V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [mvpolyIdealRingHomDef_15]

theorem mvpoly_poly_eq_lem_38 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      mvpolyIdealRingHomDef_15 V (aux_sym_1546 k den) (fun l => (num l).map (aux_sym_1546 k)) (aux_sym_1546 k F) *
          mvpolyRingHomAlgHomDef V (aux_sym_1546 k den) (Polynomial.C (aux_sym_1546 k den)) ^ e =
        mvpolyRingHomAlgHomDef V (aux_sym_1546 k den) (G.map (aux_sym_1546 k)) := by
  set L := mvpolyRingHomAlgHomDef V (aux_sym_1546 k den)
  set aux_sym_4243 := mvpolyIdealRingHomDef_15 V (aux_sym_1546 k den) (fun l => (num l).map (aux_sym_1546 k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [aux_sym_4243, L]
  | add p q hp hq =>
    obtain ⟨e1, aux_sym_10825, h1, h_step_48525⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * aux_sym_10825 + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at h_step_48525 h2' ⊢
      linear_combination L (Polynomial.C (aux_sym_1546 k den)) ^ e2 * h_step_48525 + L (Polynomial.C (aux_sym_1546 k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (aux_sym_1546 k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (aux_sym_1546 k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := mvpolyPolyIdealDef_15 V (aux_sym_1546 k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (aux_sym_1546 k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, aux_sym_4243, poly_ideal_of_mvpoly_lem] at h' ⊢
      linear_combination (L ((num l).map (aux_sym_1546 k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (aux_sym_1546 k den))) *
          L (Polynomial.C (aux_sym_1546 k den))) * h' + L (G.map (aux_sym_1546 k)) * L ((num l).map (aux_sym_1546 k)) * hinv

theorem of_mvpoly_poly_lem_75 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : mvpolyPolyOptionDef_6 ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : auxDef_10650 ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (h_step_7463 : aeval w F = aux_sym_636 ζ t x Q) :
    mvpolyIdealRingHomDef_15 (W.map (spec k ω)) (aux_sym_1546 k den) (fun l => (num l).map (aux_sym_1546 k)) (aux_sym_1546 k F) =
      mvpolyRingHomAlgHomDef (W.map (spec k ω)) (aux_sym_1546 k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := mvpoly_poly_eq_lem_38 w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := mvpolyRingHomAlgHomDef V (aux_sym_1546 k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with h_step_41540
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : aux_sym_636 ζ t x H = 0 := by
    simp only [aux_sym_636] at h_step_7463
    simp only [aux_sym_636, h_step_41540, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← h_step_7463]
    linear_combination -hK
  have aux_sym_6200 : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have aux_sym_8921 := Polynomial.natDegree_modByMonic_lt H hW.1 aux_sym_6200
  have aux_sym_2075 := Polynomial.modByMonic_add_div H W
  have hR : aux_sym_636 ζ t x (H %ₘ W) = 0 := by
    have e1 : aux_sym_636 ζ t x H = aux_sym_636 ζ t x (H %ₘ W) + aux_sym_636 ζ t x W * aux_sym_636 ζ t x (H /ₘ W) := by
      conv_lhs => rw [← aux_sym_2075]
      simp only [aux_sym_636, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have h_step_52766 := hW.2.2.2 (H %ₘ W) aux_sym_8921 hR k ω hω
  have h_step_47016 : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have h_step_6652 : L (H.map (spec k ω)) = 0 := by
    rw [← aux_sym_2075, Polynomial.map_add, h_step_52766, zero_add, Polynomial.map_mul, map_mul, ← hV, h_step_47016, zero_mul]
  have h_step_55319 : H.map (spec k ω) =
      G.map (aux_sym_1546 k) - Polynomial.C (aux_sym_1546 k den) ^ e * Q.map (spec k ω) := by
    rw [h_step_41540, Polynomial.map_sub, Polynomial.map_mul, eq_of_mvpoly_poly_lem_46, eq_of_mvpoly_poly_lem_46,
      Polynomial.map_pow, Polynomial.map_C]
  rw [h_step_55319, map_sub, map_mul, map_pow, sub_eq_zero] at h_step_6652
  rw [h_step_6652, mul_comm (L (Polynomial.C (aux_sym_1546 k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (aux_sym_1546 k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := mvpolyPolyIdealDef_15 V (aux_sym_1546 k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (aux_sym_1546 k den)))).pow e
  exact hu.mul_left_inj.mp hL

end aux_sym_5167.AuxNs2876.AuxNs5268
