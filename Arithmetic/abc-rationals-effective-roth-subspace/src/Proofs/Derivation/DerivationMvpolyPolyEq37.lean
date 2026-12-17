import Proofs.NumberField.NumberFieldMvpolyPoly119

section

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
namespace AuxNs697
open MvPolynomial TrivSqZeroExt

theorem aeval_of_mvpoly_lem_38 {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (AuxNs609.aux_decl_343 y v) f = inl (aeval y f) + inr (aux_sym_6637 y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [aux_sym_6637]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [aux_sym_6637, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : aux_sym_6637 y v (f * X i) = aux_sym_6637 y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold aux_sym_6637
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, AuxNs609.aux_decl_343] <;> ring

theorem sum_prod_eq_of_finset_lem_35 {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem aux_eq_lem_1382 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    AuxNs609.aux_decl_325 (AuxNs609.aux_decl_343 z β) = AuxNs609.aux_decl_343 (AuxNs609.aux_decl_325 z) (AuxNs609.aux_sym_1606 z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with h_step_49467
  have he : e * e = 0 := by rw [h_step_49467, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (AuxNs609.aux_decl_343 z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← sum_prod_eq_of_finset_lem_35 e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : AuxNs609.aux_decl_343 z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, h_step_49467, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (AuxNs609.aux_decl_343 z β a))).coeff i = inl (AuxNs609.aux_decl_325 z i) + inr
      (AuxNs609.aux_sym_1606 z β i)
  rw [key, Polynomial.coeff_add, h_step_49467, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [AuxNs609.aux_decl_325, AuxNs609.aux_sym_1606]

end AuxNs697

theorem aux_sym_5765 : AuxNs609.AuxNs697 := fun _ _ =>
  ⟨fun _ _ y v f => AuxNs697.aeval_of_mvpoly_lem_38 y v f, fun _ z β => AuxNs697.aux_eq_lem_1382 z β⟩

end aux_sym_4781.aux_sym_2335.AuxNs609
