import Proofs.NumberField.NumberFieldMvpolyPoly119
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6796

def aux_sym_7162 {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem coeff_lem_14 {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    aux_sym_388 (d + 2) ((aux_sym_7162 u).coeff k) := by
  have h₁ : aux_sym_388 (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g := 1) (by omega)
        (by simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
  have h₂ : aux_sym_388 (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _
        · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [aux_sym_7162, Polynomial.coeff_add]
  exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
      (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 h₁ h₂)

theorem mvpoly_lem_29 {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = AuxNs609.aux_decl_325 z) :
    (aux_sym_7162 u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have h_step_16576 : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have aux_sym_8921 : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [h_step_16576.as_sum, aux_sym_8921, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [aux_sym_7162, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, AuxNs609.aux_decl_325, hP]

theorem aeval_eval_of_mvpoly_lem_17 {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end AuxNs6796

open AuxNs6796 in
theorem aux_lem_14363 : AuxNs609.AuxNs6796 := by
  intro _ g d τ u H hH
  classical
  have hh : AuxNs4315 g (optionEquivLeft ℤ τ H) :=
      AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19 hH
  refine ⟨Polynomial.resultant (aux_sym_7162 u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, aux_sym_388 (d + g + 2)
      (Polynomial.sylvester (aux_sym_7162 u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) (hh.2 _)
        · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) (coeff_lem_14 u _)
        · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
    have aux_sym_6395 := AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 _ hM
    rw [Fintype.card_fin] at aux_sym_6395
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ aux_sym_6395
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have aux_sym_8921 : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have aux_sym_8200 := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [aux_sym_8921] at aux_sym_8200
    calc aeval y (Polynomial.resultant (aux_sym_7162 u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (aux_sym_7162 u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((aux_sym_7162 u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, mvpoly_lem_29 u z y hy, ← hφ, aux_sym_8200]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            aeval_eval_of_mvpoly_lem_17]

end aux_sym_4781.aux_sym_2335.AuxNs609
