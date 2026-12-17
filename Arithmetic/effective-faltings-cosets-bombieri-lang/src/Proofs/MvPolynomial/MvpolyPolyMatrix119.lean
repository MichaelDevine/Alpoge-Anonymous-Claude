module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial

namespace AuxNs348

def aux_decl_932 {A : Type} [CommRing A] [Algebra ℚ A] (R : MvPolynomial (Fin 2) ℚ) (N : ℕ)
    (a b c : A) : A :=
  ∑ m ∈ R.support, algebraMap ℚ A (R.coeff m) * a ^ m 0 * b ^ m 1 * c ^ (N - m 0 - m 1)

theorem eq_of_alg_hom_lem_80 {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (R : MvPolynomial (Fin 2) ℚ) (N : ℕ) (a b c : A) :
    f (aux_decl_932 R N a b c) = aux_decl_932 R N (f a) (f b) (f c) := by
  simp [aux_decl_932, map_sum, map_mul, map_pow]

theorem aux_lem_15212 {F : Type} [Field F] [CharZero F] (R : MvPolynomial (Fin 2) ℚ) {N : ℕ}
    (hN : R.totalDegree ≤ N) (a b : F) {c : F} (hc : c ≠ 0) :
    aux_decl_932 R N a b c = c ^ N * MvPolynomial.aeval ![a / c, b / c] R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, aux_decl_932]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + m 1 ≤ N := by
    have := MvPolynomial.le_totalDegree hm
    simp only [Finsupp.sum_fintype, Fin.sum_univ_two, implies_true] at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show m 0 + m 1 + k - m 0 - m 1 = k by omega, div_pow, div_pow]
  field_simp
  ring

theorem mvpoly_aeval_ne_zero_lem_31 {F : Type} [Field F] [CharZero F] {R : MvPolynomial (Fin 2) ℚ}
    (hR : ¬ MvPolynomial.X 0 ∣ R) {τ : F} (hτ : Transcendental ℚ τ) :
    MvPolynomial.aeval ![0, τ] R ≠ 0 := by
  intro h
  apply hτ
  have hp : Polynomial.aeval τ (MvPolynomial.aeval ![0, (X : ℚ[X])] R) = 0 := by
    have e : (fun i => Polynomial.aeval τ (![0, (X : ℚ[X])] i)) = ![0, τ] := by
      funext i
      fin_cases i <;> simp
    rw [← h, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  refine ⟨_, fun hp0 => hR ?_, hp⟩
  have key : (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})) =
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})).comp
        (MvPolynomial.aeval ![0, MvPolynomial.X 1]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h1 : MvPolynomial.aeval ![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] R =
      Polynomial.aeval (MvPolynomial.X 1) (MvPolynomial.aeval ![0, (X : ℚ[X])] R) := by
    have e : (fun i => Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
        (![0, (X : ℚ[X])] i)) = ![0, MvPolynomial.X 1] := by
      funext i
      fin_cases i <;> simp
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ,
    key, AlgHom.comp_apply, h1, hp0, map_zero, map_zero]

theorem aux_injective_lem_29 {K : Type} [Field K] [CharZero K] (P : AuxNs1909 K) :
    Function.Injective P.aux_sym_262 := by
  have h : (aevalAeval P.x P.y : ℚ[X][X] →ₐ[ℚ] K) =
      (MvPolynomial.aeval ![P.x, P.y]).comp (Bivariate.equivMvPolynomial ℚ).toAlgHom := by
    ext <;> simp [Bivariate.equivMvPolynomial]
  intro g g' hg
  change aevalAeval P.x P.y g = aevalAeval P.x P.y g' at hg
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply] at hg
  exact (Bivariate.equivMvPolynomial ℚ).injective (P.independent hg)

end AuxNs348

open AuxNs348 in
theorem aux_lem_282 : AuxNs348 := by
  intro K Ω _ _ _ _ P x ρ U V W hU hUx hT
  have hw : aevalAeval x ρ W ≠ 0 := by
    intro h
    apply hT
    rw [h, div_zero]
    exact isAlgebraic_zero
  have hW : W ≠ 0 := by
    rintro rfl
    exact hw (map_zero _)
  have hc : P.aux_sym_262 W ≠ 0 := fun h =>
    hW (aux_injective_lem_29 P (h.trans (map_zero (aevalAeval P.x P.y)).symm))
  have ha : P.aux_sym_262 U / P.aux_sym_262 W ≠ 0 :=
    div_ne_zero (fun h => hU (aux_injective_lem_29 P (h.trans (map_zero (aevalAeval P.x P.y)).symm))) hc
  rw [algebraicIndependent_iff]
  intro R
  induction hd : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ d ih =>
  intro hR
  by_cases hX : MvPolynomial.X 0 ∣ R
  · obtain ⟨R', rfl⟩ := hX
    rw [map_mul, MvPolynomial.aeval_X] at hR
    have hR' : MvPolynomial.aeval ![P.aux_sym_262 U / P.aux_sym_262 W, P.aux_sym_262 V / P.aux_sym_262 W] R' = 0 :=
      (mul_eq_zero.1 hR).resolve_left (by simpa using ha)
    by_cases h_step_28969 : R' = 0
    · simp [h_step_28969]
    exfalso
    refine h_step_28969 (ih R'.totalDegree ?_ R' rfl hR')
    rw [← hd, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) h_step_28969,
      MvPolynomial.totalDegree_X]
    omega
  · exfalso
    have h1 : aux_decl_932 R d (P.aux_sym_262 U) (P.aux_sym_262 V) (P.aux_sym_262 W) = 0 := by
      rw [aux_lem_15212 R hd.le _ _ hc, hR, mul_zero]
    have h2 : aux_decl_932 R d U V W = 0 := by
      apply aux_injective_lem_29 P
      change aevalAeval P.x P.y _ = aevalAeval P.x P.y 0
      rw [eq_of_alg_hom_lem_80, map_zero]
      exact h1
    have h3 := congrArg (aevalAeval x ρ) h2
    rw [eq_of_alg_hom_lem_80, map_zero, hUx, aux_lem_15212 R hd.le _ _ hw, zero_div] at h3
    exact mvpoly_aeval_ne_zero_lem_31 hX hT ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hw))

end aux_sym_5167.AuxNs288.AuxNs2543
