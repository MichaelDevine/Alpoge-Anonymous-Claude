import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs1702

open MvPolynomial

noncomputable section

theorem aux_eq_lem_1390 {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    aux_sym_1422.I.aux_sym_1508 ξ (X k) = aux_sym_1422.I.complexDef_439 (ξ k) k := by
  simp [aux_sym_1422.I.aux_sym_1508, mkDerivation_X]

theorem complex_lem_300 {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    aux_sym_1422.I.aux_sym_1508 ξ (aux_sym_1422.I.complexDef_439 p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * aux_sym_1422.I.complexDef_439 (ξ k) k := by
  simp only [aux_sym_1422.I.complexDef_439, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, aux_eq_lem_1390, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem aux_sym_5220 {σ : Type} (ξ aux_sym_444 : σ → Fin 3 → ℚ) :
    aux_sym_1422.I.aux_sym_1508 (ξ + aux_sym_444) = aux_sym_1422.I.aux_sym_1508 ξ + aux_sym_1422.I.aux_sym_1508 aux_sym_444 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, aux_eq_lem_1390, aux_sym_1422.I.complexDef_439, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem complex_eq_lem_527 {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    aux_sym_1422.I.aux_sym_1508 (q • ξ) = (q : ℂ) • aux_sym_1422.I.aux_sym_1508 ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, aux_eq_lem_1390, aux_sym_1422.I.complexDef_439, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem aux_eq_zero_lem_1846 {σ : Type} : aux_sym_1422.I.aux_sym_1508 (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [aux_eq_lem_1390, aux_sym_1422.I.complexDef_439]

theorem mvpoly_complex_mem_of_finset_lem_7 {n : ℕ} (α0 : aux_sym_1422.AuxStruct203 n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0 :=
  fun u _ => by simp

theorem mem_of_mvpoly_complex_lem_23 {n : ℕ} {α0 : aux_sym_1422.AuxStruct203 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0) (h' : Q' ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0) : Q + Q' ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem mem_of_mvpoly_complex_lem_7 {n : ℕ} {α0 : aux_sym_1422.AuxStruct203 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0) (h' : Q' ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0) : Q - Q' ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem mem_of_mvpoly_complex_lem_22 {n : ℕ} {α0 : aux_sym_1422.AuxStruct203 n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0) : c • Q ∈ aux_sym_1422.I.mvpolyComplexFinsetDef_8 α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end aux_sym_1422.I.AuxNs1702

namespace aux_sym_1422.I

open MvPolynomial

theorem aux_lem_24024 : aux_sym_1422.I.auxDef_5370 := by
  intro σ ξ aux_sym_444
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [AuxNs1702.aux_eq_lem_1390]
  simp only [AuxNs1702.complex_lem_300]
  simp only [aux_sym_1422.I.auxDef_6151, aux_sym_1422.I.aux_sym_1028, aux_sym_1422.I.complexDef_439,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem aux_lem_5618 : aux_sym_1422.I.finsetDef_161 := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [AuxNs1702.aux_eq_zero_lem_1846]
    exact AuxNs1702.mvpoly_complex_mem_of_finset_lem_7 α0 S0
  · intro ξ hξ aux_sym_444 h_step_26704 Q hQ
    rw [AuxNs1702.aux_sym_5220, Derivation.add_apply]
    exact AuxNs1702.mem_of_mvpoly_complex_lem_23 (hξ Q hQ) (h_step_26704 Q hQ)
  · intro q ξ hξ Q hQ
    rw [AuxNs1702.complex_eq_lem_527, Derivation.smul_apply]
    exact AuxNs1702.mem_of_mvpoly_complex_lem_22 _ (hξ Q hQ)
  · intro ξ hξ aux_sym_444 h_step_26704 Q hQ
    rw [aux_sym_1422.I.aux_lem_24024, Derivation.commutator_apply]
    exact AuxNs1702.mem_of_mvpoly_complex_lem_7 (hξ _ (h_step_26704 Q hQ)) (h_step_26704 _ (hξ Q hQ))

end aux_sym_1422.I
