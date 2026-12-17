import Proofs.MvPolynomial.MvpolyMatrixDetLe26
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs870
open aux_sym_5167.aux_sym_7037 MvPolynomial
open scoped Classical

variable (aux_sym_4553 : V.aux_sym_7037.AuxNs3435) (D : MvpolyComplexAevalStruct) {Γ : AuxStruct121}
include aux_sym_4553 D

theorem complex_lem_7 {m : Γ.P → ℤ} (hm : AuxNs5212 m) : AuxNs3931 Γ fun π _ => (m π : ℂ) := complex_lem_82 aux_sym_4553 D hm

theorem complex_lem_274 {n : Γ.P → ℕ} (hn : AuxNs5212 n) : AuxNs3931 Γ fun π _ => (n π : ℂ) :=
  (complex_lem_82 aux_sym_4553 D (m := fun π => (n π : ℤ)) hn.aux_lem_5904).congr fun _ _ => (Int.cast_natCast _).symm

theorem complex_lem_99 : AuxNs3931 Γ fun _ _ => (0 : ℂ) :=
  (complex_lem_82 aux_sym_4553 D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem complex_lem_11 : AuxNs3931 Γ fun _ _ => (1 : ℂ) :=
  (complex_lem_82 aux_sym_4553 D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem aeval_of_mvpoly_complex_lem_4 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    AuxNs3931 Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  aeval_of_mvpoly_complex_lem aux_sym_4553 D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (of_complex_lem_215 (of_complex_lem_605 h) (of_complex_lem_605 h'))

theorem of_complex_lem_150 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs3931 Γ fun π x => φ π x + ψ π x :=
  (aeval_of_mvpoly_complex_lem_4 aux_sym_4553 D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem of_complex_lem_608 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs3931 Γ fun π x => φ π x - ψ π x :=
  (aeval_of_mvpoly_complex_lem_4 aux_sym_4553 D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem of_complex_lem_317 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs3931 Γ fun π x => φ π x * ψ π x :=
  (aeval_of_mvpoly_complex_lem_4 aux_sym_4553 D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem of_complex_lem_752 {φ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) : AuxNs3931 Γ fun π x => -φ π x :=
  (aeval_of_mvpoly_complex_lem_4 aux_sym_4553 D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem of_complex_lem_768 {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : AuxNs3931 Γ φ) (hn : AuxNs5212 n) : AuxNs3931 Γ fun π x => φ π x ^ n π :=
  (aeval_of_mvpoly_complex_lem aux_sym_4553 D (W := fun _ => Unit) (fun π => X () ^ n π)
    (of_mvpoly_lem_325 (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => of_mvpoly_lem_350 aux_sym_4553 (aux_sym_768 aux_sym_4553 _) _) (of_complex_lem_605 h)).congr
    fun _ _ => by simp

omit aux_sym_4553 D in
theorem aux_iff_lem_20 (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem of_complex_lem_871 {φ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) : AuxNs3931 Γ fun π x => (φ π x)⁻¹ :=
  of_complex_lem_631 D fun _ ρ _ ha => (D.or (eq_of_complex_lem_517 D (of_complex_lem_317 aux_sym_4553 D ha (h.pull ρ)) (complex_lem_11 aux_sym_4553 D))
    (D.and (eq_of_complex_lem_517 D (h.pull ρ) (complex_lem_99 aux_sym_4553 D)) (eq_of_complex_lem_517 D ha (complex_lem_99 aux_sym_4553 D)))).congr fun _ _ => aux_iff_lem_20 _ _

theorem of_complex_lem_196 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs3931 Γ fun π x => φ π x / ψ π x :=
  (of_complex_lem_317 aux_sym_4553 D h (of_complex_lem_871 aux_sym_4553 D h')).congr fun _ _ => div_eq_mul_inv _ _

omit aux_sym_4553 in
theorem of_complex_lem_54 {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : AuxNs111 Γ R)
    (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs3931 Γ fun π x => if R π x then φ π x else ψ π x :=
  of_complex_lem_631 D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (eq_of_complex_lem_517 D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (eq_of_complex_lem_517 D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end aux_sym_5167.aux_sym_7037.AuxNs870
