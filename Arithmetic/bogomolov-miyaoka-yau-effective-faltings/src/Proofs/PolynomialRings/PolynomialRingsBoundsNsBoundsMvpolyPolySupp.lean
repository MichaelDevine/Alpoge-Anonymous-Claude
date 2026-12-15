import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
open Arithmetic2.EffectiveForm MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem mvpoly_poly_supp_eq_zero_lem_24 {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded2 g p) : linear_recurrence_exists_of_abs_lem p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem mvpoly_poly_eq_lem_2442 (p : MvPolynomial σ ℤ) : V.EffectiveForm.Bounded2 (linear_recurrence_exists_of_abs_lem p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_990 {P : Type} [PolynomialRingsNs10 P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : ArtinGaloisNs2378 g)
    (h : ∀ π, V.EffectiveForm.Bounded2 (g π) (p π)) : ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (p π) :=
  (hg.add ((ArtinGaloisNs2378.const 2).pow hg)).core_arithmetic_le_lem_78 fun π => mvpoly_poly_supp_eq_zero_lem_24 (h π)

variable (MatrixLinearStruct158 : V.EffectiveForm.CombinatoricsGraphNs518)
include MatrixLinearStruct158

theorem mvpoly_poly_eq_lem_1804 {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.EffectiveForm.Bounded2 g P) : V.EffectiveForm.Bounded2 g' P :=
  (MatrixLinearStruct158 σ σ g g' P P).1 le h
theorem mvpoly_poly_eq_lem_126 (i : σ) : V.EffectiveForm.Bounded2 1 (X i : MvPolynomial σ ℤ) := (MatrixLinearStruct158 σ σ 0 0 0 0).2.2.1 i
theorem coreArithmeticDef_2754 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.EffectiveForm.Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (MatrixLinearStruct158 σ σ g g 0 0).2.2.2.1 m h
theorem mvpoly_poly_eq_lem_2530 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded2 g P) : V.EffectiveForm.Bounded2 g (-P) :=
  (MatrixLinearStruct158 σ σ g g P P).2.2.2.2.1 h
theorem polynomial_rings_prop_of_mvpoly_poly_lem_928 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded2 g P) (h' : V.EffectiveForm.Bounded2 g Q) :
    V.EffectiveForm.Bounded2 (g + 1) (P + Q) := (MatrixLinearStruct158 σ σ g g P Q).2.2.2.2.2.1 h h'
theorem mvpoly_poly_eq_lem_2074 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded2 g P) (k : ℕ) : V.EffectiveForm.Bounded2 (k * g) (P ^ k) :=
  (MatrixLinearStruct158 σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem polynomial_rings_prop_of_mvpoly_poly_lem_420 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded2 g P) (f : σ → τ) :
    V.EffectiveForm.Bounded2 g (rename f P) := (MatrixLinearStruct158 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem card_sum_mem_of_mvpoly_poly_lem_8 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm.Bounded2 g (f i)) :
    V.EffectiveForm.Bounded2 (g + s.card) (∑ i ∈ s, f i) := ((MatrixLinearStruct158 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem card_prod_mem_of_mvpoly_poly_lem_12 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm.Bounded2 g (f i)) :
    V.EffectiveForm.Bounded2 (s.card * g) (∏ i ∈ s, f i) := ((MatrixLinearStruct158 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem det_card_prop_of_mvpoly_poly_lem_4 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.EffectiveForm.Bounded2 g (M i j)) : V.EffectiveForm.Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (MatrixLinearStruct158 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem polynomial_rings_eq_lem_4156 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (le : b ≤ b') : PolynomialRingsNs194 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : ComplexAnalyticNs64}

theorem polynomial_rings_eq_lem_4830 {φ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) : PolynomialRingsNs1110 Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.polynomialRingsDef_38 Γ _)

theorem polynomial_rings_eq_lem_1770 {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : PolynomialRingsNs1110 Γ W a) (h' : PolynomialRingsNs1110 Γ W' a') :
    PolynomialRingsNs1110 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.ncard_eq_lem
  obtain ⟨B', hB', hle'⟩ := hc'.ncard_eq_lem
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (ArtinGaloisNs2378.matrixDetDef ArtinGaloisNs2378.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, polynomial_rings_eq_lem_4156 d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, polynomial_rings_eq_lem_4156 d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (MatrixLinearStruct158 : V.EffectiveForm.CombinatoricsGraphNs518) (D : ArtinGaloisStruct68)

include D in
theorem polynomial_rings_eq_lem_4574 : PolynomialRingsNs1346 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).core_arithmetic_exists_lem_24 (Hom.core_arithmetic_eq_lem_114 _) fun _ => ()

include D in
theorem polynomial_rings_eq_lem_3540 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs30 Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (polynomial_rings_eq_lem_4830 h)

include D in
theorem polynomial_rings_prop_lem_1388 {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), PolynomialRingsNs1346 Γ' a →
    PolynomialRingsNs30 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : PolynomialRingsNs1346 Γ φ :=
  h _ (Hom.polynomialRingsDef_836 Γ fun _ => Unit) (fun _ x => x.2 ()) (polynomial_rings_eq_lem_4574 D)

include MatrixLinearStruct158 D in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_68 {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (p π)) (ha : PolynomialRingsNs1110 Γ W a) : PolynomialRingsNs1346 Γ fun π x => aeval (a π x) (p π) := by
  have hq : ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => max 1 (linear_recurrence_exists_of_abs_lem (p π)) + 1) (((ArtinGaloisNs2378.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_928 MatrixLinearStruct158 (mvpoly_poly_eq_lem_1804 MatrixLinearStruct158 (le_max_left _ _) (mvpoly_poly_eq_lem_126 MatrixLinearStruct158 _))
        (mvpoly_poly_eq_lem_2530 MatrixLinearStruct158 (polynomial_rings_prop_of_mvpoly_poly_lem_420 MatrixLinearStruct158 (mvpoly_poly_eq_lem_1804 MatrixLinearStruct158 (le_max_right _ _) (mvpoly_poly_eq_lem_2442 _)) _))
  have hz : PolynomialRingsNs30 ((Γ.abelian_heights_le_lem_14 fun _ => Unit).abelian_heights_le_lem_14 fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : PolynomialRingsNs1110 (Γ.abelian_heights_le_lem_14 fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    polynomial_rings_eq_lem_1770 (D.var fun _ => Unit) (ha.pull (Hom.polynomialRingsDef_836 Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.abelian_heights_le_lem_14 fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include MatrixLinearStruct158 D in
theorem polynomial_rings_eq_lem_1518 {m : Γ.P → ℤ} (hm : ArtinGaloisNs2378 m) : PolynomialRingsNs1346 Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => max 1 (m π).natAbs + 1) (((ArtinGaloisNs2378.const 1).max hm.computable_eq_lem_44).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_928 MatrixLinearStruct158 (mvpoly_poly_eq_lem_1804 MatrixLinearStruct158 (le_max_left _ _) (mvpoly_poly_eq_lem_126 MatrixLinearStruct158 _))
        (mvpoly_poly_eq_lem_2530 MatrixLinearStruct158 (coreArithmeticDef_2754 MatrixLinearStruct158 _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
