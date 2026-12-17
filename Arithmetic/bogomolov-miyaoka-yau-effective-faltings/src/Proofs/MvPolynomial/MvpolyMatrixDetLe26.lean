import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs870
open aux_sym_5167.aux_sym_7037 MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem aux_le_lem_6851 {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.aux_sym_7037.aux_sym_388 g p) : aux_sym_5460 p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem of_mvpoly_lem_422 (p : MvPolynomial σ ℤ) : V.aux_sym_7037.aux_sym_388 (aux_sym_5460 p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem of_mvpoly_lem_325 {P : Type} [AuxNs32 P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : AuxNs5212 g)
    (h : ∀ π, V.aux_sym_7037.aux_sym_388 (g π) (p π)) : AuxNs5212 fun π => aux_sym_5460 (p π) :=
  (hg.add ((AuxNs5212.const 2).pow hg)).aux_sym_224 fun π => aux_le_lem_6851 (h π)

variable (aux_sym_4553 : V.aux_sym_7037.AuxNs3435)
include aux_sym_4553

theorem of_mvpoly_lem_298 {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.aux_sym_7037.aux_sym_388 g P) : V.aux_sym_7037.aux_sym_388 g' P :=
  (aux_sym_4553 σ σ g g' P P).1 le h
theorem aux_sym_768 (i : σ) : V.aux_sym_7037.aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_sym_4553 σ σ 0 0 0 0).2.2.1 i
theorem aux_sym_10347 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.aux_sym_7037.aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_sym_4553 σ σ g g 0 0).2.2.2.1 m h
theorem of_mvpoly_lem_445 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.aux_sym_7037.aux_sym_388 g P) : V.aux_sym_7037.aux_sym_388 g (-P) :=
  (aux_sym_4553 σ σ g g P P).2.2.2.2.1 h
theorem of_mvpoly_lem_372 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.aux_sym_7037.aux_sym_388 g P) (h' : V.aux_sym_7037.aux_sym_388 g Q) :
    V.aux_sym_7037.aux_sym_388 (g + 1) (P + Q) := (aux_sym_4553 σ σ g g P Q).2.2.2.2.2.1 h h'
theorem of_mvpoly_lem_350 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.aux_sym_7037.aux_sym_388 g P) (k : ℕ) : V.aux_sym_7037.aux_sym_388 (k * g) (P ^ k) :=
  (aux_sym_4553 σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem of_mvpoly_lem_155 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.aux_sym_7037.aux_sym_388 g P) (f : σ → τ) :
    V.aux_sym_7037.aux_sym_388 g (rename f P) := (aux_sym_4553 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem sum_lem_81 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.aux_sym_7037.aux_sym_388 g (f i)) :
    V.aux_sym_7037.aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := ((aux_sym_4553 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem aux_lem_18845 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.aux_sym_7037.aux_sym_388 g (f i)) :
    V.aux_sym_7037.aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := ((aux_sym_4553 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem det_card_of_mvpoly_lem_4 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.aux_sym_7037.aux_sym_388 g (M i j)) : V.aux_sym_7037.aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (aux_sym_4553 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem of_complex_lem_506 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (le : b ≤ b') : AuxNs680 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : AuxStruct121}

theorem of_complex_lem_605 {φ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) : AuxNs3301 Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.auxDef_240 Γ _)

theorem of_complex_lem_215 {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : AuxNs3301 Γ W a) (h' : AuxNs3301 Γ W' a') :
    AuxNs3301 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.aux_sym_250
  obtain ⟨B', hB', hle'⟩ := hc'.aux_sym_250
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (AuxNs5212.aux_decl_341 AuxNs5212.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, of_complex_lem_506 d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, of_complex_lem_506 d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (aux_sym_4553 : V.aux_sym_7037.AuxNs3435) (D : MvpolyComplexAevalStruct)

include D in
theorem aux_lem_20770 : AuxNs3931 (Γ.aux_sym_373 fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).aux_lem_373 (Hom.aux_sym_169 _) fun _ => ()

include D in
theorem eq_of_complex_lem_517 {φ ψ : ∀ π, Γ.X π → ℂ} (h : AuxNs3931 Γ φ) (h' : AuxNs3931 Γ ψ) : AuxNs111 Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (of_complex_lem_605 h)

include D in
theorem of_complex_lem_631 {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), AuxNs3931 Γ' a →
    AuxNs111 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : AuxNs3931 Γ φ :=
  h _ (Hom.auxDef_9289 Γ fun _ => Unit) (fun _ x => x.2 ()) (aux_lem_20770 D)

include aux_sym_4553 D in
theorem aeval_of_mvpoly_complex_lem {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : AuxNs5212 fun π => aux_sym_5460 (p π)) (ha : AuxNs3301 Γ W a) : AuxNs3931 Γ fun π x => aeval (a π x) (p π) := by
  have hq : AuxNs5212 fun π => aux_sym_5460 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    of_mvpoly_lem_325 (g := fun π => max 1 (aux_sym_5460 (p π)) + 1) (((AuxNs5212.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact of_mvpoly_lem_372 aux_sym_4553 (of_mvpoly_lem_298 aux_sym_4553 (le_max_left _ _) (aux_sym_768 aux_sym_4553 _))
        (of_mvpoly_lem_445 aux_sym_4553 (of_mvpoly_lem_155 aux_sym_4553 (of_mvpoly_lem_298 aux_sym_4553 (le_max_right _ _) (of_mvpoly_lem_422 _)) _))
  have hz : AuxNs111 ((Γ.aux_sym_373 fun _ => Unit).aux_sym_373 fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : AuxNs3301 (Γ.aux_sym_373 fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    of_complex_lem_215 (D.var fun _ => Unit) (ha.pull (Hom.auxDef_9289 Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.aux_sym_373 fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include aux_sym_4553 D in
theorem complex_lem_82 {m : Γ.P → ℤ} (hm : AuxNs5212 m) : AuxNs3931 Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (of_mvpoly_lem_325 (g := fun π => max 1 (m π).natAbs + 1) (((AuxNs5212.const 1).max hm.aux_lem_505).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact of_mvpoly_lem_372 aux_sym_4553 (of_mvpoly_lem_298 aux_sym_4553 (le_max_left _ _) (aux_sym_768 aux_sym_4553 _))
        (of_mvpoly_lem_445 aux_sym_4553 (aux_sym_10347 aux_sym_4553 _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end aux_sym_5167.aux_sym_7037.AuxNs870
