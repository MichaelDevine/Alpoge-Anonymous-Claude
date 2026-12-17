import Proofs.MvPolynomial.MvpolyPolyFinrank19

noncomputable section

namespace aux_sym_5167.aux_sym_7037.RingHomComplexNs2

open scoped Classical

variable {P P' : Type} [AuxNs32 P] [AuxNs32 P'] {V : P → Type} {V' : P' → Type}

def aux_sym_9758 {ρ : P' → P} (h : AuxNs5212 ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((AuxStruct121.aux_sym_363 P').aux_sym_373 V') ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem aux_lem_11897 {R} (d : complexDef_57 V R) {ρ : P' → P} (h : AuxNs5212 ρ) (e : ∀ π, V (ρ π) → V' π) :
    complexDef_57 V' fun π y => R (ρ π) (y ∘ e π) := AuxNs111.pull d (aux_sym_9758 h e)

theorem complex_eq_lem_482 (D : MvpolyComplexAevalStruct) (T : MvpolyMatrixDetStruct2) {V' : P → Type} {φ} (h : aux_sym_9507 V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : complexDef_57 V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := AuxStruct121.aux_sym_363 P) V').aux_lem_373 (.aux_sym_169 _) c) (h.aux_sym_8752.pull (aux_sym_9758 .id' e))

theorem aux_lem_14529 (D : MvpolyComplexAevalStruct) {R} (d : complexDef_57 V R) {Γ : AuxStruct121} {ρ : Γ.P → P} (h : AuxNs5212 ρ) {a}
    (ha : AuxNs3301 Γ (fun π => V (ρ π)) a) : AuxNs111 Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (AuxNs111.pull d (Hom.aux_sym_373 (Γ := AuxStruct121.aux_sym_363 P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem complex_eq_lem_37 (D : MvpolyComplexAevalStruct) (T : MvpolyMatrixDetStruct2) {R} (d : complexDef_57 V R) {I S} (h : auxDef_8412 V I S) :
    complexDef_57 I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : complexDef_57 (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    complex_eq_lem_482 D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : complexDef_57 (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.fld_1068 (Γ := (AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      AuxNs111.pull (Γ := ((AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => V π ⊕ I π).aux_sym_204 I) g (ρ.toAuxStruct7 j)
  refine D.complex_fld_20 (Γ := (AuxStruct121.aux_sym_363 P).aux_sym_373 I) fun Γ' ρ a ha => D.and (aux_lem_14529 D d ρ.aux_sym_939 ha) ?_
  exact aux_lem_14529 D g' ρ.aux_sym_939 (T.elim ha ((D.var (Γ := AuxStruct121.aux_sym_363 P) I).pull ρ))

theorem map {I S} (h : auxDef_8412 V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem aux_lem_150 {I S} (h : auxDef_8412 V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end aux_sym_5167.aux_sym_7037.RingHomComplexNs2
