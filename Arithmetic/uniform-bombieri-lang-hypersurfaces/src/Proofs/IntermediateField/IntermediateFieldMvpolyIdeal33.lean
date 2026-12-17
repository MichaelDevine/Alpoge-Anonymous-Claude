import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace91
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceIff2
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace AuxNs5378

variable {σ κ K K' K'' : Type} [Field K] [Algebra aux_sym_7787 K] [Field K'] [Algebra aux_sym_7787 K'] [Field K''] [Algebra aux_sym_7787 K''] {g g' : ℕ}
theorem AuxNs30.mono {P : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g P) (e : g ≤ g') : AuxNs30 g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem AuxNs620.aux_decl_157 {I : Ideal (MvPolynomial σ aux_sym_7787)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, AuxNs30 g P) : AuxNs620 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem AuxNs620.mono {I : Ideal (MvPolynomial σ aux_sym_7787)} (h : AuxNs620 g I) (e : g ≤ g') : AuxNs620 g' I := .aux_decl_157 h fun _ p => p.2.mono e
theorem AuxNs620.le {I J : Ideal (MvPolynomial σ aux_sym_7787)} (h : AuxNs620 g I) (e : ∀ P ∈ I, AuxNs30 g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem AuxNs547.aux_decl_157 {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : AuxNs547 g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem AuxNs547.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : AuxNs547 g I) (e : g ≤ g') : AuxNs547 g' I := .aux_decl_157 h fun _ p => p.2.trans e
theorem AuxNs620.aux_sym_1967 {I : Ideal (MvPolynomial σ aux_sym_7787)} (h : AuxNs620 g I) : AuxNs547 g I := .aux_decl_157 h fun _ p => p.2.1
theorem aux_sym_235.mono {y : κ → K} {a : K} (h : aux_sym_235 y g a) (e : g ≤ g') : aux_sym_235 y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem AuxNs1704.mono [Fintype σ] {a : σ → K} (h : AuxNs1704 g a) (e : g ≤ g') : AuxNs1704 g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem AuxNs7.mono {w : σ → K} {a : K} (h : AuxNs7 g w a) (e : g ≤ g') : AuxNs7 g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem aux_sym_10453.aux_sym_19 {z : σ → K} {z' : σ → K'} (h : aux_sym_10453 g' z z') (e : g ≤ g') : aux_sym_10453 g z z' := fun P p => h P (p.mono e)
theorem aux_sym_10453.symm {z : σ → K} {z' : σ → K'} (h : aux_sym_10453 g z z') : aux_sym_10453 g z' z := fun P p => (h P p).symm
theorem aux_sym_10453.trans {z : σ → K} {z' : σ → K'} {h_step_48239 : σ → K''} (h : aux_sym_10453 g z z') (h' : aux_sym_10453 g z' h_step_48239) : aux_sym_10453 g z h_step_48239 := fun P p => (h P p).trans (h' P p)
theorem aux_sym_10453.map (f : K →ₐ[aux_sym_7787] K') (z : σ → K) : aux_sym_10453 g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem aux_sym_7622.mono {S : Set (σ → K)} (h : aux_sym_7622 g S) (e : g ≤ g') : aux_sym_7622 g' S := fun z z' p => h z z' (p.aux_sym_19 e)
theorem aux_sym_11009.aux_sym_19 {p} {z : σ → K} (h : aux_sym_11009 g' p z) (e : g ≤ g') : aux_sym_11009 g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem aux_sym_11009.aux_sym_10448 {p} {z : σ → K} {z' : σ → K'} (h : aux_sym_11009 g p z) (h' : aux_sym_11009 g p z') : aux_sym_10453 g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem aux_sym_11009.self (z : σ → K) : aux_sym_11009 g (aux_sym_407 aux_sym_7787 z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem AuxNs620.aux_sym_3724 {I : Ideal (MvPolynomial σ aux_sym_7787)} (h : AuxNs620 g I) : aux_sym_7622 g {z : σ → K | I ≤ aux_sym_407 aux_sym_7787 z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem aux_sym_8288.aux_sym_19 {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : aux_sym_8288 g' O z O' z') (e : g ≤ g') : aux_sym_8288 g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem aux_lem_14828 {q : ℤ} (h : q.natAbs < g) : AuxStruct196 g (q : aux_sym_7787) := ((AuxNs6474.aux_sym_373 _).2.2.2.2.1 q le_rfl).mono h
theorem aux_lem_28408 (h : 1 ≤ g) : AuxStruct196 g (0 : aux_sym_7787) := by simpa using aux_lem_14828 (q := 0) h
theorem aux_lem_22122 (h : 2 ≤ g) : AuxStruct196 g (1 : aux_sym_7787) := by simpa using aux_lem_14828 (q := 1) h
theorem aux_lem_8133 {c : aux_sym_7787} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : AuxStruct196 g c) (b : m.degree ≤ g) : AuxNs30 g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, aux_lem_28408 h]⟩
theorem mvpoly_lem_295 {c : aux_sym_7787} (h : 1 ≤ g) (a : AuxStruct196 g c) : AuxNs30 g (C c : MvPolynomial σ aux_sym_7787) := aux_lem_8133 h a (by simp)
theorem aux_lem_18550 (h : 1 ≤ g) : AuxNs30 g (0 : MvPolynomial σ aux_sym_7787) := by simpa using mvpoly_lem_295 (σ := σ) h (aux_lem_28408 h)
theorem aux_lem_32190 (h : 2 ≤ g) : AuxNs30 g (1 : MvPolynomial σ aux_sym_7787) := mvpoly_lem_295 (by omega) (aux_lem_22122 h)
theorem aux_sym_10128 (h : 2 ≤ g) (i : σ) : AuxNs30 g (X i : MvPolynomial σ aux_sym_7787) := aux_lem_8133 (by omega) (aux_lem_22122 h) (by simp; omega)
theorem AuxNs30.aux_sym_9758 {P : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : AuxNs30 g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact aux_lem_28408 o⟩
theorem aeval_lem_68 {w : σ → K} {P} (h : AuxNs30 g P) (o : 2 ≤ g) : AuxNs7 g w (aeval w P) := ⟨P, 1, h, aux_lem_32190 o, by simp, by simp⟩
theorem aux_lem_23044 (w : σ → K) (o : 2 ≤ g) (i) : AuxNs7 g w (w i) := by simpa using aeval_lem_68 (w := w) (aux_sym_10128 o i) o
end AuxNs5378
