module

public import Proofs.Matrix.MatrixDetSubmoduleEq7

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

structure AuxNs12 (A : aux_sym_279) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.AuxNs457 S
attribute [instance] AuxNs12.fin

variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : aux_sym_279) : Setoid (AuxNs12 A) where
  r x y := ∃ e : x.ι ≃ y.ι, aux_decl_290 e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, aux_eq_lem_1975 _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, aux_eq_lem_8751, e.self_trans_symm, aux_eq_lem_1975]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← aux_eq_lem_8751, h, h']⟩ }

def AuxNs199 (A : aux_sym_279) : Type 1 := Quotient (inferInstance : Setoid (AuxNs12 A))

def aux_sym_205 (S : A.M.Sub ι) (h : A.AuxNs457 S) : AuxNs199 A := Quotient.mk _ ⟨ι, S, h⟩

theorem aux_iff_lem_71 {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : aux_sym_205 S h = aux_sym_205 S' h' ↔ ∃ e : ι ≃ κ, aux_decl_290 e S = S' :=
  Quotient.eq

theorem aux_eq_lem_13206 (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.AuxNs457 S) (h') : aux_sym_205 (aux_decl_290 e S) h' = aux_sym_205 S h :=
  (aux_iff_lem_71.2 ⟨e, rfl⟩).symm

theorem aux_eq_lem_16480 {S S' : A.M.Sub ι} (e : S = S') (h h') : aux_sym_205 S h = aux_sym_205 S' h' := by subst e; rfl

@[elab_as_elim]
theorem AuxNs199.aux_sym_294 {P : AuxNs199 A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.AuxNs457 S), P (aux_sym_205 S h))
    (a : AuxNs199 A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem aux_lem_13473 ⦃x x' : AuxNs12 A⦄ (h : x ≈ x') ⦃y y' : AuxNs12 A⦄ (h' : y ≈ y') :
    (⟨_, aux_decl_764 x.S y.S, aux_lem_33532 x.word y.word⟩ : AuxNs12 A) ≈ ⟨_, aux_decl_764 x'.S y'.S, aux_lem_33532 x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [aux_eq_lem_14011, h, h']⟩

instance : Add (AuxNs199 A) := ⟨Quotient.map₂ (fun x y => ⟨_, aux_decl_764 x.S y.S, aux_lem_33532 x.word y.word⟩) aux_lem_13473⟩
instance : Zero (AuxNs199 A) := ⟨aux_sym_205 (⊥ : A.M.Sub Empty) aux_sym_9692⟩

theorem aux_eq_lem_9884 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') (h'') :
    aux_sym_205 (aux_decl_764 S S') h'' = aux_sym_205 S h + aux_sym_205 S' h' := rfl

theorem AuxNs199.aux_eq_lem_257 (a b : AuxNs199 A) : a + b = b + a := by
  induction a using AuxNs199.aux_sym_294
  induction b using AuxNs199.aux_sym_294
  exact aux_iff_lem_71.2 ⟨_, aux_eq_lem_3489 _ _⟩

theorem AuxNs199.aux_eq_lem_85 (a b c : AuxNs199 A) : a + b + c = a + (b + c) := by
  induction a using AuxNs199.aux_sym_294
  induction b using AuxNs199.aux_sym_294
  induction c using AuxNs199.aux_sym_294
  exact aux_iff_lem_71.2 ⟨_, aux_eq_lem_7949 _ _ _⟩

theorem aux_eq_lem_2398 [IsEmpty ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) (a : AuxNs199 A) : aux_sym_205 S h + a = a := by
  induction a using AuxNs199.aux_sym_294
  exact aux_iff_lem_71.2 ⟨_, aux_eq_lem_15192 _ _⟩

instance : AddCommMonoid (AuxNs199 A) where
  add_assoc := AuxNs199.aux_eq_lem_85
  add_comm := AuxNs199.aux_eq_lem_257
  zero_add := aux_eq_lem_2398 _
  add_zero a := (AuxNs199.aux_eq_lem_257 a 0).trans (aux_eq_lem_2398 _ a)
  nsmul := nsmulRec

theorem aux_eq_zero_lem_1107 [IsEmpty ι] {S : A.M.Sub ι} (h : A.AuxNs457 S) : aux_sym_205 S h = 0 :=
  (add_zero _).symm.trans (aux_eq_lem_2398 h 0)

theorem aux_lem_15249 (g : aux_sym_4202 aux_sym_247) ⦃x y : AuxNs12 A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, aux_lem_15512 g x.word⟩ : AuxNs12 A) ≈ ⟨_, (A.act.hom g).app _ y.S, aux_lem_15512 g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).aux_sym_2216 _ _).symm.trans (congrArg _ h)⟩

instance : SMul (aux_sym_4202 aux_sym_247) (AuxNs199 A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, aux_lem_15512 g x.word⟩) (aux_lem_15249 g)⟩

theorem aux_eq_lem_12340 (g : aux_sym_4202 aux_sym_247) {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    g • aux_sym_205 S h = aux_sym_205 ((A.act.hom g).app ι S) (aux_lem_15512 g h) := rfl

instance : MulAction (aux_sym_4202 aux_sym_247) (AuxNs199 A) where
  one_smul a := by
    induction a using AuxNs199.aux_sym_294
    exact aux_eq_lem_16480 (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using AuxNs199.aux_sym_294
    exact aux_eq_lem_16480 (A.act.mul g h _ _) _ _

theorem AuxNs199.aux_eq_lem_141 (g : aux_sym_4202 aux_sym_247) (a b : AuxNs199 A) : g • (a + b) = g • a + g • b := by
  induction a using AuxNs199.aux_sym_294
  induction b using AuxNs199.aux_sym_294
  exact aux_eq_lem_16480 (aux_eq_lem_12240 _ _ _) _ _

end aux_sym_4249.AuxNs5466
