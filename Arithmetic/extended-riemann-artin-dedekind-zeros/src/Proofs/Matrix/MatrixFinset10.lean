module

public import Proofs.Matrix.MatrixTendstoEventually11

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5798

variable {ρ κ ρ' κ' h_step_5723 h_step_54886 : Type} {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_lem_26103 [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ}
    {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

theorem aux_lem_4578 [DecidableEq ρ] {Q : aux_sym_1917 auxDef_9505 → Prop} {x : ρ → aux_sym_1917 auxDef_9505} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (aux_sym_10109.aux_decl_431 x β).AuxNs91 Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure AuxNs5559 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem AuxNs5559.aux_sym_39 {ρ₁ κ₁ h_step_18162 h_step_42326 : Type} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {t : aux_sym_10109 auxDef_9505 ρ₁ κ₁}
    {t' : aux_sym_10109 auxDef_9505 h_step_18162 h_step_42326} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → h_step_18162} {g₁ : κ₁ → h_step_42326}
    (h : AuxNs5559 s s' e g)
    (h₁ : AuxNs5559 t t' e₁ g₁) : AuxNs5559 (s.aux_sym_39 t) (s'.aux_sym_39 t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem AuxNs5559.aux_sym_169 (s : aux_sym_10109 auxDef_9505 ρ κ) : AuxNs5559 s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem AuxNs5559.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : auxDef_6965 auxDef_9505} (hf : matrixDef_257 I E f) {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91
    (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : AuxNs5559 s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [Matrix.one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def AuxNs199 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), AuxNs5559 s s' e g

theorem AuxNs199.aux_sym_169 (s : aux_sym_10109 auxDef_9505 ρ κ) : AuxNs199 s s := by
  exact ⟨.refl _, .refl _, .aux_sym_169 s⟩

theorem AuxNs199.symm {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (h : AuxNs199 s s') : AuxNs199 s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem AuxNs199.trans {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {s'' : aux_sym_10109 auxDef_9505 h_step_5723 h_step_54886} (h : AuxNs199 s s')
    (h' : AuxNs199 s' s'') :
    AuxNs199 s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem AuxNs199.aux_sym_39 {ρ₁ κ₁ h_step_18162 h_step_42326 : Type} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {t : aux_sym_10109 auxDef_9505 ρ₁ κ₁}
    {t' : aux_sym_10109 auxDef_9505 h_step_18162 h_step_42326} (h : AuxNs199 s s') (h₁ : AuxNs199 t t') : AuxNs199 (s.aux_sym_39 t) (s'.aux_sym_39 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.aux_sym_39 h₁⟩

theorem aux_lem_13837 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') : AuxNs199 (s.aux_sym_39 s') (s'.aux_sym_39 s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem aux_lem_24938 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (s'' : aux_sym_10109 auxDef_9505 h_step_5723 h_step_54886) :
    AuxNs199 ((s.aux_sym_39 s').aux_sym_39 s'') (s.aux_sym_39 (s'.aux_sym_39 s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def aux_sym_209 : aux_sym_10109 auxDef_9505 Empty Empty := aux_sym_10109.aux_decl_431 Empty.elim Empty.elim

theorem aux_lem_13136 {Q : aux_sym_1917 auxDef_9505 → Prop} : aux_sym_209.AuxNs91 Q := by
  exact ⟨nofun, nofun⟩

theorem aux_lem_3935 (s : aux_sym_10109 auxDef_9505 ρ κ) : AuxNs199 (aux_sym_209.aux_sym_39 s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem AuxNs199.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : auxDef_6965 auxDef_9505} (hf : matrixDef_257 I E f) {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91
    (aux_sym_141 I E))
    (hs' : s'.AuxNs91 (aux_sym_141 I E)) (h : AuxNs199 s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure AuxStruct293 : Type 1 where
  {ρ : Type}
  {κ : Type}
  [h_step_32871 : Fintype ρ]
  [h_step_27489 : DecidableEq ρ]
  [h_step_19933 : Fintype κ]
  {s : aux_sym_10109 auxDef_9505 ρ κ}
  valid : s.AuxNs91 (aux_sym_141 I E)

attribute [instance] AuxStruct293.h_step_32871 AuxStruct293.h_step_27489 AuxStruct293.h_step_19933

instance : Setoid (AuxStruct293 I E) := ⟨fun a b => AuxNs199 a.s b.s, fun a => AuxNs199.aux_sym_169 a.s, AuxNs199.symm, AuxNs199.trans⟩

variable (I E) in
def AuxNs2220 : Type 1 := Quotient (inferInstance : Setoid (AuxStruct293 I E))

def aux_sym_205 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91
    (aux_sym_141 I E)) : AuxNs2220 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem AuxNs2220.aux_sym_294 {p : AuxNs2220 I E → Prop} (a : AuxNs2220 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)), p (aux_sym_205 hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (AuxNs2220 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨aux_lem_26103 a.valid b.valid⟩) fun _ _ h _ _ h' => AuxNs199.aux_sym_39 h h'⟩

instance : Zero (AuxNs2220 I E) := ⟨aux_sym_205 aux_lem_13136⟩

theorem aux_eq_lem_623 [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : aux_sym_10109 auxDef_9505 ρ κ}
    {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) :
    aux_sym_205 hs + aux_sym_205 hs' = aux_sym_205 (aux_lem_26103 hs hs') := rfl

theorem AuxNs2220.aux_eq_lem_85 (a b c : AuxNs2220 I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (aux_lem_24938 x.s y.s z.s)

theorem AuxNs2220.aux_eq_lem_257 (a b : AuxNs2220 I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (aux_lem_13837 x.s y.s)

theorem AuxNs2220.aux_eq_lem_108 (a : AuxNs2220 I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (aux_lem_3935 x.s)

instance : AddCommMonoid (AuxNs2220 I E) where
  add_assoc := AuxNs2220.aux_eq_lem_85
  zero_add := AuxNs2220.aux_eq_lem_108
  add_zero a := (AuxNs2220.aux_eq_lem_257 a 0).trans (AuxNs2220.aux_eq_lem_108 a)
  add_comm := AuxNs2220.aux_eq_lem_257
  nsmul := nsmulRec

def auxDef_7510 (f : auxDef_6965 auxDef_9505) (a : AuxNs2220 I E) : ℝ := f (Quotient.out a).s

theorem aux_eq_lem_5045 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : auxDef_6965 auxDef_9505} (hf : matrixDef_257 I E f)
    {s : aux_sym_10109 auxDef_9505 ρ κ}
    (hs : s.AuxNs91 (aux_sym_141 I E)) : auxDef_7510 f (aux_sym_205 hs) = f s := by
  exact AuxNs199.eq hf (Quotient.out (aux_sym_205 hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : AuxStruct293 I E))

def auxDef_2995 (Δ : AuxNs2220 I E → ℝ) : auxDef_6965 auxDef_9505 := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.AuxNs91 (aux_sym_141 I E)), a = aux_sym_205 hs)

theorem aux_eq_lem_1566 [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : AuxNs2220 I E → ℝ) {s : aux_sym_10109 auxDef_9505 ρ κ}
    (hs : s.AuxNs91 (aux_sym_141 I E)) : auxDef_2995 Δ s = Δ (aux_sym_205 hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨aux_sym_205 hs, _, _, _, hs, rfl⟩ : ∃ a : AuxNs2220 I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.AuxNs91 (aux_sym_141 I E)), a = aux_sym_205 hs)
  exact congrArg Δ (h.trans (Quotient.sound (AuxNs199.aux_sym_169 s)))

end aux_sym_4249.AuxNs65.AuxNs5798
