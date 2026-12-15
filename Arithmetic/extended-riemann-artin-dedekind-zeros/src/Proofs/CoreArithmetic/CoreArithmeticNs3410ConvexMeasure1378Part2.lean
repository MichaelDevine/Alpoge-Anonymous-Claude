module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

variable {ρ κ ρ' κ' h_step_hyp_6558 h_step_hyp_61990 : Type} {I : Finset matrixDef_658} {E : Finset ℝ}

theorem convex_measure_prop_lem_1378 [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

theorem core_arithmetic_eq_lem_3492 [DecidableEq ρ] {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {x : ρ → ConvexMeasureNs406 matrixDef_658} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (WittSubspaceNs1120.prod_eq_lem_8 x β).CoreArithmeticModelNs Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure CoreArithmeticNs3258 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem CoreArithmeticNs3258.core_arithmetic_prop_lem_8 {ρ₁ κ₁ h_step_hyp_20530 h_step_hyp_47846 : Type} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁}
    {t' : WittSubspaceNs1120 matrixDef_658 h_step_hyp_20530 h_step_hyp_47846} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → h_step_hyp_20530} {g₁ : κ₁ → h_step_hyp_47846}
    (h : CoreArithmeticNs3258 s s' e g)
    (h₁ : CoreArithmeticNs3258 t t' e₁ g₁) : CoreArithmeticNs3258 (s.core_arithmetic_prop_lem_8 t) (s'.core_arithmetic_prop_lem_8 t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem CoreArithmeticNs3258.core_arithmetic_eq_lem_114 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) : CoreArithmeticNs3258 s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem CoreArithmeticNs3258.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : MatrixStruct66 matrixDef_658} (hf : IsMatrixNeZeroPred10 I E f) {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs
    (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : CoreArithmeticNs3258 s s' e g) : f s ≤ f s' := by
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

def MatrixLinearNs62 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), CoreArithmeticNs3258 s s' e g

theorem MatrixLinearNs62.core_arithmetic_eq_lem_114 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) : MatrixLinearNs62 s s := by
  exact ⟨.refl _, .refl _, .core_arithmetic_eq_lem_114 s⟩

theorem MatrixLinearNs62.symm {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (h : MatrixLinearNs62 s s') : MatrixLinearNs62 s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem MatrixLinearNs62.trans {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {s'' : WittSubspaceNs1120 matrixDef_658 h_step_hyp_6558 h_step_hyp_61990} (h : MatrixLinearNs62 s s')
    (h' : MatrixLinearNs62 s' s'') :
    MatrixLinearNs62 s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem MatrixLinearNs62.core_arithmetic_prop_lem_8 {ρ₁ κ₁ h_step_hyp_20530 h_step_hyp_47846 : Type} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} {t : WittSubspaceNs1120 matrixDef_658 ρ₁ κ₁}
    {t' : WittSubspaceNs1120 matrixDef_658 h_step_hyp_20530 h_step_hyp_47846} (h : MatrixLinearNs62 s s') (h₁ : MatrixLinearNs62 t t') : MatrixLinearNs62 (s.core_arithmetic_prop_lem_8 t) (s'.core_arithmetic_prop_lem_8 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.core_arithmetic_prop_lem_8 h₁⟩

theorem abs_lt_lem_222 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') : MatrixLinearNs62 (s.core_arithmetic_prop_lem_8 s') (s'.core_arithmetic_prop_lem_8 s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem core_arithmetic_prop_lem_2912 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (s' : WittSubspaceNs1120 matrixDef_658 ρ' κ') (s'' : WittSubspaceNs1120 matrixDef_658 h_step_hyp_6558 h_step_hyp_61990) :
    MatrixLinearNs62 ((s.core_arithmetic_prop_lem_8 s').core_arithmetic_prop_lem_8 s'') (s.core_arithmetic_prop_lem_8 (s'.core_arithmetic_prop_lem_8 s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def witt_subspace_exists_lem_2 : WittSubspaceNs1120 matrixDef_658 Empty Empty := WittSubspaceNs1120.prod_eq_lem_8 Empty.elim Empty.elim

theorem core_arithmetic_eq_lem_10162 {Q : ConvexMeasureNs406 matrixDef_658 → Prop} : witt_subspace_exists_lem_2.CoreArithmeticModelNs Q := by
  exact ⟨nofun, nofun⟩

theorem abs_eq_lem_194 (s : WittSubspaceNs1120 matrixDef_658 ρ κ) : MatrixLinearNs62 (witt_subspace_exists_lem_2.core_arithmetic_prop_lem_8 s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem MatrixLinearNs62.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : MatrixStruct66 matrixDef_658} (hf : IsMatrixNeZeroPred10 I E f) {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs
    (Local2 I E))
    (hs' : s'.CoreArithmeticModelNs (Local2 I E)) (h : MatrixLinearNs62 s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure CoreArithmeticStruct446 : Type 1 where
  {ρ : Type}
  {κ : Type}
  [val_fld_4004 : Fintype ρ]
  [val_fld_3370 : DecidableEq ρ]
  [val_fld_2488 : Fintype κ]
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
  valid : s.CoreArithmeticModelNs (Local2 I E)

attribute [instance] CoreArithmeticStruct446.val_fld_4004 CoreArithmeticStruct446.val_fld_3370 CoreArithmeticStruct446.val_fld_2488

instance : Setoid (CoreArithmeticStruct446 I E) := ⟨fun a b => MatrixLinearNs62 a.s b.s, fun a => MatrixLinearNs62.core_arithmetic_eq_lem_114 a.s, MatrixLinearNs62.symm, MatrixLinearNs62.trans⟩

variable (I E) in
def ArtinGaloisNs950 : Type 1 := Quotient (inferInstance : Setoid (CoreArithmeticStruct446 I E))

def IsSubmoduleIffPred [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs
    (Local2 I E)) : ArtinGaloisNs950 I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem ArtinGaloisNs950.propIndicator {p : ArtinGaloisNs950 I E → Prop} (a : ArtinGaloisNs950 I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)), p (IsSubmoduleIffPred hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (ArtinGaloisNs950 I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨convex_measure_prop_lem_1378 a.valid b.valid⟩) fun _ _ h _ _ h' => MatrixLinearNs62.core_arithmetic_prop_lem_8 h h'⟩

instance : Zero (ArtinGaloisNs950 I E) := ⟨IsSubmoduleIffPred core_arithmetic_eq_lem_10162⟩

theorem core_arithmetic_eq_lem_828 [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs (Local2 I E)) (hs' : s'.CoreArithmeticModelNs (Local2 I E)) :
    IsSubmoduleIffPred hs + IsSubmoduleIffPred hs' = IsSubmoduleIffPred (convex_measure_prop_lem_1378 hs hs') := rfl

theorem ArtinGaloisNs950.core_arithmetic_eq_lem_96 (a b c : ArtinGaloisNs950 I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (core_arithmetic_prop_lem_2912 x.s y.s z.s)

theorem ArtinGaloisNs950.core_arithmetic_eq_lem_280 (a b : ArtinGaloisNs950 I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (abs_lt_lem_222 x.s y.s)

theorem ArtinGaloisNs950.core_arithmetic_eq_lem_112 (a : ArtinGaloisNs950 I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (abs_eq_lem_194 x.s)

instance : AddCommMonoid (ArtinGaloisNs950 I E) where
  add_assoc := ArtinGaloisNs950.core_arithmetic_eq_lem_96
  zero_add := ArtinGaloisNs950.core_arithmetic_eq_lem_112
  add_zero a := (ArtinGaloisNs950.core_arithmetic_eq_lem_280 a 0).trans (ArtinGaloisNs950.core_arithmetic_eq_lem_112 a)
  add_comm := ArtinGaloisNs950.core_arithmetic_eq_lem_280
  nsmul := nsmulRec

def coreArithmeticDef_1586 (f : MatrixStruct66 matrixDef_658) (a : ArtinGaloisNs950 I E) : ℝ := f (Quotient.out a).s

theorem core_arithmetic_eq_lem_7802 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : MatrixStruct66 matrixDef_658} (hf : IsMatrixNeZeroPred10 I E f)
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    (hs : s.CoreArithmeticModelNs (Local2 I E)) : coreArithmeticDef_1586 f (IsSubmoduleIffPred hs) = f s := by
  exact MatrixLinearNs62.eq hf (Quotient.out (IsSubmoduleIffPred hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : CoreArithmeticStruct446 I E))

def IsCoreArithmeticExistsPred118 (Δ : ArtinGaloisNs950 I E → ℝ) : MatrixStruct66 matrixDef_658 := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.CoreArithmeticModelNs (Local2 I E)), a = IsSubmoduleIffPred hs)

theorem core_arithmetic_eq_lem_2244 [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : ArtinGaloisNs950 I E → ℝ) {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    (hs : s.CoreArithmeticModelNs (Local2 I E)) : IsCoreArithmeticExistsPred118 Δ s = Δ (IsSubmoduleIffPred hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨IsSubmoduleIffPred hs, _, _, _, hs, rfl⟩ : ∃ a : ArtinGaloisNs950 I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.CoreArithmeticModelNs (Local2 I E)), a = IsSubmoduleIffPred hs)
  exact congrArg Δ (h.trans (Quotient.sound (MatrixLinearNs62.core_arithmetic_eq_lem_114 s)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
