import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs5831

open aux_sym_4157 Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938

variable {X : AuxStruct121} (A : AuxNs4166 X)

def aux_sym_288 (X : AuxStruct121) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem aux_eq_lem_3937 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    aux_sym_288 X k f I (Fin.castAdd X.s k) = f := by
  simp [aux_sym_288]

theorem aux_eq_lem_11957 {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    aux_sym_288 X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [aux_sym_288, h]

@[simp] theorem aux_eq_lem_2957 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    aux_sym_288 X k f I (Fin.natAdd X.m b) = I b := by
  simp [aux_sym_288]

theorem aux_lem_21560 (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.aux_sym_1508 r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [aux_sym_271, AuxStruct121.y] using A.dual r (Fin.castAdd X.s i)

theorem aux_eq_lem_8514 (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.aux_sym_1508 r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [aux_sym_271] using A.dual r (finSumFinEquiv i)

include A in
theorem aux_eq_zero_lem_390 (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, aux_lem_21560, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def matrixDef_37 (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.aux_sym_1508 r (u i) / u i)

def matrixDef_283 (X : AuxStruct121) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem det_eq_lem_8 {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.aux_sym_1508 r (u i) / u i ∈ X.z.A) :
    X.z.val (aux_sym_7846 (⇑A.aux_sym_1508) u) = (matrixDef_37 A u).det := by
  unfold aux_sym_7846
  rw [AuxNs2937.det_eq_of_matrix_lem_29 X.z (Matrix.of fun r i => A.aux_sym_1508 r (u i) / u i) fun r i => hu r i]
  rfl

theorem det_eq_lem_44 {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (aux_sym_7846 X.D I) = (matrixDef_283 X I).det := by
  unfold aux_sym_7846
  rw [AuxNs2937.det_eq_of_matrix_lem_29 X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem det_finset_eq_lem (hS : AuxNs226) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.aux_sym_1508 (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (matrixDef_37 A (aux_sym_288 X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (matrixDef_283 X I).det *
      (X.row A.aux_sym_1508 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, matrixDef_37 A (aux_sym_288 X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [matrixDef_37, Matrix.of_apply, aux_eq_lem_11957 hi, aux_lem_21560]
    split_ifs <;> simp [AuxNs2937.aux_sym_290]
  have h2 : ∀ b, matrixDef_37 A (aux_sym_288 X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * matrixDef_37 A (aux_sym_288 X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [matrixDef_37, AuxStruct121.row, A.vertical] using hc b
  have hsub : (matrixDef_37 A (aux_sym_288 X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = matrixDef_283 X I := by
    ext a b
    simp [matrixDef_37, matrixDef_283, AuxStruct121.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [matrixDef_37, AuxStruct121.row, A.vertical]

include A in
theorem aux_eq_zero_lem_348 (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (aux_sym_6589 : v b = X.c (X.j i)) :
    aux_sym_7846 X.D v = 0 := by
  unfold aux_sym_7846
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [aux_sym_6589, aux_eq_zero_lem_390 A]

theorem aux_ne_zero_lem_307 (hT : ∀ b, X.T b ≠ 0) : aux_sym_7846 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold aux_sym_7846
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end aux_sym_5167.AuxNs436.AuxNs5831
