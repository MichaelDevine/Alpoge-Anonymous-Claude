module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs3282
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Matrix
universe u

private theorem core_arithmetic_iff_lem_94 {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ μ ι' κ' : Type}

theorem matrix_eq_lem_2326 (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℤ t = t := by ext; simp
theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_zero_lem_132 : matrixMatrixDef_262 R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem core_arithmetic_eq_of_matrix_lem_752 (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (-t) = -matrixMatrixDef_262 R t := Matrix.map_neg _ Int.cast_neg t
theorem matrix_linear_eq_lem_5248 (f : κ → ι) : matrixMatrixDef_262 R (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 R f := submodule_iff_lem_204 (Int.castRingHom R) f
theorem matrix_eq_lem_312 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 R (s * t) =
    matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem core_arithmetic_eq_of_matrix_lem_584 (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    matrixMatrixDef_262 R (fromRows s t) = fromRows (matrixMatrixDef_262 R s) (matrixMatrixDef_262 R t) := by ext (i | i) j <;> rfl
theorem core_arithmetic_eq_of_matrix_lem_40 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrixMatrixDef_262 R (fromCols s t) = fromCols (matrixMatrixDef_262 R s) (matrixMatrixDef_262 R t) := by ext i (j | j) <;> rfl
theorem core_arithmetic_eq_of_matrix_lem_130 (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrixMatrixDef_262 R (fromBlocks s 0 0 t) = fromBlocks (matrixMatrixDef_262 R s) 0 0 (matrixMatrixDef_262 R t) := by
  ext (i | i) (j | j) <;> simp
theorem matrix_exists_lem_248 [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrixMatrixDef_262 ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem core_arithmetic_eq_of_matrix_lem_222 (s : Matrix κ ι R) (t : Matrix μ ι R) :
    tensorLiouvilleDef_10 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = tensorLiouvilleDef_10 s ⊥ ⊓ tensorLiouvilleDef_10 t ⊥ :=
  Sub.submodule_iff_lem_212 fun x => by simp only [Sub.matrix_linear_iff_lem_16, Sub.matrix_linear_iff_of_matrix_lem, Sub.submodule_iff_lem_2, matrix_eq_lem_2080,
      core_arithmetic_iff_lem_94]

theorem core_arithmetic_le_of_matrix_lem_36 (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    submodule_abs_le_of_matrix_lem v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.sum_le_of_matrix_lem_28 (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.matrix_mem_lem_262] at this
  exact this.trans fun _ hx => Sub.submodule_iff_lem_6.2 fun j => h i (Sub.submodule_iff_lem_6.1 hx j)

theorem matrix_eq_lem_180 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  simp only [Sub.submodule_abs_le_of_matrix_lem]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_310 (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (fromBlocks v 0 0 v') (Sum.elim U U') = (submodule_abs_le_of_matrix_lem v U).convex_measure_eq_lem_4092 (submodule_abs_le_of_matrix_lem v' U') := by
  classical
  have hl : submodule_abs_le_of_matrix_lem (fromRows v (0 : Matrix ι' κ R)) U =
      (submodule_abs_le_of_matrix_lem v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.convex_measure_eq_of_matrix_lem, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : submodule_abs_le_of_matrix_lem (fromRows (0 : Matrix ι κ' R) v') U' =
      (submodule_abs_le_of_matrix_lem v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.convex_measure_eq_of_matrix_lem, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, matrix_eq_lem_180, hl, hr, ← Sub.matrix_eq_lem_624,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matrix_eq_lem]

theorem matrix_eq_lem_2624 (U : κ → M.Sub Unit) : Sub.coreArithmeticDef_34 U = submodule_abs_le_of_matrix_lem (IsCoreArithmeticExistsPred526 R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => IsCoreArithmeticExistsPred526 R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [IsCoreArithmeticExistsPred526, one_apply, eq_comm]
  rw [Sub.convex_measure_eq_of_matrix_lem_92, e, Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_matrix_lem_714 (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.convex_measure_eq_lem_4092 X' ⊓ tensorLiouvilleDef_10 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ tensorLiouvilleDef_10 k ⊥).map p ⊓ (X' ⊓ tensorLiouvilleDef_10 k' ⊥).map p' := Sub.submodule_iff_lem_212 fun y => by
  simp only [Sub.polynomial_rings_iff_lem_6, Sub.matrix_linear_iff_lem_16, Sub.matrix_linear_iff_lem_678, Sub.matrix_linear_iff_of_matrix_lem, Sub.submodule_iff_lem_2, matrix_eq_lem_2080,
      matrix_eq_lem_1444,
    matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172, add_zero, zero_add, core_arithmetic_iff_lem_94, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
end Calculus

structure CoreArithmeticCalculusNs (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [val_fld_3768 : Fintype ρ]
  [val_fld_5940 : Fintype κ]
  [val_fld_1336 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] CoreArithmeticCalculusNs.val_fld_3768 CoreArithmeticCalculusNs.val_fld_5940 CoreArithmeticCalculusNs.val_fld_1336

namespace CoreArithmeticCalculusNs
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R}

def eval (d : CoreArithmeticCalculusNs A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) (fun i => U (d.a i)) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R d.k) ⊥).map (matrixMatrixDef_262 R d.p)

def gen (a : A) : CoreArithmeticCalculusNs A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) : CoreArithmeticCalculusNs A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def convex_measure_prop_lem_8 (d d' : CoreArithmeticCalculusNs A ι) : CoreArithmeticCalculusNs A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem matrix_eq_lem_812 (a : A) : (gen a).eval U = U a := by
  have h0 : tensorLiouvilleDef_10 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (matrixMatrixDef_262 R (1 : Matrix Unit Unit ℤ))
      (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, matrix_inj_exists_lem_8, matrix_eq_zero_lem_132, h0, inf_top_eq, Sub.matrix_eq_lem]
  simp only [Sub.submodule_abs_le_of_matrix_lem, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.matrix_eq_lem]

theorem core_arithmetic_eq_of_matrix_lem_12 (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) :
    (d.map t).eval U = (d.eval U).map (matrixMatrixDef_262 R t) := by
  unfold eval
  rw [Sub.matrix_eq_lem_46, ← matrix_eq_lem_312]
  rfl

theorem core_arithmetic_eq_lem_4156 (d d' : CoreArithmeticCalculusNs A ι) : (d.convex_measure_prop_lem_8 d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (matrixMatrixDef_262 R (fromCols d.p 0)) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, core_arithmetic_eq_of_matrix_lem_40, core_arithmetic_eq_of_matrix_lem_130, core_arithmetic_eq_of_matrix_lem_584, core_arithmetic_eq_of_matrix_lem_130, core_arithmetic_eq_of_matrix_lem_40,
      core_arithmetic_eq_of_matrix_lem_752, matrix_eq_zero_lem_132,
    core_arithmetic_eq_of_matrix_lem_310, core_arithmetic_eq_of_matrix_lem_714]
  rfl

theorem mvpoly_poly_eq_lem_1350 {M : CoreArithmeticNs170.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : ConvexMeasureNs104 (Set.range U) ι S) : ∃ d : CoreArithmeticCalculusNs A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (CoreArithmeticNs170.convex_measure_eq_lem_716 U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.mvpoly_poly_abs_eq_lem
  obtain ⟨c, k', hc, rfl⟩ := matrix_exists_lem_248 k
  obtain ⟨c', p', hc', rfl⟩ := matrix_exists_lem_248 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, IsCoreArithmeticExistsPred526 ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.matrix_linear_eq_of_matrix_lem_842 hc', Sub.matrix_linear_eq_of_matrix_lem_1384 hc]
  show Sub.map _ (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ (IsCoreArithmeticExistsPred526 ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [matrix_linear_eq_lem_5248, ← matrix_eq_lem_2624, e]

theorem core_arithmetic_eq_lem_4750 {M : ConvexMeasureNs826.{u} R} (U : A → M.Sub Unit) (d : CoreArithmeticCalculusNs A ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (d.eval U) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, matrix_eq_lem_312, matrix_eq_lem_312, core_arithmetic_eq_of_matrix_lem_584, ← Sub.convex_measure_eq_of_matrix_lem, ← Sub.convex_measure_eq_of_matrix_lem]
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := M) (matrixMatrixDef_262 R d.p) ((submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) fun i => U (d.a i)) ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_262 R d.k) ⊥)
  have h2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := M) (matrixMatrixDef_262 R d.k) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) fun i => U (d.a i))
  have h3 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (M := M) (fromRows (matrixMatrixDef_262 R d.k) (matrixMatrixDef_262 R d.p)) (submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 R d.v) fun i => U (d.a i))
  rw [core_arithmetic_eq_of_matrix_lem_222, ← inf_assoc] at h3
  linarith
end CoreArithmeticCalculusNs

end CoreArithmeticNs3282
end PlacedTensorLiouville
