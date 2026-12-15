module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFamilyLogAbsLe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [matrix_sum_iff_lem_12, matrixDef_274, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem convex_measure_eq_of_matrix_lem_10 (d : ConvexMeasureNs62 A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.matrixDef_868 S' t' = d.matrixDef_868 S t := by
  have h₁ : S' = combinatoricsGraphDef_24 e S := CoreArithmeticNs170.Sub.ext fun x => (hm x).trans matrix_linear_iff_lem_1054.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.matrix_linear_eq_of_matrix_lem_244 e (Equiv.refl κ) hS]

def CoreArithmeticNs3616 (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, PlacedTensorLiouville.arithmeticAction A.M.W g x ∈ S.1 ∧ PlacedTensorLiouville.arithmeticAction A.M.W t' x = PlacedTensorLiouville.arithmeticAction A.M.W t (PlacedTensorLiouville.arithmeticAction A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem convex_measure_iff_of_matrix_lem_2 {g : Matrix ι ι' ℚ} : CoreArithmeticNs3616 g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' - t * g) ⊥ := by
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  simp only [CoreArithmeticNs3616, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem convex_measure_iff_of_matrix_lem_6 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    CoreArithmeticNs3616 g (combinatoricsGraphDef_24 e S') (t'.submatrix id e.symm) S t ↔ CoreArithmeticNs3616 (g.submatrix id e) S' t' S t := by
  simp only [CoreArithmeticNs3616, matrix_linear_iff_lem_1054, matrix_linear_eq_of_matrix_lem_92, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem convex_measure_iff_of_matrix_lem_8 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    CoreArithmeticNs3616 g S' t' (combinatoricsGraphDef_24 e S) (t.submatrix id e.symm) ↔ CoreArithmeticNs3616 (g.submatrix e id) S' t' S t := by
  simp only [CoreArithmeticNs3616, matrix_linear_iff_lem_1054, matrix_linear_eq_of_matrix_lem_92, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section Below
variable {ι ι' κ κ' : ℕ → Type}

def ConvexMeasurePermNs (σ : ConvexMeasureNs1342) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp (ε * σ.u J))

theorem _root_.PlacedTensorLiouville.ConvexMeasureNs1342.tendsto_log_eventually_lem_2 (σ : ConvexMeasureNs1342) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendsto_eq_lem_376.eventually_gt_atTop 0

theorem convex_measure_eq_of_matrix_abs_lem {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : ConvexMeasurePermNs σ g := by
  intro ε hε
  filter_upwards [σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem matrix_lt_lem_74 (f : ∀ J, ι J → ι' J) : ConvexMeasurePermNs σ fun J => IsCoreArithmeticExistsPred526 ℚ (f J) :=
  convex_measure_eq_of_matrix_abs_lem fun J k i => by unfold IsCoreArithmeticExistsPred526; split_ifs <;> simp

theorem matrix_eq_lem_14 : ConvexMeasurePermNs σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := convex_measure_eq_of_matrix_abs_lem fun J k i => by simp

theorem ConvexMeasurePermNs.mvpoly_poly_eq_lem_14 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ConvexMeasurePermNs σ g) : ConvexMeasurePermNs σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J matrix_eq_zero_lem_168 k i => by simpa using matrix_eq_zero_lem_168 k i

theorem ConvexMeasurePermNs.matrix_eq_lem_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : ConvexMeasurePermNs σ g)
    (h' : ConvexMeasurePermNs σ g') : ConvexMeasurePermNs σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J matrix_eq_zero_lem_168 hJ' k i
  cases k with
  | inl k => exact matrix_eq_zero_lem_168 k i
  | inr k => exact hJ' k i

theorem ConvexMeasurePermNs.convex_measure_eq_of_matrix_lem_4 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ConvexMeasurePermNs σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : ConvexMeasurePermNs σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ matrix_eq_zero_lem_168 _ _ => matrix_eq_zero_lem_168 _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def Below (σ : ConvexMeasureNs1342) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, ConvexMeasurePermNs σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), CoreArithmeticNs3616 (g J) (S' J) (t' J) (S J) (t J)

theorem matrix_iff_lem_78 {l' l : ConvexMeasureNs644 A σ} : l' ≤ l ↔ Below σ l'.S l'.t l.S l.t := by
  simp only [Below, convex_measure_iff_of_matrix_lem_2]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem convex_measure_iff_lem_232 (e : ∀ J, ι' J ≃ κ' J) :
    Below σ (fun J => combinatoricsGraphDef_24 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ Below σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun _ => id) fun J => e J, h.mono fun J => (convex_measure_iff_of_matrix_lem_6 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun _ => id) fun J => (e J).symm, h.mono fun J matrix_eq_zero_lem_168 => (convex_measure_iff_of_matrix_lem_6 (e J)).2 ?_⟩
    simpa using matrix_eq_zero_lem_168

theorem convex_measure_iff_lem_356 (e : ∀ J, ι J ≃ κ J) :
    Below σ S' t' (fun J => combinatoricsGraphDef_24 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ Below σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun J => e J) fun _ => id, h.mono fun J => (convex_measure_iff_of_matrix_lem_8 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun J => (e J).symm) fun _ => id, h.mono fun J matrix_eq_zero_lem_168 => (convex_measure_iff_of_matrix_lem_8 (e J)).2 ?_⟩
    simpa using matrix_eq_zero_lem_168

theorem convex_measure_iff_lem_146 {w r n} {l : ConvexMeasureNs644 A σ} : convexMeasureDef_16 S t w r n ≤ l ↔ Below σ S t l.S l.t :=
  matrix_iff_lem_78.trans (convex_measure_iff_lem_232 _)

theorem convex_measure_iff_lem_278 {w r n} {l : ConvexMeasureNs644 A σ} : l ≤ convexMeasureDef_16 S t w r n ↔ Below σ l.S l.t S t :=
  matrix_iff_lem_78.trans (convex_measure_iff_lem_356 _)

theorem convex_measure_iff_lem_150 {w r n w' r' n'} : (convexMeasureDef_16 S' t' w' r' n' : ConvexMeasureNs644 A σ) ≤ convexMeasureDef_16 S t w r n ↔ Below σ S' t' S t :=
  convex_measure_iff_lem_146.trans (convex_measure_iff_lem_356 _)

theorem convex_measure_iff_lem_12 {φ : ℝ} {l : ConvexMeasureNs644 A σ} : mvpolyPolyDef_12 (-φ) o ≤ l ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => IsExpLePred34 (σ.u J) (-φ) • 1) l.S l.t :=
  matrix_iff_lem_78.trans (convex_measure_iff_lem_232 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => IsExpLePred34 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem convex_measure_iff_lem_72 {φ : ℝ} {w r n} : mvpolyPolyDef_12 (-φ) o ≤ (convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ) ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => IsExpLePred34 (σ.u J) (-φ) • 1) S t :=
  convex_measure_iff_lem_12.trans (convex_measure_iff_lem_356 _)

theorem convex_measure_eq_lem_1938 (d : ConvexMeasureNs62 A) {w r n} (J : ℕ) :
    d.matrixDef_868 ((convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ).S J) ((convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ).t J) = d.matrixDef_868 (S J) (t J) :=
  d.matrix_linear_eq_of_matrix_lem_244 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end Below

section Window
variable {κ : Type} [Fintype κ]

theorem convex_measure_iff_lem_340 (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) (x) :
    x ∈ (matrixDef_70 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [matrixDef_70, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, ← Finset.inf_univ_eq_iInf, and_iff_left (CoreArithmeticNs170.Sub.submodule_iff_lem_4 _)]
  refine (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_1006 (M := A.M.toCoreArithmeticNs170)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.trans ?_
  congr! 1
  funext a
  simp [PlacedTensorLiouville.arithmeticAction]

variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem matrix_tendsto_eq_lem_4 (φ : ℝ) (l : κ → ConvexMeasureNs644 A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (S J) ⊤) (Matrix.fromCols (t J) (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => CoreArithmeticNs170.Sub.matrix_eq_lem (R.U (l i)) ▸ congrArg (CoreArithmeticNs170.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendsto_card_eq_of_matrix_lem_2 d φ _ l).congr fun J => ?_
  congr 1
  refine (convex_measure_eq_of_matrix_lem_10 d ((e J).sumCongr (Equiv.refl Unit)) (matrix_eq_lem_2344 l J) (fun x => ?_) ?_).symm
  · rw [convex_measure_iff_lem_340, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, and_iff_left (CoreArithmeticNs170.Sub.submodule_iff_lem_4 _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixMatrixDef_296, ht, Matrix.fromCols]

theorem matrix_tendsto_eq_lem_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (S J) ⊤) (Matrix.fromCols (t J) (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (R.U (convexMeasureDef_16 S t w r n))))) := by
  have h := matrix_tendsto_eq_lem_4 R φ (fun _ : Unit => convexMeasureDef_16 S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ matrix_linear_iff_lem_1054.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem matrix_tendsto_eq_lem_8 (φ : ℝ) (l l' : ConvexMeasureNs644 A σ) :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := matrix_tendsto_eq_lem_4 R φ (fun b => cond b l l') e (fun J => matrix_linear_prop_lem_1388 (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end ConvexMeasureNs644
end PlacedTensorLiouville
