module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleFamilyLogAbsLe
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
  have key : ∀ z : ι → A.M.W, PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) z = fun k => z (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) fun k i h => by
      simp [matrixDef_274, ← Equiv.eq_symm_apply, h]
  refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem convex_measure_eq_of_matrix_lem_10 (d : ConvexMeasureNs62 A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.matrixDef_868 S' t' = d.matrixDef_868 S t := by
  have h₁ : S' = combinatoricsGraphDef_24 e S := CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => (hm x).trans matrix_linear_iff_lem_1054.symm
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
  simp only [CoreArithmeticNs3616, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem convex_measure_iff_of_matrix_lem_6 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    CoreArithmeticNs3616 g (combinatoricsGraphDef_24 e S') (t'.submatrix id e.symm) S t ↔ CoreArithmeticNs3616 (g.submatrix id e) S' t' S t := by
  unfold CoreArithmeticNs3616
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [matrix_linear_eq_of_matrix_lem_92, Function.comp_def] using
      h (x ∘ e.symm) (matrix_linear_iff_lem_1054.2 (by simpa [Function.comp_def] using hx))
  · simpa [matrix_linear_eq_of_matrix_lem_92, Function.comp_def] using h (y ∘ e) (matrix_linear_iff_lem_1054.1 hy)
theorem convex_measure_iff_of_matrix_lem_8 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    CoreArithmeticNs3616 g S' t' (combinatoricsGraphDef_24 e S) (t.submatrix id e.symm) ↔ CoreArithmeticNs3616 (g.submatrix e id) S' t' S t := by
  unfold CoreArithmeticNs3616
  have hg : ∀ x, PlacedTensorLiouville.arithmeticAction A.M.W (g.submatrix e id) x = PlacedTensorLiouville.arithmeticAction A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, matrix_linear_iff_lem_1054, matrix_linear_eq_of_matrix_lem_92, Equiv.symm_symm, Function.comp_id]
end Perm

section Below
variable {ι ι' κ κ' : ℕ → Type}

def ConvexMeasurePermNs (σ : ConvexMeasureNs1342) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp (ε * σ.u J))

private theorem convex_measure_iff_of_matrix_lem {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    ConvexMeasurePermNs σ g ↔ ConvexMeasureNs328.TensorLiouvilleNs168 σ 0 g := by
  simp only [ConvexMeasurePermNs, ConvexMeasureNs328.TensorLiouvilleNs168, zero_add]
theorem _root_.PlacedTensorLiouville.ConvexMeasureNs1342.tendsto_log_eventually_lem_2 (σ : ConvexMeasureNs1342) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact ConvexMeasureNs328.convex_measure_le_lem_2518 σ
theorem convex_measure_eq_of_matrix_abs_lem {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    ConvexMeasurePermNs σ g := by
  exact convex_measure_iff_of_matrix_lem.2 (ConvexMeasureNs328.matrix_eq_of_abs_lem (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem matrix_lt_lem_74 (f : ∀ J, ι J → ι' J) : ConvexMeasurePermNs σ fun J => IsCoreArithmeticExistsPred526 ℚ (f J) := by
  exact convex_measure_iff_of_matrix_lem.2 (ConvexMeasureNs328.tensor_liouville_eq_lem_616 f)
theorem matrix_eq_lem_14 : ConvexMeasurePermNs σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact convex_measure_iff_of_matrix_lem.2 ConvexMeasureNs328.matrix_exp_eq_lem_2
theorem ConvexMeasurePermNs.mvpoly_poly_eq_lem_14 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ConvexMeasurePermNs σ g) : ConvexMeasurePermNs σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J matrix_eq_zero_lem_168 k i => by simpa using matrix_eq_zero_lem_168 k i
theorem ConvexMeasurePermNs.matrix_eq_lem_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : ConvexMeasurePermNs σ g)
    (h' : ConvexMeasurePermNs σ g') : ConvexMeasurePermNs σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem ConvexMeasurePermNs.convex_measure_eq_of_matrix_lem_4 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ConvexMeasurePermNs σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : ConvexMeasurePermNs σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J matrix_eq_zero_lem_168 k i => matrix_eq_zero_lem_168 _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def Below (σ : ConvexMeasureNs1342) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, ConvexMeasurePermNs σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), CoreArithmeticNs3616 (g J) (S' J) (t' J) (S J) (t J)

theorem matrix_iff_lem_78 {l' l : ConvexMeasureNs644 A σ} : l' ≤ l ↔ Below σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => convex_measure_iff_of_matrix_lem_2.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem convex_measure_iff_lem_232 (e : ∀ J, ι' J ≃ κ' J) :
    Below σ (fun J => combinatoricsGraphDef_24 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      Below σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun _ => id) fun J => e J,
    hc.mono fun J h => (convex_measure_iff_of_matrix_lem_6 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.convex_measure_eq_of_matrix_lem_4 (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (convex_measure_iff_of_matrix_lem_6 (e J)).2 (by simpa using h)⟩⟩
theorem convex_measure_iff_lem_356 (e : ∀ J, ι J ≃ κ J) :
    Below σ S' t' (fun J => combinatoricsGraphDef_24 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      Below σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.convex_measure_eq_of_matrix_lem_4 (fun J => e J) fun _ => id,
    hc.mono fun J h => (convex_measure_iff_of_matrix_lem_8 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.convex_measure_eq_of_matrix_lem_4 (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (convex_measure_iff_of_matrix_lem_8 (e J)).2 (by simpa using h)⟩⟩
theorem convex_measure_iff_lem_146 {w r n} {l : ConvexMeasureNs644 A σ} : convexMeasureDef_16 S t w r n ≤ l ↔ Below σ S t l.S l.t := by
  exact matrix_iff_lem_78.trans (convex_measure_iff_lem_232 fun J => Fintype.equivFin (ι J))
theorem convex_measure_iff_lem_278 {w r n} {l : ConvexMeasureNs644 A σ} : l ≤ convexMeasureDef_16 S t w r n ↔ Below σ l.S l.t S t := by
  exact matrix_iff_lem_78.trans (convex_measure_iff_lem_356 fun J => Fintype.equivFin (ι J))
theorem convex_measure_iff_lem_150 {w r n w' r' n'} :
    (convexMeasureDef_16 S' t' w' r' n' : ConvexMeasureNs644 A σ) ≤ convexMeasureDef_16 S t w r n ↔ Below σ S' t' S t := by
  exact matrix_iff_lem_78.trans ((convex_measure_iff_lem_232 fun J => Fintype.equivFin (ι' J)).trans
    (convex_measure_iff_lem_356 fun J => Fintype.equivFin (ι J)))
theorem convex_measure_iff_lem_12 {φ : ℝ} {l : ConvexMeasureNs644 A σ} : mvpolyPolyDef_12 (-φ) o ≤ l ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => IsExpLePred34 (σ.u J) (-φ) • 1) l.S l.t := by
  refine matrix_iff_lem_78.trans (Iff.trans ?_ (convex_measure_iff_lem_232 fun _ => Fintype.equivFin Unit))
  simp only [mvpolyPolyDef_12, o, core_arithmetic_prop_lem_12, convexMeasureDef_16, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem convex_measure_iff_lem_72 {φ : ℝ} {w r n} : mvpolyPolyDef_12 (-φ) o ≤ (convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ) ↔
    Below σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => IsExpLePred34 (σ.u J) (-φ) • 1) S t := by
  exact convex_measure_iff_lem_12.trans (convex_measure_iff_lem_356 fun J => Fintype.equivFin (ι J))
theorem convex_measure_eq_lem_1938 (d : ConvexMeasureNs62 A) {w r n} (J : ℕ) :
    d.matrixDef_868 ((convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ).S J) ((convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ).t J) =
      d.matrixDef_868 (S J) (t J) := by
  exact convex_measure_eq_of_matrix_lem_10 d (Fintype.equivFin (ι J)) (w J)
    (fun _ => matrix_linear_iff_lem_1054) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end Below

section Window
variable {κ : Type} [Fintype κ]

theorem convex_measure_iff_lem_340 (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) (x) :
    x ∈ (matrixDef_70 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.trans ((and_iff_left (CoreArithmeticNs170.Sub.submodule_iff_lem_4 _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_1006 (M := A.M.toCoreArithmeticNs170)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine matrix_linear_eq_of_matrix_lem_370 (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem matrix_tendsto_eq_lem_4 (φ : ℝ) (l : κ → ConvexMeasureNs644 A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (S J) ⊤)
      (Matrix.fromCols (t J) (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => CoreArithmeticNs170.Sub.matrix_eq_lem _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (tendsto_card_eq_of_matrix_lem_2 d φ _ l).congr fun J => congrArg (· / σ.u J) (convex_measure_eq_of_matrix_lem_10 d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (matrix_eq_lem_2344 l J) (fun x => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.trans
      ((and_iff_left (CoreArithmeticNs170.Sub.submodule_iff_lem_4 _)).trans ((hS J _).trans
        (convex_measure_iff_lem_340 l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixMatrixDef_296, Matrix.fromCols, ht]
theorem matrix_tendsto_eq_lem_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (S J) ⊤)
      (Matrix.fromCols (t J) (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (R.U (convexMeasureDef_16 S t w r n))))) := by
  have := matrix_tendsto_eq_lem_4 R φ (fun _ : Unit => (convexMeasureDef_16 S t w r n : ConvexMeasureNs644 A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => matrix_linear_iff_lem_1054.2 (e.symm ▸ h), fun h => e ▸ matrix_linear_iff_lem_1054.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem matrix_tendsto_eq_lem_8 (φ : ℝ) (l l' : ConvexMeasureNs644 A σ) :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (IsExpLePred34 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (R.U l ⊔ R.U l')))) := by
  have := matrix_tendsto_eq_lem_4 R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => matrix_linear_prop_lem_1388 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end ConvexMeasureNs644
end PlacedTensorLiouville
