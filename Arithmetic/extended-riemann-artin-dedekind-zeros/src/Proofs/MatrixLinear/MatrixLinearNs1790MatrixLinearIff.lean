module

public import Proofs.CombinatoricsGraph.MatrixLinearNs1790MatrixLtPred32
public import Proofs.CoreArithmetic.CombinatoricsGraphPolyNsLogCardSum
public import Proofs.WittSubspace.WittSubspaceNs428DetNeZero
public import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

namespace PolynomialRingsNs1344

theorem matrix_linear_iff_of_matrix_lem_22 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 r (⊥ : M.Sub κ)).1 ↔ arithmeticAction M.W r x = 0 := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]

theorem matrix_lt_lem_4 (m : ℕ) : IsMatrixLtPred32 F m + IsMatrixLePred10 F m = 1 := by
  ext p q
  simp only [IsMatrixLtPred32, IsMatrixLePred10, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem matrix_eq_lem_1776 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : arithmeticAction M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [matrix_sum_iff_lem_12]
  simp [Matrix.diagonal_apply, ite_smul]

theorem matrix_eq_lem_2742 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    arithmeticAction M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [matrix_eq_lem_1776]
  split_ifs <;> simp

theorem matrix_linear_iff_lem_794 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [matrix_linear_iff_of_matrix_lem_22, matrix_linear_eq_lem_7196]

theorem matrix_linear_eq_of_matrix_lem_304 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : arithmeticAction M.W l x = 0) : arithmeticAction M.W (r * h) x = arithmeticAction M.W r x := by
  rw [core_arithmetic_eq_lem_24950]
  congr 1
  have := matrix_eq_zero_lem_80 l h x
  rw [hlh, core_arithmetic_eq_lem_248, hl, zero_add] at this
  exact this.symm

def core_arithmetic_eq_lem_17920 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun artinGaloisDef_1574 h_step_hyp_7130 => if artinGaloisDef_1574.2 = h_step_hyp_7130.2 then
    (((F.polyProdDef_6 artinGaloisDef_1574.2).comp (Polynomial.X + Polynomial.C (F.node artinGaloisDef_1574.2))) ^ (2 * F.MatrixLinearNs1918 - m) *
      (Polynomial.X : ℤ[X]) ^ (h_step_hyp_7130.1 : ℕ)).coeff artinGaloisDef_1574.1 else 0

theorem poly_matrix_det_ne_zero_lem (b m : ℕ) : (core_arithmetic_eq_lem_17920 F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, core_arithmetic_eq_lem_17920, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [WittSubspaceNs428.poly_coeff_eq_lem_54 F]
    exact pow_ne_zero _ (WittSubspaceNs428.matrix_linear_ne_zero_lem_192 F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, core_arithmetic_eq_lem_17920, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have h_eq_hyp_8490 : (ofLex i).2 = (ofLex j).2 := h1
        rw [h_eq_hyp_8490] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def mvpolyPolyDef_248 (b m : ℕ) (h : m + b ≤ 2 * F.MatrixLinearNs1918) (artinGaloisDef_1574 : Fin b × Fin k) : Fin (2 * F.MatrixLinearNs1918) × Fin k :=
  (⟨m + artinGaloisDef_1574.1, by have := artinGaloisDef_1574.1.isLt; omega⟩, artinGaloisDef_1574.2)

theorem inj_le_lem_18 {b m : ℕ} (h : m + b ≤ 2 * F.MatrixLinearNs1918) : Function.Injective (mvpolyPolyDef_248 F b m h) := by
  intro c c' he
  simp only [mvpolyPolyDef_248, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem matrix_linear_eq_lem_1842 {b m : ℕ} (h : m + b ≤ 2 * F.MatrixLinearNs1918) :
    IsPolyMatrixCoeffLePred F b m = core_arithmetic_eq_lem_17920 F b m * IsCoreArithmeticExistsPred526 ℤ (mvpolyPolyDef_248 F b m h) := by
  classical
  ext artinGaloisDef_1574 q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ h_step_hyp_7130, mvpolyPolyDef_248 F b m h h_step_hyp_7130 = q
  · obtain ⟨h_step_hyp_7130, rfl⟩ := hq
    rw [Finset.sum_eq_single h_step_hyp_7130]
    · simp [IsPolyMatrixCoeffLePred, core_arithmetic_eq_lem_17920, IsCoreArithmeticExistsPred526, mvpolyPolyDef_248]
    · intro c _ hc
      simp only [IsCoreArithmeticExistsPred526]
      rw [if_neg, mul_zero]
      intro he
      exact hc (inj_le_lem_18 F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [IsPolyMatrixCoeffLePred, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := artinGaloisDef_1574.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [mvpolyPolyDef_248]; omega)) rfl
      · rfl
    · intro c _
      simp only [IsCoreArithmeticExistsPred526]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end PolynomialRingsNs1344

open PolynomialRingsNs1344 in
theorem matrix_linear_le_of_prime_lem_42 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) {t : ℕ} (ht : t < 2 * F.MatrixLinearNs1918 / b) :
    CombinatoricsGraphPolyNs2.log_card_sum_le_lem (A.pl ℓ).T ((A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B)).map F.MatrixLinearNs16) (fun s => CombinatoricsGraphPolyNs2.polyMatrixCoeffDef F b (s * b)) t ≤
      (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred32 F (t * b)) ⊥).map F.MatrixLinearNs16 := by
  classical
  have hX : A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ∈ (A.pl ℓ).T.C _ := (A.prop_fld_224 ℓ _).1.1
  induction t with
  | zero =>
    have h0 : IsMatrixLtPred32 F (0 * b) = 0 := by
      ext p q
      simp [IsMatrixLtPred32, Matrix.diagonal_apply]
    rw [h0, CoreArithmeticNs170.Sub.matrix_abs_lt_lem, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.MatrixLinearNs1918 / b := by omega
    have hle : t * b + b ≤ 2 * F.MatrixLinearNs1918 :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.MatrixLinearNs1918 / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.MatrixLinearNs1918 := Nat.div_mul_le_self _ _
    rw [CombinatoricsGraphPolyNs2.log_card_sum_le_lem]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
    have hZC : A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred32 F (t * b)) ⊥ ⊓
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (CombinatoricsGraphPolyNs2.polyMatrixCoeffDef F b (t * b) * F.MatrixLinearNs16) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.convex_measure_prop_of_matrix_lem_4 _ _ ((A.pl ℓ).T.convex_measure_prop_of_matrix_lem_4 _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred32 F (t * b)) ⊥ ⊓
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (CombinatoricsGraphPolyNs2.polyMatrixCoeffDef F b (t * b) * F.MatrixLinearNs16) ⊥ ≤
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (core_arithmetic_eq_lem_17920 F b (t * b) * IsCoreArithmeticExistsPred526 ℤ (mvpolyPolyDef_248 F b (t * b) hle)) ⊥ := by
      rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
      intro x hx
      rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22] at hx
      have hx1 := (matrix_linear_iff_of_matrix_lem_22 _ _).1 hx.1.2
      have hx2 := (matrix_linear_iff_of_matrix_lem_22 _ _).1 hx.2
      rw [matrix_linear_iff_of_matrix_lem_22, ← matrix_linear_eq_lem_1842, ← combinatorics_graph_eq_lem_198 F hle,
        matrix_linear_eq_of_matrix_lem_304 _ _ (matrix_lt_lem_4 F (t * b)) _ x hx1]
      exact hx2
    have polynomial_rings_eq_lem_496 : (A.IsPolynomialRingsExistsPred102 ℓ (F.wittSubspaceDef_330 b B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsMatrixLtPred32 F (t * b)) ⊥ ⊓
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (CombinatoricsGraphPolyNs2.polyMatrixCoeffDef F b (t * b) * F.MatrixLinearNs16) ⊥).map (IsCoreArithmeticExistsPred526 ℤ (mvpolyPolyDef_248 F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.matrix_mem_fld_2 (IsCoreArithmeticExistsPred526 ℤ (mvpolyPolyDef_248 F b (t * b) hle)) _ hZC
      have hk := PlacedTensorLiouville.CoreArithmeticNs1216.witt_subspace_eq_of_matrix_inj_lem_6 A ℓ (PlacedTensorLiouville.CoreArithmeticNs1216.matrix_det_inj_ne_zero_lem_2 (poly_matrix_det_ne_zero_lem F b (t * b))) hY
      rwa [inf_eq_left.2 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 (by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]; exact ha))] at hk
    have hc := CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 polynomial_rings_eq_lem_496.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    have hx' := hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22] at hx'
    have hx1 := (matrix_linear_iff_of_matrix_lem_22 _ _).1 hx'.1.2
    have hx3 := (matrix_linear_iff_lem_794 _ x).1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hc hx)
    rw [matrix_linear_iff_of_matrix_lem_22]
    funext q
    unfold IsMatrixLtPred32
    simp only [matrix_eq_lem_2742, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold IsMatrixLtPred32 at this
        simp only [matrix_eq_lem_2742, if_pos hq', Pi.zero_apply] at this
        exact this
      · have norm_le_lem_540 : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : mvpolyPolyDef_248 F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [mvpolyPolyDef_248]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end ArtinDedekindLSeries.CoreArithmeticNs1810.MatrixLinearNs1790
