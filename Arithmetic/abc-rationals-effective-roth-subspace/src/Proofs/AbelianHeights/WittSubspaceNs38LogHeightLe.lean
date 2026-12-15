import Proofs.CoreArithmetic.AbcStatementSharpInequalityAtPart2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart103
import Proofs.AbelianHeights.WittSubspaceNs60MvpolyPolySum

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.ArtinGaloisNs34.WittSubspaceNs38
open Arithmetic2 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Module _root_.AbcStatement
  Height V V.EffectiveForm
open Fintype (card)

section Heights
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem log_height_le_lem_44 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abs_le_lem_162 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [AbcStatement.ht]
  | succ m ih =>
    rw [pow_succ]
    have := WittSubspaceNs612.WittSubspaceNs60.log_height_le_lem_132 (x ^ m) x
    push_cast
    linarith

private theorem log_sum_le_lem_126 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WittSubspaceNs612.WittSubspaceNs60.mvpoly_poly_sum_ne_zero_lem_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := WittSubspaceNs612.WittSubspaceNs60.log_le_lem_156 (y a) (∑ i ∈ s, y i)
    linarith

private theorem sum_le_of_mvpoly_poly_lem_6 (hQ : Arithmetic2.V.EffectiveForm.IsSumLePred28 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (x : ι → F) :
    ht (mvpolyPolyDef_56 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded2 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (mvpolyPolyDef_56 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem log_sum_le_of_mvpoly_poly_lem (hQ : Arithmetic2.V.EffectiveForm.IsSumLePred28 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : PolynomialRingsNs1488 g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (mvpolyPolyDef_1012 c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold mvpolyPolyDef_1012
  rw [Polynomial.eval₂_eq_sum_range]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have val_fld_2606 := log_height_le_lem_44 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => log_height_le_lem_44 _)
        (Finset.sum_nonneg fun l _ => log_height_le_lem_44 _)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (mvpolyPolyDef_56 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := WittSubspaceNs612.WittSubspaceNs60.log_height_le_lem_132 (mvpolyPolyDef_56 c x (P.coeff i)) (ϑ ^ i)
        have h2 := sum_le_of_mvpoly_poly_lem_6 hQ (hP.2 i) c x
        have h3 := abs_le_lem_162 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' val_fld_2606
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end Heights

def IsMvpolyPolyLePred80 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem witt_subspace_le_of_mvpoly_poly_lem_14 {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : Arithmetic2.V.EffectiveForm.IsSumLePred28 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded2 g D) (hP : PolynomialRingsNs1488 g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (val_fld_2606 : ht ϑ ≤ g * J) :
    ht (mvpolyPolyDef_1012 c x ϑ P / mvpolyPolyDef_56 c x D) ≤ IsMvpolyPolyLePred80 G g * J := by
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h_lt_hyp_1466
  have h_sum_hyp_82 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_mem_hyp_440 := mul_le_mul_of_nonneg_left hA h_ne_zero_hyp_1506
  have hD' := sum_le_of_mvpoly_poly_lem_6 hQ hD c x
  have hR := log_sum_le_of_mvpoly_poly_lem hQ hP c x ϑ
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_hyp_1770 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left val_fld_2606 hg0
  have core_arithmetic_prop_lem_2620 : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (mvpolyPolyDef_1012 c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by positivity))
  calc ht (mvpolyPolyDef_1012 c x ϑ P / mvpolyPolyDef_56 c x D)
        ≤ ht (mvpolyPolyDef_1012 c x ϑ P) + ht (mvpolyPolyDef_56 c x D) :=
        WittSubspaceNs612.WittSubspaceNs60.log_height_le_lem_150 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_mem_hyp_440)
    _ = IsMvpolyPolyLePred80 G g * J := by unfold IsMvpolyPolyLePred80; push_cast; ring

end ExplicitBounds.PolynomialRingsNs1930.ArtinGaloisNs34.WittSubspaceNs38
