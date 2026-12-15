import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.CoreArithmetic.MatrixLinearNs322MatrixEq1324

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78.B
open PureShimura ArtinGaloisNs2270 MatrixLinearNs2236 Matrix MvPolynomial
variable {D : PolynomialRingsNs280} {R : ℕ}
theorem abs_le_lem_1792 (B : ContainsSpecialLinear R) (h : ArtinGaloisNs2270.MatrixLinearNs466 D R) : ∃ s ≤ A 3 R, ∀ p : Fin D.n × Fin D.n, (matrix_linear_mem_lem_2370 D.L ℤ p.1 p.2).natAbs ≤ s := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact ⟨_, core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred le_rfl) (IsIdealAbsExistsPred le_rfl))), fun p => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le
    (s _ _ fun a => s _ (R * R) fun b => (abs_mul _ _).trans_le
      ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))⟩
theorem sum_le_lem_768 (B : ContainsSpecialLinear R) (h : ArtinGaloisNs2270.MatrixLinearNs466 D R) : ∑ i, ∑ j, (matrix_linear_mem_lem_2370 D.L ℤ i j).natAbs ≤ A 5 R := by
  obtain ⟨s, a, b⟩ := abs_le_lem_1792 B h
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ s fun j _ => b (i, j)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) a)
def linearRecurrenceDef_84 (D : PolynomialRingsNs280) (P : matrixLinearDef_768 D.n) (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : PureShimura.IsAbsExistsPred70 ∧ 0 < c => MatrixLinearNs806.MatrixLinearNs160.abs_exists_lem_68 (D := D) h.1 P h.2
def cardDef_10 (D : PolynomialRingsNs280) (P P' : matrixLinearDef_768 D.n) (c : ℝ) := IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs806.IsAbsExistsPred92 ∧ 0 < c => h.1 D P P' c h.2
theorem zmodZmodDef (h : IsCardExistsPred38 D R) : ∃ (c : ℝ) (PP : Finset (matrixLinearDef_768 D.n)), (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ P ∈ PP, D.PolynomialRingsNs6 P c (arithmeticAction γ y)) ∧
    PP.card ≤ R ∧ (∀ P ∈ PP, linearRecurrenceDef_84 D P c R) ∧ ∃ C : ℝ, ⌈C⌉₊ ≤ R ∧ ∀ P ∈ PP, ∀ P' ∈ PP, cardDef_10 D P P' c C := by
  obtain ⟨c, PP, ⟨-, a⟩, b, h⟩ := h
  refine ⟨c, PP, a, b, fun P m U y N r o d => ?_, R, (Nat.ceil_natCast R).le, fun P m => (h P m).2⟩
  obtain ⟨v, b, h⟩ := (h P m).1 U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (R * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by norm_cast)
  refine ⟨MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem deriv_eq_lem_656 {f : ℕ → ℕ} (a : PolynomialRingsNs606.MatrixLinearNs1606.ArtinGaloisNs42 f) : ∃ c ≤ f 2, ∀ T, f T ≤ (T + 2) ^ c :=
  (core_arithmetic_exists_lem_324 a).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
theorem abs_eq_lem_14 {c : ℕ → ℕ} {n b : ℕ} (h : ∀ e ≤ n, c e ≤ b) : ∃ C ≤ b, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C :=
  ⟨b, le_rfl, fun e l x => Nat.pow_le_pow_right (by omega) (h e l)⟩
theorem finrank_submodule_le_lem_8 (D : PolynomialRingsNs280) : W.deriv_eq_zero_lem D ≤ D.n := show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem ackermannBound (D : PolynomialRingsNs280) : PolynomialRingsNs606.mvpolyPolyTotDegDef_2 D ≤ (D.n + 1) * D.n := by
  refine (Finset.sum_le_card_nsmul _ _ D.n fun j m => ?_).trans_eq (by simp)
  have l := Finset.mem_range.1 m
  have h := (charpoly.univ_coeff_isHomogeneous ℚ (Fin D.n) j (D.n - j) (by rw [Fintype.card_fin]; omega)).eval₂ (n := 1) C
    (fun p => PureShimura.ad D.L (MvPolynomial (Fin D.n) ℚ) (fun i => X i) p.1 p.2) (isHomogeneous_C _) fun p => by
      rw [PureShimura.ad, Matrix.sum_apply]
      exact .sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (n := 0) (by
        rw [Matrix.map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]; exact isHomogeneous_C _ _)
  rw [← coe_eval₂Hom, charpoly.univ_coeff_eval₂Hom] at h
  exact h.totalDegree_le.trans (by omega)
end PureShimuraBounds.PolynomialRingsNs78.B
