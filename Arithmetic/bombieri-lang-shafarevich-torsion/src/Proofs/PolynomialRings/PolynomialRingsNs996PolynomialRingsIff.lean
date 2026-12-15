import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs996
open MvPolynomial
def IsPolynomialRingsIffPred48 (φ : ArtinGaloisNs1316) : ArtinGaloisNs1316 := .core_arithmetic_eq_lem_22754 id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem polynomial_rings_iff_lem_246 (K : Type) [Field K] (φ : ArtinGaloisNs1316) (n : ℕ) (e e' : ℕ → K) : (IsPolynomialRingsIffPred48 φ).IsSaturated K n (absDef_184 e e') ↔ φ.IsSaturated K n e' := by
  show φ.IsSaturated K n (fun i => absDef_184 e e' (2 * i + 1)) ↔ _
  rw [show (fun i => absDef_184 e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [absDef_184, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def IsMvpolyPolyCardExistsPred10 (φ : ArtinGaloisNs1316) : ArtinGaloisNs1316 := .not (.ex (IsPolynomialRingsIffPred48 (.all (.not φ))))
theorem polynomial_rings_iff_lem_204 (K : Type) [Field K] (φ : ArtinGaloisNs1316) (k W : ℕ) (e : ℕ → K) : (IsMvpolyPolyCardExistsPred10 φ).IsSaturated K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.IsSaturated K (Nat.pair k w) e' := by
  show (¬ ∃ e', (IsPolynomialRingsIffPred48 (.all (.not φ))).IsSaturated K _ (absDef_184 e e')) ↔ _
  simp only [polynomial_rings_iff_lem_246]
  simp [ArtinGaloisNs1316.IsSaturated]
theorem polynomial_rings_iff_lem_48 (polynomial_rings_eq_lem_5644 : IsMvpolyPolyIffPred26) (φ : ArtinGaloisNs1316) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.IsSaturated K n 0 ↔ φ.IsSaturated ℂ n 0 := by
  obtain ⟨T, h⟩ := polynomial_rings_eq_lem_5644 φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem polynomial_rings_eq_lem_3770 (j : ℕ) : val_iff_lem_8 (CoreArithmeticNs1040.CoreArithmeticNs2152 MatrixLinearNs2678) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem polynomial_rings_eq_lem_7074 : IsPolynomialRingsEqPred1122 := by
  rintro core_arithmetic_eq_lem_22782 polynomial_rings_eq_lem_5644 matrix_linear_exists_lem_198 rep polynomialRingsDef_528 abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (MatrixLinearNs2678 s) := fun s => by cases s <;> infer_instance
  let schemes_curves_prop_lem_1272 : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (IsMvpolyPolyCardExistsPred10 φ).IsSaturated ℂ (Nat.pair k W) 0
  have convexMeasureDef_648 := CoreArithmeticNs1040.WittSubspaceNs282.hd (MatrixLinearNs2678 := MatrixLinearNs2678) [.n, .n] .n
  have matrix_linear_le_lem_412 := (CoreArithmeticNs1040.WittSubspaceNs282.hd (MatrixLinearNs2678 := MatrixLinearNs2678) [.n] .n).IsMatrixLinearExistsPred212 .n
  have core_arithmetic_eq_lem_9912 := ((CoreArithmeticNs1040.WittSubspaceNs282.hd (MatrixLinearNs2678 := MatrixLinearNs2678) [] .n).IsMatrixLinearExistsPred212 .n).IsMatrixLinearExistsPred212 .n
  have F := ((CoreArithmeticNs1040.PolynomialRingsNs1076.matrix_linear_iff_lem_120 schemes_curves_prop_lem_1272 core_arithmetic_eq_lem_9912 matrix_linear_le_lem_412).and ((CoreArithmeticNs1040.PolynomialRingsNs1076.matrix_linear_iff_lem_120 (· < ·) convexMeasureDef_648 matrix_linear_le_lem_412).and (CoreArithmeticNs1040.PolynomialRingsNs1076.matrix_linear_iff_lem_120 ((IsMvpolyPolyCardExistsPred10 φ).IsSaturated ℂ) (CoreArithmeticNs1040.WittSubspaceNs282.ap (c := .n) Nat.pair core_arithmetic_eq_lem_9912 convexMeasureDef_648) (CoreArithmeticNs1040.WittSubspaceNs282.matrix_linear_le_lem_368 _ .e 0)))).not.all.all.all
  have E : CoreArithmeticNs1040.PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ x B W, ¬ (M.matrix_linear_iff_lem_120 (a := .n) (b := .n) schemes_curves_prop_lem_1272 x B ∧ M.matrix_linear_iff_lem_120 (a := .n) (b := .n) (· < ·) W B ∧
      M.matrix_linear_iff_lem_120 (a := .n) (b := .e) ((IsMvpolyPolyCardExistsPred10 φ).IsSaturated ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.matrix_linear_le_lem_368 (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := core_arithmetic_eq_lem_22782 AbsAbsVariant MatrixLinearNs2678 .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) schemes_curves_prop_lem_1272 (((E.core_arithmetic_eq_lem_264 (rep.1 _ Primrec₂.natPair)).core_arithmetic_eq_lem_264 (polynomialRingsDef_528.core_arithmetic_eq_lem_264 (abs (IsMvpolyPolyCardExistsPred10 φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, submoduleDef_50, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := matrix_linear_exists_lem_198 (IsPolynomialRingsIffPred48 φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (polynomial_rings_iff_lem_246 ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (val_iff_lem_8 M k) B (val_iff_lem_8 M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K submoduleDef_50, polynomial_rings_iff_lem_204, ← polynomial_rings_iff_lem_204 _ φ k _ 0, polynomial_rings_iff_lem_48 polynomial_rings_eq_lem_5644, polynomial_rings_iff_lem_204]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (polynomial_rings_iff_lem_246 ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (polynomial_rings_eq_lem_3770 j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (schemes_curves_prop_lem_1272 · (G k + 1)) (polynomial_rings_eq_lem_3770 k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (polynomial_rings_iff_lem_204 ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 complexAnalyticDef_38⟩
end PolynomialRingsNs1080.PolynomialRingsNs996
