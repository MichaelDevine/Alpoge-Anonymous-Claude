import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.CoreArithmetic.CoreArithmeticNs1796CoreArithmeticEq
set_option autoImplicit false

namespace ProjectiveVarieties.E
open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

theorem CoreArithmeticNs1796.small {s N d : ℕ} {K : Type} [Field K] {F : PolynomialRingsNs1434 s N K} (m : IsSuppSubsetPred d F) {α : ConvexMeasureNs106 s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : ConvexMeasureNs106 s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518

theorem matrix_linear_eq_lem_6296 : CoreArithmeticNs14 → PolynomialRingsStruct458 → PolynomialRingsNs1106 IsDetCoeffNeZeroPred → IsFinrankCoeffLePred := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.val_fld_1084
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have core_arithmetic_le_lem_4728 : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have core_arithmetic_le_lem_2850 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.val_fld_2690 _ _).2 core_arithmetic_le_lem_4728 ((e.val_fld_2690 _ _).2 core_arithmetic_le_lem_4728 i0).2.1).2.2.1
  have core_arithmetic_le_lem_3670 : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.val_fld_2690 _ _).2 i0 ((e.val_fld_2690 _ _).2 (Computable.const 2) core_arithmetic_le_lem_2850).2.1).1
  obtain ⟨u, matrix_linear_eq_lem_2250, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, core_arithmetic_le_lem_3670, fun _ => le_rfl⟩
  have core_arithmetic_le_lem_3792 : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.val_fld_2690 _ _).2 (h1.comp matrix_linear_eq_lem_2250) matrix_linear_eq_lem_2250).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp core_arithmetic_le_lem_3792, ?_⟩
  intro σ s N n d a b K _ _ F l _ polynomial_rings_eq_lem_2166 g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h_eq_hyp_5642 := ((o.val_fld_1050 s N n d a b K F).2 ℂ φ).2 polynomial_rings_eq_lem_2166
  obtain ⟨G, h_le_hyp_10430, hG⟩ := o.val_fld_4590 s N n d a b ℂ _ h_eq_hyp_5642
  obtain ⟨T, y, h_le_hyp_13528, core_arithmetic_le_lem_1694, y2⟩ := CoreArithmeticNs1796.IsCoreArithmeticEqPred20 d (fun b α => cond b (F.coeff α) ((matrixSumMatrixDef_20 g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact CoreArithmeticNs1796.small (((o.matrixSumMatrixDef_20 s N K F).2.2.2.1 d polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).1 g.val) m
    · exact CoreArithmeticNs1796.small polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 m)
  have h_eq_hyp_8110 := h_le_hyp_13528.trans (CoreArithmeticNs1796.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ artinGaloisDef_934 (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, abs_exists_lem_148, core_arithmetic_eq_zero_lem_70⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, derivSumMatrixDef Y (idealMatrixDetDef G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := h_eq_hyp_5642.trans
    rw [← h_le_hyp_10430] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.matrixSumMatrixDef_20 s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have core_arithmetic_ne_zero_lem_70 : ∀ α, (idealMatrixDetDef G).coeff α ∈ artinGaloisDef_934 (φ ∘ y) := fun α => by
    rw [← h_le_hyp_10430, coeff_map]
    exact en _ (core_arithmetic_le_lem_1694 true α)
  have matrix_linear_le_lem_512 : ∀ α, (matrixSumMatrixDef_20 (g.val.map φ) (idealMatrixDetDef G)).coeff α ∈ artinGaloisDef_934 (φ ∘ y) := fun α => by
    rw [← h_le_hyp_10430, ← ((o.matrixSumMatrixDef_20 s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (core_arithmetic_le_lem_1694 false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (core_arithmetic_eq_zero_lem_70 p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end ProjectiveVarieties.E
