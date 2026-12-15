import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.MatrixLinear.MatrixLinearNs2120MatrixLinearStruct224
set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs2120
open GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set

theorem matrix_linear_eq_lem_10032 {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    IsDerivExistsPred14 D (w ∘ ε.symm) = IsDerivExistsPred14 (D ∘ ε) w := by
  unfold IsDerivExistsPred14
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem matrix_linear_eq_lem_12318 : UniformBounds.IsMatrixLinearEqPred148 := by
  intro matrixLinearDef_1116 fn IsMvpolyPolyCardExistsPred10 k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := complex_analytic_eq_lem_98 fg
  obtain ⟨n, y, hy⟩ := artin_galois_eq_lem_8102 fg
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k K fg (Fin n) y hy).1
  choose m₀ hm using IsMvpolyPolyCardExistsPred10
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * coreArithmeticDef_62 k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (artin_galois_eq_lem_3712 μ)), fun W gt => ?_⟩
  obtain ⟨h_eq_hyp_2088, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := MatrixLinearStruct224 ξ hξ W
  have matrix_linear_mem_lem_432 := artin_galois_prop_lem_1352 hz hs
  have e := mvpolyPolySuppDef_10 hy matrix_linear_mem_lem_432
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have linear_recurrence_eq_lem_96 : ArtinGaloisNs1316 z D₀ := ⟨h_eq_hyp_2088, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : ArtinGaloisNs1316 (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, poly_iff_lem_22⟩ := matrixLinearDef_1116 k K fg _ _ matrix_linear_mem_lem_432
  obtain ⟨J, ConvexMeasureNs1902, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, IsDerivExistsPred14 (D ∘ ε) u = J * IsDerivExistsPred14 D' u := ⟨_, (poly_iff_lem_22 _ _ f1).1, (poly_iff_lem_22 _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, linear_recurrence_le_lem W (Regular2 D₀ m) (hm d m (le d (by omega)) k W z D₀ polynomial_rings_eq_lem_2166 gt hz du) (pow_ne_zero m ConvexMeasureNs1902)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : ArtinGaloisNs636 D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * IsDerivExistsPred14 D₀ u ^ m := by
      rcases ArtinGaloisNs2274.artin_galois_mem_lem_396 O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [IsDerivExistsPred14, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (val_le_lem_190 s O j).trans (artin_galois_le_lem_3564 sub)
    choose v core_arithmetic_eq_lem_15176 c hc hd using fun j => MatrixLinearNs2120.core_arithmetic_eq_lem_90 (k := k) O (s j) (artin_galois_le_lem_100 ξ O) (hb j)
    have b : IsDerivExistsPred14 D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (IsDerivExistsPred14 D₀ u) * ∏ j, c j :=
      core_arithmetic_eq_lem_17920 (algebraMap W K) _ _ c (fun i j => (linear_recurrence_eq_lem_96.ArtinGaloisStruct12 f2 (u j)).1 i) (fun i j => (linear_recurrence_eq_lem_96.ArtinGaloisStruct12 f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, core_arithmetic_eq_lem_15176⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (IsDerivExistsPred14 D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [matrix_linear_eq_lem_10032, ch, b, e1]
    exact norm_le_lem_740 O c (artin_galois_le_lem_100 ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end UniformBounds.MatrixLinearNs2120
