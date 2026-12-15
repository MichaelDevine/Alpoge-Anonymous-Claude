import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearLocalNs10

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def sumDef_332 (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem sum_eq_lem_258 (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • sumDef_332 e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [sumDef_332, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem matrix_linear_eq_lem_2944 (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem matrix_linear_eq_lem_10126 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : MatrixLinearNs1310 b ν e) (matrix_linear_eq_zero_lem_1192 : MatrixLinearNs1310 b ν' e') :
    MatrixLinearNs1310 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (sumDef_332 e e') := by
  intro a
  rw [sum_eq_lem_258, matrix_linear_eq_lem_2944]
  exact congrArg₂ (· ⊔ ·) (he _) (matrix_linear_eq_zero_lem_1192 _)

theorem lin_indep_prop_lem_34 {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (matrix_linear_eq_zero_lem_1192 : LinearIndependent Ω e') : LinearIndependent Ω (sumDef_332 e e') := by
  rw [Fintype.linearIndependent_iff] at he matrix_linear_eq_zero_lem_1192 ⊢
  intro g hg k
  rw [sum_eq_lem_258, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact matrix_linear_eq_zero_lem_1192 _ hg.2 j

theorem submodule_eq_lem_396 {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (sumDef_332 e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [sumDef_332, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [sumDef_332, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := sum_eq_lem_258 e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem combinatorics_graph_exists_of_submodule_zmod_lem {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : AbelianHeightsNs22 b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), MatrixLinearNs1310 b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, h_step_hyp_2712⟩ := hW
  have hm : m = n := by
    rw [← AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_2712 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, h_step_hyp_2712, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem matrix_linear_eq_of_lin_indep_submodule_lem_20 (hN : ArtinGaloisStruct36) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : AbelianHeightsNs22 b ν W) (hW' : AbelianHeightsNs22 b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (matrix_linear_eq_zero_lem_1192 : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (sumDef_332 e e')) =
      matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν e) + matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hW' matrix_linear_eq_zero_lem_1192 hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with h_step_hyp_17858
  have hG : sumDef_332 (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • sumDef_332 f f' l := by
    funext k
    rw [sum_eq_lem_258]
    induction k using Fin.addCases with
    | left i => simp [h_step_hyp_17858, sumDef_332]
    | right j => simp [h_step_hyp_17858, sumDef_332]
  rw [hG, (hN Ω (V × V') V b).matrix_prod_eq_lem_10 _ _ _ G (matrix_linear_eq_lem_10126 hf hf'),
    (hN Ω V V b).matrix_prod_eq_lem_10 _ _ _ g hf, (hN Ω V' V' b).matrix_prod_eq_lem_10 _ _ _ g' hf', h_step_hyp_17858,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    artin_galois_le_lem_1172 ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem artin_galois_prop_lem_1560 {N N' : CoreArithmeticNs172 L t} (h : N.1 ≤ N'.1) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {e : Fin r → V}
    (hr : WittSubspaceNs60 N ν e) : WittSubspaceNs60 N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem matrix_linear_eq_lem_8602 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : WittSubspaceNs60 N ν e) (h' : WittSubspaceNs60 N ν' e') :
    WittSubspaceNs60 N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (sumDef_332 e e') := by
  intro γ b b' hm a
  rw [sum_eq_lem_258, sum_eq_lem_258]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end IsPrimeSpectrumIdealNormIdealExistsPred50

end MatrixLinearLocalNs10

open MatrixLinearLocalNs10 in
theorem matrix_linear_eq_lem_3996 : IsArtinGaloisEqPred612 := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_10 W
  obtain ⟨hi', h_step_hyp_37802⟩ := lin_indep_submodule_eq_lem_10 W'
  obtain ⟨hs1, core_arithmetic_eq_lem_3242, ⟨N₁, hr1⟩, h_le_hyp_1830⟩ :=
    hB L Ω t hb V V' V'' ν _ (ArtinGaloisStruct12 W) (by rw [mvpoly_poly_submodule_exists_lem_6]; exact hν) hi
  obtain ⟨det_eq_lem_132, has_deriv_eq_lem_62, ⟨N₂, norm_le_lem_480⟩, h_step_hyp_43854⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (ArtinGaloisStruct12 W') (by rw [h_step_hyp_37802]; exact hν') hi'
  rw [mvpoly_poly_submodule_exists_lem_6] at core_arithmetic_eq_lem_3242
  rw [h_step_hyp_37802] at has_deriv_eq_lem_62
  have h_mem_hyp_2074 := submodule_eq_lem_396 mvpoly_poly_submodule_exists_lem_6 h_step_hyp_37802
  have hA : MatrixLinearLocalNs (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', matrix_linear_eq_zero_lem_1192⟩ := hν'.1 b
      exact ⟨r + r', sumDef_332 e e', submodule_eq_lem_396 hs hs', matrix_linear_eq_lem_10126 he matrix_linear_eq_zero_lem_1192⟩
    · have := N₁.2
      have := N₂.2
      let N : CoreArithmeticNs172 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, sumDef_332 (ArtinGaloisStruct12 W) (ArtinGaloisStruct12 W'), h_mem_hyp_2074,
        matrix_linear_eq_lem_8602 (artin_galois_prop_lem_1560 (N' := N) le_sup_left hr1)
          (artin_galois_prop_lem_1560 (N' := N) le_sup_right norm_le_lem_480), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ h_le_hyp_1830 h_step_hyp_43854
      exact ⟨a, ha, fun b hb => matrix_linear_eq_lem_10126 (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, h_poly_hyp_102, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (sumDef_332 (ArtinGaloisStruct12 W) (ArtinGaloisStruct12 W'))
    (by rw [h_mem_hyp_2074]; exact hA) (lin_indep_prop_lem_34 hi hi')
  rw [h_mem_hyp_2074] at h_poly_hyp_102
  rw [h_poly_hyp_102, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, ← hML.val_fld_2324.add _ _ hs1 det_eq_lem_132]
  congr 1
  funext b
  exact matrix_linear_eq_of_lin_indep_submodule_lem_20 hN (hν.1 b) (hν'.1 b) hi hi' mvpoly_poly_submodule_exists_lem_6 h_step_hyp_37802

end Arithmetic2.CoreArithmeticNs3662
