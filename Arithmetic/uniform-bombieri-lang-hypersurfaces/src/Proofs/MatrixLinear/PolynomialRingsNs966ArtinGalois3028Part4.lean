import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs1170

theorem artin_galois_prop_lem_3028 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem artin_galois_prop_lem_1888 {d : ℕ} (X : ConvexMeasureNs2086 d) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.ConvexMeasureNs1988 g e) : X.ConvexMeasureNs1988 g' e :=
  ⟨h.1.trans hg, fun i => artin_galois_prop_lem_3028 hg (h.2 i)⟩

theorem polynomial_rings_exists_lem_4 {K : Type} [Field K] [CharZero K] {N : ℕ} {e : Fin N → K} {f : K}
    (hf : f ∈ submodule_abs_le_of_matrix_lem e) (h0 : f ≠ 0) : ∃ l, e l ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  apply h0
  have : submodule_abs_le_of_matrix_lem e = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨l, rfl⟩
    exact coeff_ne_zero_of_val_lem l
  rw [this] at hf
  exact (Submodule.mem_bot ℚ).mp hf

theorem rec {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : CoreArithmeticNs24 G) (s d L m j : ℕ) (X : ConvexMeasureNs2086 d)
    (hy : X.ConvexMeasureNs1988 s X.y) (hL : 0 < L) (hs : L + m + j ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → X.K), k + N ≤ s → X.ConvexMeasureNs1988 (G^[k] s) e →
      ∀ f ∈ submodule_abs_le_of_matrix_lem e, f ≠ 0 →
      (∀ a, X.IsForm m (X.y a ^ j * f)) →
        ∃ b ∈ submodule_abs_le_of_matrix_lem e, b ≠ 0 ∧ AlgOfSize (G^[s] s) X.τ b ∧ X.WittSubspaceNs266 L m j b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := polynomial_rings_exists_lem_4 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 sumDef_264
    by_cases hA : ∃ l, ¬ X.WittSubspaceNs266 L m j (e l)
    · have hst : s ≤ G^[k] s := hG.core_arithmetic_le_lem_262 k s
      obtain ⟨e', matrix_linear_eq_zero_lem_1192, hsub, h_mem_hyp_2074⟩ :=
        hS (G^[k] s) d L m j N X e (artin_galois_prop_lem_1888 X hst hy) he hL (hs.trans hst) hA
      have he'' : X.ConvexMeasureNs1988 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_mem_hyp_2074 f hf sumDef_264) h0 sumDef_264
      refine ⟨b, ?_, polynomial_rings_eq_lem_496, hbs, hba⟩
      have hle : submodule_abs_le_of_matrix_lem e' ≤ submodule_abs_le_of_matrix_lem e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := polynomial_rings_exists_lem_4 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) (he.2 l), hA l⟩

end MatrixLinearNs1170

theorem MatrixLinearNs1170 : IsCoreArithmeticEqPred2550 := by
  intro G G' matrix_eq_zero_lem_168 hS s d L m j N X e hy he hL hs f hf h0 sumDef_264
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbs, hba⟩ :=
    MatrixLinearNs1170.rec matrix_eq_zero_lem_168.1 hS s d L m j X hy hL hs N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 sumDef_264
  refine ⟨b, hb, polynomial_rings_eq_lem_496, MatrixLinearNs1170.artin_galois_prop_lem_3028 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_262 99 s
  exact (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_2330 h1 le_rfl).trans (matrix_eq_zero_lem_168.2 s)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
