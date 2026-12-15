import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace MatrixLinearNs2702

theorem artin_galois_prop_lem_3028 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem artin_galois_prop_lem_1888 {n : ℕ} (X : CoreArithmeticNs2252 n) {g g' : ℕ} (hg : g ≤ g') {N : ℕ} {e : Fin N → X.K}
    (h : X.ConvexMeasureNs1988 g e) : X.ConvexMeasureNs1988 g' e :=
  ⟨h.1.trans hg, fun i => artin_galois_prop_lem_3028 hg (h.2 i)⟩

theorem matrix_linear_prop_lem_1156 {n : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} {g g' : ℕ}
    (hg : g ≤ g') (h : CoreArithmeticNs2844 g z) : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => artin_galois_prop_lem_3028 hg (hw l), hgen⟩

theorem polynomial_rings_le_lem_1326 {n : ℕ} (P : PolynomialRingsNs108 n) {g g' : ℕ} (hg : g ≤ g') (h : P.PolynomialRingsNs10 g) :
    P.PolynomialRingsNs10 g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨matrix_linear_prop_lem_1156 hg h1, artin_galois_prop_lem_1888 P.B hg h2, h3.trans hg, fun C hC => ?_⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := h4 C hC
  exact ⟨matrix_linear_prop_lem_1156 hg c1, artin_galois_prop_lem_1888 C.Y hg c2, artin_galois_prop_lem_3028 hg matrix_linear_eq_lem_12938⟩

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

theorem rec {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : WittSubspaceNs278 G) (s n L : ℕ) (P : PolynomialRingsNs108 n)
    (hP : P.PolynomialRingsNs10 s) (hs : L ≤ s) :
    ∀ (N k : ℕ) (e : Fin N → P.B.K), k + N ≤ s → P.B.ConvexMeasureNs1988 (G^[k] s) e →
      ∀ f ∈ submodule_abs_le_of_matrix_lem e, f ≠ 0 → (∀ i, P.CoreArithmeticNs3540 1 (P.y i * f)) →
        ∃ b ∈ submodule_abs_le_of_matrix_lem e, b ≠ 0 ∧ AlgOfSize (G^[s] s) P.B.τ b ∧ P.WittSubspaceNs266 L b := by
  intro N
  induction N with
  | zero =>
    intro k e _ _ f hf h0 _
    obtain ⟨l, _⟩ := polynomial_rings_exists_lem_4 hf h0
    exact l.elim0
  | succ N ih =>
    intro k e hk he f hf h0 h_exists_hyp_20
    by_cases hA : ∃ l, ¬ P.WittSubspaceNs266 L (e l)
    · have hst : s ≤ G^[k] s := hG.core_arithmetic_le_lem_262 k s
      obtain ⟨e', matrix_linear_eq_zero_lem_1192, hsub, h_mem_hyp_2074⟩ :=
        hS (G^[k] s) n L N P e (polynomial_rings_le_lem_1326 P hst hP) he (hs.trans hst) hA
      have he'' : P.B.ConvexMeasureNs1988 (G^[k + 1] s) e' := by
        rwa [Function.iterate_succ_apply']
      obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbs, hba⟩ :=
        ih (k + 1) e' (by omega) he'' f (h_mem_hyp_2074 f hf h_exists_hyp_20) h0 h_exists_hyp_20
      refine ⟨b, ?_, polynomial_rings_eq_lem_496, hbs, hba⟩
      have hle : submodule_abs_le_of_matrix_lem e' ≤ submodule_abs_le_of_matrix_lem e :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
      exact hle hb
    · push Not at hA
      obtain ⟨l, hl⟩ := polynomial_rings_exists_lem_4 hf h0
      exact ⟨e l, Submodule.subset_span ⟨l, rfl⟩, hl,
        artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl) (he.2 l), hA l⟩

end MatrixLinearNs2702

theorem MatrixLinearNs2702 : IsPolynomialRingsEqPred1562 := by
  intro G G' matrix_eq_zero_lem_168 hS s n L N P e hP he hL f hf h0 h_exists_hyp_20
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbs, hba⟩ :=
    MatrixLinearNs2702.rec matrix_eq_zero_lem_168.1 hS s n L P hP hL N 0 e (by simpa using he.1)
      (by simpa using he) f hf h0 h_exists_hyp_20
  refine ⟨b, hb, polynomial_rings_eq_lem_496, MatrixLinearNs2702.artin_galois_prop_lem_3028 ?_ hbs, hba⟩
  have h1 : s ≤ G^[99] s := matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_262 99 s
  exact (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_2330 h1 le_rfl).trans (matrix_eq_zero_lem_168.2 s)

end Arithmetic2.MilnorWood.Cone
