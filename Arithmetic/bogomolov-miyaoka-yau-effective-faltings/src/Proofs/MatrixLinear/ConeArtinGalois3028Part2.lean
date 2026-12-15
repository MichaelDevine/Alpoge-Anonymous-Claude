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

namespace MatrixLinearNs2342

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem matrix_linear_prop_lem_900 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ArtinGaloisNs30 s τ O) (hs : s ≤ s') : ArtinGaloisNs30 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => artin_galois_prop_lem_3028 (hs' i) hs, hP⟩

theorem artin_galois_prop_lem_1888 {n r s s' : ℕ} {X : CoreArithmeticNs2252 n} {e : Fin r → X.K} (h : X.ConvexMeasureNs1988 s e) (hs : s ≤ s') :
    X.ConvexMeasureNs1988 s' e :=
  ⟨h.1.trans hs, fun i => artin_galois_prop_lem_3028 (h.2 i) hs⟩

theorem matrix_linear_prop_lem_1156 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : CoreArithmeticNs2844 g z) (hg : g ≤ g') : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => artin_galois_prop_lem_3028 (hw l) hg, hgen⟩

theorem matrix_linear_mem_lem_1130 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ submodule_abs_le_of_matrix_lem e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev artinGaloisDef_576 {n : ℕ} (X : CoreArithmeticNs2252 n) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem sum_eq_lem_1002 {n N : ℕ} {B : CoreArithmeticNs2252 n} (C : ComplexAnalyticNs64 B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_linear_mem_lem_1414 {n N : ℕ} {B : CoreArithmeticNs2252 n} (C : ComplexAnalyticNs64 B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ submodule_abs_le_of_matrix_lem e) : C.a * C.ι (y * f) ∈ submodule_abs_le_of_matrix_lem (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (sum_eq_lem_1002 C y e q 1).symm⟩

theorem core_arithmetic_le_lem_104 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hML : IsPolynomialRingsIffPred32) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {s n N : ℕ}
    {P : PolynomialRingsNs108 n} {e : Fin N → P.B.K} (hP : P.PolynomialRingsNs10 s) (he : P.B.ConvexMeasureNs1988 s e) :
    ∀ C ∈ P.log, ∀ i j, AlgOfSize (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.core_arithmetic_le_lem_36 s).le
  have h1 : AlgOfSize (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (artinGaloisDef_576 P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : AlgOfSize (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (artinGaloisDef_576 C.Y) (G s) _ _ (artin_galois_prop_lem_3028 (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem val_ne_lem_10 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hML : IsPolynomialRingsIffPred32) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (h_finrank_le_hyp_28 : IsAbsLePred106 G) (hRS : IsAbsLePred22 G) {s n L N : ℕ} {P : PolynomialRingsNs108 n}
    {e : Fin N → P.B.K} (hP : P.PolynomialRingsNs10 s) (he : P.B.ConvexMeasureNs1988 s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.WittSubspaceNs266 L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      ArtinGaloisNs30 (G^[3] s) C.Y.τ O ∧ AlgOfSize (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ submodule_abs_le_of_matrix_lem e, (∀ k, P.CoreArithmeticNs3540 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.abelian_heights_le_lem_2 le_rfl
  have hw := core_arithmetic_le_lem_104 hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases diff_on_diff_exists_lem_8 : ∀ C ∈ P.log, C.Y.CoreArithmeticNs2582 C.t P.m (C.a * C.ι (P.y i * e l))
  · have h_step_hyp_23802 : ∃ C ∈ P.reg, ∃ O, SchemesCurvesSchemeNs O C.t ∧
        ¬ C.Y.IsValExistsPred84 O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨diff_on_diff_exists_lem_8, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := h_step_hyp_23802
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (matrix_linear_prop_lem_1156 hCs.1 h2) (artin_galois_prop_lem_1888 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', polynomial_rings_eq_of_mvpoly_poly_lem_560, hl', hout, core_arithmetic_prop_lem_2620⟩ := h
    refine ⟨C, P.sub hC, i, O', l', matrix_linear_prop_lem_900 polynomial_rings_eq_of_mvpoly_poly_lem_560 h3, artin_galois_prop_lem_3028 hl' h3, hout, ?_⟩
    intro f _ h_exists_hyp_20
    exact core_arithmetic_prop_lem_2620 _ (by simpa using (h_exists_hyp_20 i).2 C hC)
  · push Not at diff_on_diff_exists_lem_8
    obtain ⟨C, hC, hnot⟩ := diff_on_diff_exists_lem_8
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', polynomial_rings_eq_of_mvpoly_poly_lem_560, hl', hout, core_arithmetic_prop_lem_2620⟩ := h_finrank_le_hyp_28 (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (matrix_linear_prop_lem_1156 hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (artin_galois_prop_lem_1888 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', matrix_linear_prop_lem_900 polynomial_rings_eq_of_mvpoly_poly_lem_560 h3, artin_galois_prop_lem_3028 hl' h3, hout, ?_⟩
    intro f hf h_exists_hyp_20
    exact core_arithmetic_prop_lem_2620 _ ⟨matrix_linear_mem_lem_1414 C _ e f hf, by simpa using (h_exists_hyp_20 i).1 C hC⟩

end MatrixLinearNs2342

open MatrixLinearNs2342 in
theorem MatrixLinearNs2342 : AbelianHeightsNs58 := by
  intro hML G G' h_step_hyp_58680 hS h_step_hyp_30772 h_finrank_le_hyp_28 hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_step_hyp_58680.1
  have h_mem_hyp_2498 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, core_arithmetic_prop_lem_2620⟩ := val_ne_lem_10 hG hML hS h_finrank_le_hyp_28 hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := core_arithmetic_le_lem_104 hG hML hS hP he C hC i
  have hφ : ∀ j, AlgOfSize (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (h_mem_hyp_2498 (artinGaloisDef_576 C.Y) (G^[3] s) _ _ (artin_galois_prop_lem_3028 (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, h_ne_zero_hyp_1368, h_log_hyp_526, h_step_hyp_19956⟩ := ((h_step_hyp_30772 (G^[4] s) n C.Y
    (matrix_linear_prop_lem_1156 hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (matrix_linear_prop_lem_900 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp h_ne_zero_hyp_1368
  have h_step_hyp_4400 : A i0 ≠ 0 := matrix_linear_eq_zero_lem_1390
  have hAK : ∀ j, AlgOfSize (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (h_mem_hyp_2498 (artinGaloisDef_576 P.B) (G^[6] s) (e l) (e l) (artin_galois_prop_lem_3028 (he.2 l) (up hs0 (by norm_num)))
      (artin_galois_prop_lem_3028 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((h_log_hyp_526 j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.abelian_heights_le_lem_2 (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_step_hyp_58680.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (matrix_linear_mem_lem_1130 e _ _) (matrix_linear_mem_lem_1130 e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), AlgOfSize (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (h_mem_hyp_2498 (artinGaloisDef_576 P.B) (G^[7] s) _ _ (hAK j)
        (artin_galois_prop_lem_3028 (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (h_mem_hyp_2498 (artinGaloisDef_576 P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_mem_hyp_2498 (artinGaloisDef_576 P.B) (G^[9] s) _ _
      (artin_galois_prop_lem_3028 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact artin_galois_prop_lem_3028 hsum (h_step_hyp_58680.le (hG.abelian_heights_le_lem_2 (i := 9) le_rfl) (by norm_num))
  · intro f hf h_step_hyp_44314
    have h_mem_hyp_1946 := core_arithmetic_prop_lem_2620 f hf h_step_hyp_44314
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← sum_eq_lem_1002]; exact h_mem_hyp_1946
    have hq := h_step_hyp_19956 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr h_step_hyp_4400
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end Arithmetic2.MilnorWood.Cone
