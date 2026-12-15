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

namespace MatrixLinearNs164

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem matrix_linear_prop_lem_900 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ArtinGaloisNs30 s τ O) (hs : s ≤ s') : ArtinGaloisNs30 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => artin_galois_prop_lem_3028 (hs' i) hs, hP⟩

theorem artin_galois_prop_lem_1888 {d s s' N : ℕ} {X : ConvexMeasureNs2086 d} {e : Fin N → X.K} (h : X.ConvexMeasureNs1988 s e) (hs : s ≤ s') :
    X.ConvexMeasureNs1988 s' e :=
  ⟨h.1.trans hs, fun i => artin_galois_prop_lem_3028 (h.2 i) hs⟩

theorem matrix_linear_mem_lem_2770 {d m : ℕ} {X : ConvexMeasureNs2086 d} {f : X.K} (h : X.IsForm m f) : X.CoreArithmeticNs2582 m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem submodule_mem_lem_218 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ submodule_abs_le_of_matrix_lem e) : c * f ∈ submodule_abs_le_of_matrix_lem (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem matrix_linear_mem_lem_1130 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ submodule_abs_le_of_matrix_lem e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev artinGaloisDef_576 {d : ℕ} (X : ConvexMeasureNs2086 d) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end MatrixLinearNs164

open MatrixLinearNs164 in
theorem MatrixLinearNs164 : AbelianHeightsNs546 := by
  intro G G' h_step_hyp_58680 hS h_step_hyp_5954 coreArithmeticDef_2040 h_step_hyp_32752 s d L m j N X e hy he h_le_hyp_4022 hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_step_hyp_58680.1
  have h_mem_hyp_2498 := hS.1
  have h_step_hyp_56674 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, core_arithmetic_prop_lem_2620⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      AlgOfSize (G^[3] s) X.τ c ∧ ArtinGaloisNs30 (G^[3] s) X.τ O ∧ AlgOfSize (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ submodule_abs_le_of_matrix_lem e, (∀ a, X.IsForm m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases diff_on_diff_exists_lem_8 : ∀ a, X.CoreArithmeticNs2582 m (X.y a ^ j * e l)
    · have h_step_hyp_23802 : ∃ O, X.CoreArithmeticNs3170 O ∧ ¬ X.IsValExistsPred84 O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨diff_on_diff_exists_lem_8, h⟩
      obtain ⟨O, h_step_hyp_58940, hreg⟩ := h_step_hyp_23802
      rcases h_step_hyp_32752 s d L m X (e l) O hy h_le_hyp_4022 (by omega) (by omega) (he.2 l) h_step_hyp_58940 with h | h
      · exact absurd h hreg
      obtain ⟨O', l', polynomial_rings_eq_of_mvpoly_poly_lem_560, hl', hout, core_arithmetic_prop_lem_2620⟩ := h
      have h1 : AlgOfSize (G s) X.τ ((1 : ℤ) : X.K) :=
        ((h_mem_hyp_2498 (artinGaloisDef_576 X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have h_le_hyp_6126 : G s ≤ G^[3] s := up (hG.abelian_heights_le_lem_2 hs0) (by norm_num)
      refine ⟨1, O', l', ?_, matrix_linear_prop_lem_900 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_le_hyp_6126, artin_galois_prop_lem_3028 hl' h_le_hyp_6126, by simpa using hout, ?_⟩
      · simpa using artin_galois_prop_lem_3028 h1 h_le_hyp_6126
      · intro f _ hf
        have := core_arithmetic_prop_lem_2620 f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at diff_on_diff_exists_lem_8
      obtain ⟨a, ha⟩ := diff_on_diff_exists_lem_8
      have hq : QuotOfSize s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : AlgOfSize (G s) X.τ (X.y a ^ j) := (h_step_hyp_56674 (artinGaloisDef_576 X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : AlgOfSize (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, AlgOfSize (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        artin_galois_prop_lem_3028 ((h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[1] s) _ _ hc1
          (artin_galois_prop_lem_3028 (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.abelian_heights_le_lem_2 le_rfl)
      have hF := coreArithmeticDef_2040 (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (artin_galois_prop_lem_1888 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', polynomial_rings_eq_of_mvpoly_poly_lem_560, hl', hout, core_arithmetic_prop_lem_2620⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.abelian_heights_le_lem_2 le_rfl
      refine ⟨X.y a ^ j, O', l', artin_galois_prop_lem_3028 hc1 (up le_rfl (by norm_num)),
        matrix_linear_prop_lem_900 polynomial_rings_eq_of_mvpoly_poly_lem_560 h3, artin_galois_prop_lem_3028 hl' h3, hout, ?_⟩
      intro f hf h_step_hyp_44314
      exact core_arithmetic_prop_lem_2620 _ ⟨submodule_mem_lem_218 e _ f hf, matrix_linear_mem_lem_2770 (h_step_hyp_44314 a)⟩
  have hφ : ∀ i, AlgOfSize (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : AlgOfSize (G^[4] s) X.τ (c * e i) :=
      (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[3] s) _ _ hc (artin_galois_prop_lem_3028 (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[4] s) _ _ h4 (artin_galois_prop_lem_3028 hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, h_ne_zero_hyp_1368, h_log_hyp_526, h_step_hyp_19956⟩ := h_step_hyp_5954 (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (artin_galois_prop_lem_1888 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (matrix_linear_prop_lem_900 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Function.ne_iff.mp h_ne_zero_hyp_1368
  have h_step_hyp_4400 : A i0 ≠ 0 := matrix_linear_eq_zero_lem_1390
  have hAK : ∀ i, AlgOfSize (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[6] s) (e l) (e l) (artin_galois_prop_lem_3028 (he.2 l) (up hs0 (by norm_num)))
      (artin_galois_prop_lem_3028 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((h_log_hyp_526 i).trans (Nat.pow_le_pow_right (by norm_num) (hG.abelian_heights_le_lem_2 le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_step_hyp_58680.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (matrix_linear_mem_lem_1130 e _ _) (matrix_linear_mem_lem_1130 e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), AlgOfSize (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[7] s) _ _ (hAK i) (artin_galois_prop_lem_3028 (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_mem_hyp_2498 (artinGaloisDef_576 X) (G^[9] s) _ _
      (artin_galois_prop_lem_3028 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact artin_galois_prop_lem_3028 hsum (h_step_hyp_58680.le (hG.abelian_heights_le_lem_2 (i := 9) le_rfl) (by norm_num))
  · intro f hf h_step_hyp_44314
    have h_mem_hyp_1946 := core_arithmetic_prop_lem_2620 f hf h_step_hyp_44314
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert h_mem_hyp_1946 using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := h_step_hyp_19956 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr h_step_hyp_4400
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end Arithmetic2.MilnorWood.PolynomialRingsNs966
