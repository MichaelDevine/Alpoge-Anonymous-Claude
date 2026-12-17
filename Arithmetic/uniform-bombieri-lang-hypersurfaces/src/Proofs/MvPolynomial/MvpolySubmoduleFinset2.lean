import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs532

theorem aux_sym_10705 {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aux_lem_12558 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : AuxNs193 s τ O) (hs : s ≤ s') : AuxNs193 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => aux_sym_10705 (hs' i) hs, hP⟩

theorem aux_sym_6756 {d s s' N : ℕ} {X : AuxNs6477 d} {e : Fin N → X.K} (h : X.AuxStruct302 s e) (hs : s ≤ s') :
    X.AuxStruct302 s' e :=
  ⟨h.1.trans hs, fun i => aux_sym_10705 (h.2 i) hs⟩

theorem aux_lem_32518 {d m : ℕ} {X : AuxNs6477 d} {f : X.K} (h : X.AuxNs2025 m f) : X.AuxNs4408 m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem aux_mem_lem_1253 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ aux_decl_369 e) : c * f ∈ aux_decl_369 (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem aux_mem_lem_1126 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ aux_decl_369 e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev auxDef_4941 {d : ℕ} (X : AuxNs6477 d) : AuxNs1828 :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end AuxNs532

open AuxNs532 in
theorem AuxNs532 : AuxNs6565 := by
  intro G G' h_step_51950 hS h_step_5210 aux_sym_7648 h_step_28865 s d L m j N X e hy he h_step_14704 hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := h_step_51950.1
  have h_step_32240 := hS.1
  have h_step_50180 := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, aux_sym_7472⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      aux_sym_9536 (G^[3] s) X.τ c ∧ AuxNs193 (G^[3] s) X.τ O ∧ aux_sym_9536 (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ aux_decl_369 e, (∀ a, X.AuxNs2025 m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases aux_sym_5417 : ∀ a, X.AuxNs4408 m (X.y a ^ j * e l)
    · have h_step_21078 : ∃ O, X.aux_sym_8606 O ∧ ¬ X.auxDef_9850 O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨aux_sym_5417, h⟩
      obtain ⟨O, h_step_52168, hreg⟩ := h_step_21078
      rcases h_step_28865 s d L m X (e l) O hy h_step_14704 (by omega) (by omega) (he.2 l) h_step_52168 with h | h
      · exact absurd h hreg
      obtain ⟨O', l', aux_sym_4595, hl', hout, aux_sym_7472⟩ := h
      have h1 : aux_sym_9536 (G s) X.τ ((1 : ℤ) : X.K) :=
        ((h_step_32240 (auxDef_4941 X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have h_step_22058 : G s ≤ G^[3] s := up (hG.aux_le_lem_6 hs0) (by norm_num)
      refine ⟨1, O', l', ?_, aux_lem_12558 aux_sym_4595 h_step_22058, aux_sym_10705 hl' h_step_22058, by simpa using hout, ?_⟩
      · simpa using aux_sym_10705 h1 h_step_22058
      · intro f _ hf
        have := aux_sym_7472 f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at aux_sym_5417
      obtain ⟨a, ha⟩ := aux_sym_5417
      have hq : AuxNs6360 s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : aux_sym_9536 (G s) X.τ (X.y a ^ j) := (h_step_50180 (auxDef_4941 X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : aux_sym_9536 (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, aux_sym_9536 (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        aux_sym_10705 ((h_step_32240 (auxDef_4941 X) (G^[1] s) _ _ hc1
          (aux_sym_10705 (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.aux_le_lem_6 le_rfl)
      have hF := aux_sym_7648 (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (aux_sym_6756 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', aux_sym_4595, hl', hout, aux_sym_7472⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.aux_le_lem_6 le_rfl
      refine ⟨X.y a ^ j, O', l', aux_sym_10705 hc1 (up le_rfl (by norm_num)),
        aux_lem_12558 aux_sym_4595 h3, aux_sym_10705 hl' h3, hout, ?_⟩
      intro f hf h_step_39156
      exact aux_sym_7472 _ ⟨aux_mem_lem_1253 e _ f hf, aux_lem_32518 (h_step_39156 a)⟩
  have hφ : ∀ i, aux_sym_9536 (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : aux_sym_9536 (G^[4] s) X.τ (c * e i) :=
      (h_step_32240 (auxDef_4941 X) (G^[3] s) _ _ hc (aux_sym_10705 (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (h_step_32240 (auxDef_4941 X) (G^[4] s) _ _ h4 (aux_sym_10705 hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, h_step_37854, h_step_51502, h_step_17652⟩ := h_step_5210 (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (aux_sym_6756 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (aux_lem_12558 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp h_step_37854
  have h_step_3861 : A i0 ≠ 0 := aux_sym_8999
  have hAK : ∀ i, aux_sym_9536 (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (h_step_32240 (auxDef_4941 X) (G^[6] s) (e l) (e l) (aux_sym_10705 (he.2 l) (up hs0 (by norm_num)))
      (aux_sym_10705 (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((h_step_51502 i).trans (Nat.pow_le_pow_right (by norm_num) (hG.aux_le_lem_6 le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (h_step_51950.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (aux_mem_lem_1126 e _ _) (aux_mem_lem_1126 e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), aux_sym_9536 (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (h_step_32240 (auxDef_4941 X) (G^[7] s) _ _ (hAK i) (aux_sym_10705 (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : aux_sym_9536 (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (h_step_32240 (auxDef_4941 X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (h_step_32240 (auxDef_4941 X) (G^[9] s) _ _
      (aux_sym_10705 (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact aux_sym_10705 hsum (h_step_51950.le (hG.aux_le_lem_6 (i := 9) le_rfl) (by norm_num))
  · intro f hf h_step_39156
    have h_step_24803 := aux_sym_7472 f hf h_step_39156
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert h_step_24803 using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := h_step_17652 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr h_step_3861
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

end aux_sym_5167.aux_sym_7962.AuxNs2938
