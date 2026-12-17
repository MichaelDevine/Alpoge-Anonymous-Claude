import Proofs.General.AuxLemmas1463
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly133
import Proofs.Galois.GaloisIntermediateFieldDerivationEq4
import Proofs.MvPolynomial.MvpolyPolySubmodule47

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open MvPolynomial
theorem aux_lem_16058 (e : ℕ) : aux_sym_4729.AuxNs301.C.auxDef_13630 e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_step_21811 hY
  obtain ⟨-, -, -, aux_sym_2511, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (aux_sym_2511 i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (aux_sym_2511 i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = mvpolyComplexAevalDef_4 x φ P ∧
      (∀ b, mvpolyComplexDef_2 (P b) (κ b) (κ a + d)) ∧ ∀ b, mvpolySubringComplexDef AuxNs7 (P b) :=
    fun i a => mvpoly_complex_eq_of_subring_lem x φ κ AuxNs7 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ h_step_14648 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M aux_sym_7333 hM using fun i a b => ring_hom_complex_le_of_mvpoly_lem (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have h_step_14704 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => aux_sym_7333 i a b
  have hL : ∀ τ i a, ∑ b, mvpolyRingHomComplexDef_9 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => aux_sym_7333 i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => aux_sym_7333 i' a' b) (Finset.mem_univ i)))
  have h_step_47137 : mvpolyComplexDef_2 𝔇 0 (d + 1) := of_mvpoly_complex_lem_33 𝔇 (d + 1) hh
  have h_step_55403 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, mvpolyRingHomComplexDef_9 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold mvpolyRingHomComplexDef_9
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_step_21811 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_30459 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := card_le_of_mvpoly_complex_lem_3 𝔇 (d + 1) h_step_47137
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_step_24276 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_step_21811 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_step_24276 z hz
  let aux_sym_3673 : Subring ℂ := K.toSubalgebra.toSubring
  have h_step_50634 : mvpolySubringComplexDef aux_sym_3673 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem aux_sym_3673
  have h_step_31141 : ∀ i a b, mvpolySubringComplexDef aux_sym_3673 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem aux_sym_3673
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have h_step_12049 : mvpolyComplexAevalDef_4 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold mvpolyComplexAevalDef_4
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, mvpolyComplexDef_2 (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact mvpoly_complex_lem_27 _ _
  have h_step_42514 : ∀ b, mvpolySubringComplexDef aux_sym_3673 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem aux_sym_3673
      · exact zero_mem aux_sym_3673
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem aux_sym_3673
  have h_step_12667 := eq_of_derivation_mvpoly_lem_5 x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [h_step_12049] at h_step_12667
  have h_step_47644 := of_mvpoly_complex_lem_72 𝔇 Q κ d h_step_47137 h_step_14648 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_step_12667]
    exact of_mvpoly_subring_lem_4 x φ κ aux_sym_3673 K (fun c hc => hc) _ _ h_step_47644 (of_mvpoly_subring_lem_5 aux_sym_3673 𝔇 Q h_step_50634 h_step_31141 P₀ h_step_42514 l)
  · intro τ χ hχ
    have hr0 : mvpolyRingHomComplexDef τ P₀ ≤ 1 := by
      unfold mvpolyRingHomComplexDef
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, mvpoly_complex_eq_zero_of_ring_hom_lem])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (norm_le_of_ring_hom_complex_lem_4 τ μ 1).trans (by simp)
    have aux_sym_6565 := le_of_mvpoly_ring_hom_lem_9 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_step_47137 h_step_14648 (hA τ) (hL τ) h_step_14704 k P₀ h0 l
    have hb := norm_exp_le_of_mvpoly_lem x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ h_step_47644
    have h_step_45916 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_step_55403 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < aux_decl_347 l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_step_34820 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (aux_decl_347 l : ℕ) := by
      have := card_prod_le_of_list_lem l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_le_lem_197 e d Y _ hY h_step_55403 h_step_30459
    have aux_sym_8919 := exp_le_lem_260 l.length k (aux_decl_347 l) e _ L (Y ^ (2 * e + 5)) hF h_step_34820 h_step_45916 h_step_14704 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (aux_decl_347 l : ℂ))‖ = 1 / (aux_decl_347 l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold aux_decl_385
    rw [Algebra.smul_def, map_mul, hχ, ← h_step_12667, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (aux_decl_347 l : ℝ) * ‖χ (mvpolyComplexAevalDef_4 x φ (mvpolyComplexListDef 𝔇 Q P₀ l))‖
        ≤ 1 / (aux_decl_347 l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_sym_6565.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / aux_decl_347 l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_8919 (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end aux_sym_6671.aux_sym_9728
namespace aux_sym_6671.aux_sym_9728.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem aux_lem_2387 (fin : auxDef_5734) (aux_sym_10982 : auxDef_1553) {e c : ℕ} (aux_sym_8474 : aux_sym_4729.AuxNs301.C.auxDef_13630 e c) : aux_sym_4729.AuxNs301.C.auxDef_3849 e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, aux_sym_10982⟩ := And.intro (fin e) (aux_sym_10982 e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, aux_sym_2616⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => aux_exists_lem_160 h (f2 a).1 (aux_lem_25700 aux_le_lem_6117 (f2 a).2)
  have aux_sym_7933 := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h_step_1397 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8474 R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => aux_sym_2616 _ _ ((h.aux_sym_1508 i).1 _ _ (f2 a).1)
      (f1 i _ (aux_lem_25700 aux_le_lem_6117 (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, aux_sym_6544⟩ := aux_sym_10982 R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, aux_sym_5336, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (aux_sym_2616 k r a i), fun g hg => ⟨⟨aux_mem_lem_699 h (fun a => (f2 a).1) hg, fun l =>
      ⟨aux_sym_6544 k g hg l, fun τ χ t => ?_⟩⟩, fun l => (aux_sym_5555 k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have aux_sym_2778 : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have h_step_28263 : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans aux_sym_2778), sq_nonneg Y]
  rw [show aux_decl_385 x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * aux_decl_385 x δ 𝔇 1 l g by
    rw [aux_decl_385, aux_decl_385, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((aux_sym_5555 k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left h_step_28263 l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left h_step_28263 k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end aux_sym_6671.aux_sym_9728.A
namespace aux_sym_6671.aux_sym_9728.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem aux_le_lem_3942 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (h_step_14792 : finsetISupSumDef) (aux_sym_2134 : auxDef_4428 S) {n : ℕ} (_ : n ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs301.C.auxDef_11265 S n c := by
  obtain ⟨c, aux_sym_10091, hc⟩ := aux_sym_4729.AuxNs4961.aeval_eval_le_lem (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, aux_sym_10091.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun D Γ M w Ξ Y s 𝔇 β h x _ aux_sym_9054 ch dl _ => ?_⟩
  obtain ⟨lv, aux_sym_2908⟩ := ch.aux_sym_5807
  have aux_sym_2187 := lv.2.2.1.trans lv.2.2.2
  have aux_sym_1009 : ∀ Γ, aux_sym_2639.AuxNs5727 D Γ M → ∃ δ, aux_sym_3464 (complexDef_360 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := aux_sym_2134 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.aux_sym_3870, l, aux_sym_2908⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, h_step_12556⟩, _, aux_sym_1252⟩ := And.intro (aux_sym_1009 _ ⟨lv.1, lv.2.1, le_rfl, aux_sym_2187⟩) (aux_sym_1009 _ ⟨lv.1, lv.2.1, aux_sym_2187, le_rfl⟩)
  have ext : ∀ {a b : aux_sym_7723 D M w}, (∀ y t, aux_sym_1812 y t a = aux_sym_1812 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨aux_sym_6643, aux_sym_3055, -⟩ := aux_decl_53 ch
  obtain ⟨_, Δ, z, h_step_29804, em, -⟩ := ch.emb
  have aux_sym_3558 : ∀ N, 0 < N → D.aux_sym_5807 N ≤ D.aux_sym_5807 3 → ∀ k n (f : Fin n → aux_sym_7723 D M w), (∀ i, f i ∈ complexDef_360 M w (D.aux_sym_5807 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.aux_decl_190 D := fun N aux_sym_3759 l k n f m i =>
    em.dim N _ n (fun i => aux_sym_262 (f i)) aux_sym_3759 (fun i => (((h_step_14792 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_step_14792 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [aux_eq_lem_12398 y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, aux_sym_2⟩ := aux_decl_401 (w := w) cn aux_sym_1771 h_step_14792 ⟨lv.1, lv.2.1, aux_sym_2187, le_rfl⟩
  have en := (aux_le_lem_2449 D).trans aux_sym_9054
  have y2 := aux_sym_2908.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.aux_decl_190 D * (W.aux_decl_190 D + 2) ^ (W.aux_decl_190 D + 1), le_trans ?_ (hc Y y2), fun f _ => aux_sym_7869 h_step_12556 aux_sym_6643 ?_
    (aux_sym_3558 M lv.1 aux_sym_2187) f fun _ => (h_step_14792 D M w).2.2.1.ge trivial, (⨆ k, complexDef_360 M w (D.aux_sym_5807 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 aux_sym_1252.aux_sym_8744.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (aux_sym_1252.aux_sym_8744.2.1 i),
    aux_sym_7869 aux_sym_1252 aux_sym_6643 le_rfl (aux_sym_3558 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg aux_sym_3055 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.aux_decl_190 D * (W.aux_decl_190 D + 2) ^ (W.aux_decl_190 D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (aux_sym_1252.aux_sym_8744.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ complexDef_360 M w (D.aux_sym_5807 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, aux_sym_2639.aux_sym_8648.aux_subset_lem_152 lv.2.2.1 a, b⟩) m
  choose v aux_sym_6589 using (aux_sym_2 k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (aux_sym_6589 i₀ y t).trans (e₀ k r m y t)⟩,
    aux_sym_962 _ v fun j => ?_⟩
  obtain ⟨u, u1, aux_sym_8753⟩ := (aux_sym_2 _ _ (aux_mem_lem_967 h_step_12556 m j)).1
  exact (ext fun y t => by simp only [aux_sym_8753, map_sum, map_pow, aux_sym_6589] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end aux_sym_6671.aux_sym_9728.A
