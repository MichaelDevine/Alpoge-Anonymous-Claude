import Proofs.NumberField.NumberFieldPlaceMvpoly64
import Proofs.NumberField.NumberFieldMvpolyFinrankNeZero5
import Proofs.General.AuxLeLemmas74

noncomputable section

namespace aux_sym_5167.AuxNs436

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479.aux_sym_340 NumberField Height Module aux_sym_4157
open Fintype (card)

namespace AuxNs2523

theorem aux_decl_21 (h_step_13420 : AuxNs5228) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : numberFieldSumDef_3 G)
    (hT : numberFieldFinrankLogDef_53 G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : AuxStruct29 ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ aux_sym_388 g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ aux_sym_388 g (D.f i).1 ∧
      aux_sym_388 g (D.f i).2)
    (aux_sym_8921 : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → aux_sym_388 g r → aeval D.y r = 0 →
        aux_decl_308 D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → aux_decl_308 D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * aux_decl_308 D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (auxDef_8234 w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              AuxNs6103.aux_sym_4393 w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨aux_sym_4939, h_step_14340, h_step_54804, h_step_22585, h_step_21963⟩ := aux_sym_5639 hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans h_step_14340
  have hom := D.aux_lem_515 (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, aux_sym_388 g (D.f i).1 ∧ aux_sym_388 g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, aux_sym_388 g' (D.rel l) := fun l => aux_sym_6714 h_step_14340 (D.aux_lem_30374 hg1 hp hpb l)
  have h_step_14040 : card D.T ≤ g' := (D.card_le_lem_142 hcard).trans h_step_54804
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x h_step_14040 (aux_sym_8921.trans hgg') D.aux_ne_zero_lem_23
  have h_step_2583 : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans h_step_22585
  refine ⟨D.v V, fun r m hr hb h0 => D.eq_zero_of_mvpoly_aeval_lem_2 V hV1 hr (aux_sym_6714 hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases aux_sym_8036 : ∃ a, D.aux_decl_88 V a ≠ 0
    · obtain ⟨a, ha⟩ := aux_sym_8036
      left
      refine ⟨a, D.b₀, ?_⟩
      have aux_sym_10642 : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.aux_decl_88 V D.b₀ = 0
        rw [D.aux_eq_zero_lem_616 hom V hV1 hrel, mul_zero]
      rw [aux_sym_10642, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at aux_sym_8036
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast aux_sym_8921
      have aux_sym_7163 : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.aux_eq_lem_12244, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.aux_sym_177 a hya)
          rw [← D.aux_eq_lem_10385 V a hya, aux_sym_8036 a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.aux_eq_lem_14691] at h
            have h_step_43670 : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [finrank_eq_lem_51]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' h_step_43670
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => aux_sym_7163 a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_21963
      push_cast at hfin
      rw [← D.aux_eq_lem_13929, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (sum_le_lem_437 _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i aux_sym_3241
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, aux_sym_3241⟩ with h | h
      · left
        have htan := D.aux_decl_207 hom V hV1 hrel ⟨.inr (.inr i), hi1, aux_sym_3241⟩
        intro heq
        apply h
        rw [htan]
        change (aux_decl_308 D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * aux_decl_308 D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans h_step_2583
  · intro b k hb hk size
    by_cases aux_sym_8036 : ∃ a, D.aux_decl_88 V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.aux_lem_1573 h_step_13420 hom (fun j k => (hp j k).1) V hV1 hrel hD aux_sym_8036 b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.auxDef_12808 V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.auxDef_12808 V b k w.1 ≤ _
      have aux_sym_9278 := hV3 a' b'
      have h_step_1588 : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast h_step_22585
      have hH := D.sum_le_lem_283 hom hQ hg1 hp hpb hι aux_sym_8921
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.card_le_lem_142 hcard
      have h_step_8519 : 0 ≤ logHeight D.y := logHeight_nonneg _
      have h_step_2695 : (1 : ℝ) ≤ G g := by exact_mod_cast aux_sym_4939
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have h_step_37854 : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have h_step_45568 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have h_step_43592 : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff h_step_37854]
        ring
      have h_step_22516 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have h_step_2030 : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), h_step_45568]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at aux_sym_8036
      have aux_sym_6589 : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.aux_decl_88 V a = 0
        rw [aux_sym_8036 a, mul_zero]
      have aux_sym_2965 : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (auxDef_8234 w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [aux_sym_6589]
        simp [auxDef_8234, aux_decl_308]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (aux_sym_2965 w.1)).elim, ?_⟩
      simp only [aux_sym_2965, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          AuxNs6103.aux_sym_4393 w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end AuxNs2523

open AuxNs2523 in
theorem aux_lem_27977 : AuxNs5787 := by
  intro h_step_13420 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y aux_sym_8921 hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact aux_decl_21 h_step_13420 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf aux_sym_8921 hD

end aux_sym_5167.AuxNs436
