import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_93 {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : AuxNs2755 Ω l) (m : ℕ) : ∃ z : List F, AuxNs2755 Ω z ∧ listSumDef_10 K z = (m : ℚ) • listSumDef_10 K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [AuxNs2755], by simp [aux_sym_6194], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [eq_of_list_lem_118, h2]; push_cast; module

theorem aux_lem_31155 {K σ : Type} [Field K] [Fintype σ] (f : AuxNs190 K →ₗ[ℚ] ℝ) (M : σ → AuxNs190 K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem aux_lem_14791 : auxDef_2929 := by
  intro ⟨hC, hA⟩ h_step_30344 h_step_6291 h_step_51950 h_step_36235 h_step_19722 hTop h_step_14141 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, aux_sym_2765, hH, -, hd⟩ := h_step_51950 L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := h_step_36235 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, h_step_24466, nR, aux_sym_10836⟩ := h_step_6291 L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = aux_decl_224 K S₀ - listSumDef_10 K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := aux_lem_31155 (B D) fun i => M i + X
  have d1 := aux_lem_386 hC hx hy
  refine ⟨2 * aux_sym_2928 Ω F + |B (aux_sym_347 K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_lem_93 (K := K) aux_sym_2765 m
  have aux_sym_2971 : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [sum_eq_lem_754, (hI α α.2).1, add_assoc]
  have aux_sym_1682 : (m : ℚ) • X + D + listSumDef_10 K (l₀ ++ z) = aux_decl_224 K S₀ + (m : ℚ) • (X + listSumDef_10 K l) := by
    rw [eq_of_list_lem_118, aux_sym_619, hD]; module
  obtain ⟨ν, U, aux_sym_5336, -, aux_sym_3657⟩ := h_step_14141 L Ω K t x ht hx B hB F y hy _ I _ _
    (h_step_19722 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (h_step_24466 u) (aux_sym_7014 u)) (fun α => by
      rw [aux_sym_2971]
      refine ⟨(AuxNs111.mono (fun i => ((of_finset_lem_265 (hH i).2.1).aux_sym_60 (of_list_lem_31 l)).congr fun V hV => ?_) _).add
        (hD ▸ (of_finset_lem_265 n0).aux_sym_60 (of_list_lem_31 l₀)), ?_⟩
      · rw [aux_eq_lem_4440, (hH i).2.2 V hV, ← aux_eq_lem_4440]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (aux_sym_347 K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have aux_sym_6438 : (0 : ℝ) ≤ aux_sym_2928 Ω F := by positivity
        rw [aux_decl_262, map_add]
        nlinarith) (by rw [aux_sym_1682]; exact hT m I hI)
  have aux_sym_8671 : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have aux_sym_9236 : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [aux_sym_2971]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := h_step_30344 L Ω K t x ht hx _ _ ν U aux_sym_5336 (by
    refine lt_of_lt_of_le ?_ aux_sym_3657
    simp only [aux_decl_262]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, aux_sym_2634]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at aux_sym_9236 ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * aux_sym_2928 Ω F + |B (aux_sym_347 K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have aux_sym_6438 : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have aux_sym_6135 : 0 ≤ Q := le_trans (by positivity) a2.le
    have aux_sym_1912 : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 aux_sym_6135])
  obtain ⟨r, hr, aux_sym_6612⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using aux_sym_6612)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine aux_lem_607 _ ?_ (hφ V hV).2
  rw [aux_lem_32305, hD, aux_eq_lem_4440, aux_sym_10836 V hV, aux_lem_32305, div_mul_cancel_left₀ (aux_ne_zero_lem_924 _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (alg_hom_le_of_finset_lem nR V hr) zero_le)

end aux_sym_5167.AuxNs6225.AuxNs4727
