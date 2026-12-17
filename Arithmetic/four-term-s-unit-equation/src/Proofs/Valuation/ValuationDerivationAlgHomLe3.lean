import Proofs.Valuation.ValuationDerivationPolyEq14
import Proofs.Valuation.ValuationDerivationPolyNeZero3

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

section h_step_47628
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : AuxStruct20 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem AuxNs188.aux_sym_3679 {c : K} (h : AuxNs188 c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → aux_sym_7570 c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.aux_decl_282 t t'.2, t, t'.1⟩

variable (A j) in
theorem aux_lem_8520 (hc : A.c j ≠ 0) (h : aux_sym_7570 (A.c j) 0 ρ) (S : aux_sym_348 p K F D) (d : S.Dir)
    (h0 : S.aux_sym_6643 = (A.H j).v 0 ρ) (hw : AuxNs421 A j 0 ρ o (S.w d)) : AuxNs451 S d := by
  obtain ⟨h_step_15108, h_step_18868, hst⟩ := A.fld_2262 j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : AuxNs188 (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → aux_sym_6360 (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((aux_sym_9748 (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (h_step_15108 * τ) ≠ 0 ∧
      Real.log (‖h_step_15108‖ * max ‖((aux_sym_9748 (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ aux_sym_6360 (S.w d (D g / g - ι (h_step_15108 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, aux_sym_6544⟩ := AuxNs1632.aeval_ne_zero_of_valuation_prime_lem _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, aux_sym_5336, aux_sym_5555, a1, a2⟩ := AuxNs1632.lt_of_prime_lem_11 P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', aux_sym_1630, aux_sym_8407, aux_sym_6691⟩ := AuxNs1632.lt_of_prime_lem_11 Q (fun e => aux_sym_6544 (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        AuxNs1632.primeNormCoeffDef_2 P t k ∧ AuxNs1632.primeNormCoeffDef_2 Q t k' := by
      have l1 := min_le_left ε ε'
      have aux_sym_1247 := min_le_right ε ε'
      cases o
      · exact ⟨aux_sym_5555, aux_sym_1630, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, aux_sym_6691 t (by linarith) t2⟩⟩
      · exact ⟨aux_sym_5336, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), aux_sym_8407 t t1 (by linarith)⟩⟩
    obtain ⟨r, aux_sym_6612, -, -, r1, r2⟩ := hd.aux_sym_3679 (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.aux_decl_158 h.2.1 hg (n := (k : ℤ) - k') aux_sym_6612 r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (AuxNs1632.norm_log_eq_of_derivation_lem_2 (A.H j).toAuxStruct28 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((aux_sym_9748 (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : aux_sym_9184 (A.c j) 0 ρ o fun σ => D g / g - ι (h_step_15108 * τ) ≠ 0 ∧
        Real.log (‖h_step_15108‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ aux_sym_6360 ((A.H j).v 0 σ (D g / g - ι (h_step_15108 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos aux_sym_6612 p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log aux_sym_6612 r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff aux_sym_6612 s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 aux_sym_6612).1 (by linarith [t2.2]))⟩
      have aux_sym_3558 := dom _ (r2 σ this.1 this.2).2
      exact AuxNs1632.alg_hom_norm_ne_zero_of_derivation_lem (A.H j).toAuxStruct28 h_step_15108 h_step_18868 hst σ s g hg P Q (hs 0 σ s) k k' aux_sym_3558.1 aux_sym_3558.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.aux_lem_373 h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (h_step_15108 * τ) = x at *
    generalize Real.log (‖h_step_15108‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have aux_sym_10448 : aux_sym_9184 (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - aux_sym_6360 (S.w d x)) / (|(aux_sym_9748 (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, aux_sym_10146⟩ := ((ev.aux_decl_400 aux_sym_10448).aux_decl_400 (hw x x0)).aux_lem_373 h
    have aux_sym_10046 := (lt_div_iff₀ (by positivity)).1 c2
    have aux_sym_4544 := c1.2
    rw [aux_sym_10146] at aux_sym_4544
    nlinarith [neg_abs_le (aux_sym_9748 (S.w d x) : ℝ)]
  refine ⟨h_step_15108, h_step_18868, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : aux_sym_9748 (S.w d g) = 0
    · rw [hm]
      simp
    have h_step_50450 : ((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 h_step_50450
    obtain ⟨aux_sym_8036, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at aux_sym_8036 hle
    have e1 : ((aux_sym_9748 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_step_15108 =
        algebraMap (PadicAlgCl p) F (((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108) := by
      rw [map_mul, map_intCast]
    have aux_sym_1068 : ((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108 ≠ 0 := mul_ne_zero h_step_50450 h_step_18868
    rw [e1, AuxNs1632.iff_of_derivation_prime_lem_2 S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 aux_sym_1068) aux_sym_8036, hconst _ aux_sym_1068, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have h_step_17158 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have h_step_22197 : ‖((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / h_step_15108‖ := by
      by_contra aux_sym_8036
      obtain ⟨hx, hle⟩ := hbound g hg (κ / h_step_15108) aux_sym_8036
      rw [mul_div_cancel₀ _ h_step_18868] at hx hle
      have hle' : S.aux_sym_6643 (algebraMap (PadicAlgCl p) F κ) ≤
          S.aux_sym_6643 (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [AuxNs1632.iff_of_derivation_prime_lem_2 S d h_step_17158 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖h_step_15108‖ * ‖κ / h_step_15108‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h_step_18868)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have h_step_50450 : ((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at h_step_22197
      exact div_ne_zero hκ' h_step_18868 h_step_22197
    have aux_sym_1068 : ((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108 ≠ 0 := mul_ne_zero h_step_50450 h_step_18868
    have hnorm : ‖((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108‖ = ‖κ‖ := by
      rw [norm_mul, h_step_22197, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h_step_18868)]
    have e1 : ((aux_sym_9748 (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F h_step_15108 =
        algebraMap (PadicAlgCl p) F (((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((aux_sym_9748 (S.w d g) : ℤ) : PadicAlgCl p) * h_step_15108)
        ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_1068
    rw [e1]
    apply le_antisymm
    · rw [AuxNs1632.iff_of_derivation_prime_lem_2 S d hm0 h_step_17158, hconst _ aux_sym_1068, hconst _ hκ', hnorm]
    · rw [AuxNs1632.iff_of_derivation_prime_lem_2 S d h_step_17158 hm0, hconst _ aux_sym_1068, hconst _ hκ', hnorm]
end h_step_47628

end AuxNs3877

end aux_sym_5167.AuxNs899
