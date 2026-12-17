import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasureZmodPrime117
import Proofs.ZMod.AlgHomZmodPrime3
import Proofs.Measure.MeasureZmodPrime131

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.aux_sym_5838 aux_sym_4249.aux_sym_1256.AuxNs4037 aux_sym_10020

theorem aux_lem_7234 : zmodPrimeDistDef := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_step_22304 : ((L.G j).up (j + 1)).up n = (L.G j).up n := aux_lem_7278 j.le_succ hj' _
  have shift : AuxNs2008 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n)) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) := by
    refine AuxNs2008.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_step_22304]
    exact aux_eq_lem_6288 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n)) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) E₁ E₂
      (aux_sym_118 p t) = x t := fun t => (shift.eq_of_zmod_lem_144 hE t).trans (hx t).symm
  have aux_sym_5807 : aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G (j + 1)).up n)) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up n)) E₁ E₂ =
      aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) (L.G (j + 1))) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up (j + 1)))
        (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) := by
    rw [← eq_of_zmod_lem_239 hj', ← h_step_22304]
  have u := aux_lem_10117 hj' hj' hE
  have low : auxDef_10189 (aux_sym_352 (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂)) (aux_sym_352 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (aux_sym_27 p (j + 1) a.1, aux_sym_27 p (j + 1) a.2)) e
  have ext := (aux_injective_lem_112 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (aux_sym_2232 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [eq_of_zmod_lem_11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      eq_of_zmod_lem_11 fun v => label (c v), eq_of_zmod_lem_11 ext, aux_sym_5807]
    refine hq.of_zmod_lem_119 h hG u _ (hi.mono low fun _ _ e => e) _ (fun v aux_sym_6589 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, aux_sym_118 p (c i) = v := by simpa [aux_decl_114] using aux_sym_6589
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (aux_sym_197 η) ≤ ((aux_decl_114 p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.aux_sym_5122.2.2
      have aux_sym_755 := h.aux_sym_2271
      have aux_sym_3657 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_eq_lem_126 hc, NNReal.coe_one, mul_one]
      linarith
    have aux_sym_4646 := (hG'.nnreal_of_exp_card_lem h hG u (aux_decl_114 p c) le_rfl hk' (aux_sym_118 p s)).2.1
    have aux_sym_1626 : (fun v => (lo η l).toNNReal • aux_sym_5829 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) v) =
        aux_sym_5829 (aux_sym_6687.mul (aux_sym_2232 η l) (L.G (j + 1))) (aux_sym_6687.mul (aux_sym_2232 η l) ((L.G j).up (j + 1)))
          (aux_sym_27 p (j + 1) ∘ E₁) (aux_sym_27 p (j + 1) ∘ E₂) := funext fun v => by
      simp only [aux_sym_5829, tsub_self, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680, one_smul, aux_sym_7451, aux_sym_2232]
    rw [eq_of_zmod_lem_11 fun v => label (c v), ← label s, aux_sym_5807, ← aux_sym_1626]
    rw [card_eq_lem_126 hc] at aux_sym_4646
    exact aux_sym_4646

end aux_sym_5167.E.AuxNs6906
