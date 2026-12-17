import Proofs.Measure.MeasureMvpolySubmoduleEq2
import Proofs.Measure.MeasureMvpolySubmoduleLe3

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs3003

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem aux_subset_lem_19 (aux_sym_9440 : AuxNs1467) (hU : U.mvpolyEvalDef_9) (φ : X → ℝ) : U.aux_decl_379 φ ⊆ U.aux_decl_76 (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (aux_sym_9440 n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold aux_sym_2191.aux_sym_127
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have aux_sym_9176 : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul aux_sym_9176]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem mvpoly_eval_le_lem_6 (aux_sym_1403 : mvpolyPolyComplexDef_9) (aux_sym_9569 : mvpolyEvalDef_2) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.aux_decl_76 (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.aux_decl_379 (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := mvpoly_eval_le_lem aux_sym_1403 hU hφ
  obtain ⟨e, c, aux_sym_7728⟩ := aux_sym_9569 n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (aux_sym_7728 (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem aux_le_lem_10359 (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end AuxNs3003

theorem aux_lem_13896 : auxDef_8753 := by
  intro sh aux_sym_9440 aux_sym_1403 be aux_sym_9569 aux_sym_641 n X _ U hU
  have hα := AuxNs3003.submodule_complex_le_lem_4 sh aux_sym_9440 be aux_sym_641 hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := AuxNs3003.mvpoly_eval_le_lem_6 aux_sym_1403 aux_sym_9569 hU hφ
  obtain ⟨a', b', hbdd⟩ := AuxNs3003.mvpoly_eval_le_lem aux_sym_1403 hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have h_step_7799 := fun f (hf : f ∈ U.aux_decl_76 φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have h_step_20585 := fun f (hf : f ∈ U.aux_decl_379 φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(AuxNs3003.submodule_complex_le_lem (hΔ _) (fun f hf => hf.2.1) h_step_7799 (hα _).1).1,
    (AuxNs3003.submodule_complex_le_lem (hΔ _) (fun f hf => hf.2.1) h_step_20585 (hα _).1).1, ?_,
    AuxNs3003.aux_subset_lem_19 aux_sym_9440 hU φ, U.aux_sym_377 * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact AuxNs3003.of_mvpoly_complex_lem_86 hf.1 (h_step_7799 f hf)
    · exact AuxNs3003.of_mvpoly_complex_lem_86 hf.1 (h_step_20585 f hf)
  · have h := (AuxNs3003.submodule_complex_le_lem (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.aux_decl_76 (s • φ)) : ℝ) ≤ U.aux_sym_377 * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.aux_sym_377 * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (AuxNs3003.aux_le_lem_10359 b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end aux_sym_5167.aux_sym_7962.AuxNs362
