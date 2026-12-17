module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasurableMeasureIntegral124

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.of_nnreal_lem_367 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (hb : AuxNs5949 n b) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6129 (w.aux_decl_194 P n a E) (w.aux_decl_194 P n b E) = Cone.aux_decl_156 P n a b := by
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos h7, dif_pos h7, ((w.core P).aux_eq_lem_14581 _ _).1]
  exact Cone.aux_eq_lem_13245 (w.sys P h7) ha hb hE

theorem eq_of_nnreal_lem_394 {p : ℕ} (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : aux_sym_23 p γ = γ := by
  funext μ
  unfold aux_sym_23
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂measureEnnrealDef p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold measureEnnrealDef
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem AuxNs1686.AuxNs3805.zmod_exists_of_nnreal_lem_2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 (sc.τ / 10) E (aux_sym_1850 X) := by
  obtain ⟨E, hE⟩ := aux_lem_4050 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_5406 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem AuxStruct286.aux_lt_lem_115 (sc : AuxStruct286) : sc.e < 1 :=
  sc.aux_sym_2272.trans_lt (by rw [div_lt_one (by linarith [sc.aux_sym_5686])]; linarith [sc.aux_sym_5686])

theorem aux_le_lem_8014 {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (h_step_14040 : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have h_step_53037 : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have h_step_55359 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem AuxStruct286.aux_le_lem_4608 (sc : AuxStruct286) : sc.e ≤ 1 / 100 :=
  sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by norm_num) sc.aux_sym_5686)

theorem AuxNs2068.of_zmod_lem_13 {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : aux_sym_1797 → ZMod m} {V V' : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V)
    (h' : aux_sym_297 (fun ω => V ω ≠ V' ω) ≤ τ') : AuxNs2068 (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ aux_sym_4713 m V' ω} ⊆ {ω | E ω ≠ aux_sym_4713 m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [aux_sym_4713, hc.2])
  have h2 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V' ω) ≤ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V ω) + aux_sym_297 (fun ω => V ω ≠ V' ω) := by
    unfold aux_sym_297
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem AuxStruct286.aux_le_lem_9606 (sc : AuxStruct286) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.aux_sym_1729
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith
  have h_step_24673 := sc.ω.fld_258
  have he1 := sc.aux_le_lem_4608
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_step_5696 : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_2030 : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.fld_1990
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have h_step_48463 : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_step_44847 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_step_44847, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem AuxNs1686.dist_le_lem_295 (sc : AuxStruct286) {x x' : w.A.M.F} (hx : w.aux_sym_49 x sc.G sc.G sc.e)
    (hx' : w.aux_sym_49 x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.AuxNs6603 ε fun P => dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have hG : 100 ≤ sc.G := sc.aux_sym_5686.trans sc.aux_sym_10381
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_sqrt_le_lem_4 hx hx' he hS hS hK0 sc.ω h (by linarith [sc.aux_le_lem_9606])
  have h_step_21241 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_step_21241] at key
  linarith

theorem aux_le_lem_5937 {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have h_step_55359 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end aux_sym_9833
