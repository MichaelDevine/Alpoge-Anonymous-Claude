module
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Topology.FilterContinuousDistMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686)

theorem dist_eq_lem_113 {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [MetricSpace Y] [aux_sym_10020 Y] {x x' : X} {y y' : Y}
    (h : aux_sym_6129 y y' = aux_sym_6129 x x') (h1 : aux_sym_2804 y = aux_sym_2804 x) (h2 : aux_sym_2804 y' = aux_sym_2804 x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold aux_sym_6129 at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem AuxNs1686.eq_of_zmod_nnreal_lem_85 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (hb : AuxNs5949 n b) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6129 (w.aux_decl_194 P n a E) (w.aux_decl_194 P n b E) = Cone.aux_decl_156 P n a b := by
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos h7, dif_pos h7, ((w.core P).aux_eq_lem_14581 _ _).1]
  exact Cone.aux_eq_lem_13245 (w.sys P h7) ha hb hE

theorem eq_of_nnreal_lem_97 {p : ℕ} (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : aux_sym_23 p γ = γ := by
  funext μ
  unfold aux_sym_23
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂measureEnnrealDef p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold measureEnnrealDef
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem eq_of_prime_nnreal_lem_7 {p : ℕ} [Fact p.Prime] (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.aux_decl_156 p n a b = integralNnrealFinsetDef n a b := by
  unfold Cone.aux_decl_156 integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_of_nnreal_lem_97 hW hlo (ha m), eq_of_nnreal_lem_97 hW hlo (hb m)]
  unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef
  refine integral_eq_of_prime_lem_2 fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem AuxNs1686.le_of_zmod_nnreal_lem_42 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    0 ≤ aux_sym_6129 (w.aux_decl_194 P n a E) (aux_sym_9505 (w.A.res P) Z) := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h
  · rw [← (w.core P).aux_eq_lem_12468 aux_sym_5944, ((w.core P).aux_eq_lem_14581 _ _).1]
    exact aux_sym_9833.Cone.aux_lem_3482 (w.sys P h) ha hE ((aux_sym_9660 aux_sym_5944).aux_lem_32935 aux_sym_5944)
  · simp

theorem AuxNs1686.le_of_zmod_nnreal_lem_29 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (aux_sym_8090 : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Γ : Type}
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) :
    integralNnrealFinsetDef n b a ≤ aux_sym_6129 (w.aux_decl_194 P n b E) (w.aux_decl_194 P n a E ⊞₂ aux_sym_9505 (w.A.res P) Z) := by
  have h1 := AuxNs3948.aux_lem_27896 (w.aux_decl_194 P n b E) (w.aux_decl_194 P n a E) (aux_sym_9505 (w.A.res P) Z)
  have h2 := w.le_of_zmod_nnreal_lem_42 P hb hE aux_sym_5944
  have h3 : aux_sym_6129 (w.aux_decl_194 P n b E) (w.aux_decl_194 P n a E) = integralNnrealFinsetDef n b a := by
    rw [w.eq_of_zmod_nnreal_lem_85 P h7 hb ha hE, eq_of_prime_nnreal_lem_7 w.aux_sym_545 hlo aux_sym_8090 hsa]
  linarith

theorem AuxNs1686.dist_le_of_zmod_nnreal_lem (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : AuxNs5949 n a) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (h_step_26938 : Indep E Z)
    (h_step_42058 : AuxNs2909 E') (h_step_13631 : AuxNs2909 fun ω => E ω + κ (Z ω)) :
    dist (w.aux_decl_194 P n a E ⊞₂ aux_sym_9505 (w.A.res P) Z) (w.aux_decl_194 P n a E' ⊞₂ aux_sym_9505 (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.eq_of_zmod_nnreal_lem_49 (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => aux_sym_4153 0 μ) hE h_step_26938
  simp only [one_smul] at hs
  have hm := Cone.dist_le_of_zmod_nnreal_lem_13 (w.sys P h7) ha (ϱ := 1) (fun μ _ => aux_sym_4153 0 μ) h_step_13631 h_step_42058
  simp only [NNReal.coe_one, mul_one] at hm
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos h7, dif_pos h7, ← (w.core P).aux_eq_lem_12468 aux_sym_5944, ← (w.core P).aux_eq_lem_1073, ← (w.core P).aux_eq_lem_1073, ← hs]
  have hd : dist ((w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ aux_sym_9505 (w.core P).W' Z))
      ((w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) n a E' ⊞₂ aux_sym_9505 (w.core P).W' Z)) =
      dist (zmodPrimeNnrealDef_6 (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ aux_sym_9505 (w.core P).W' Z)
        (zmodPrimeNnrealDef_6 (w.sys P h7) n a E' ⊞₂ aux_sym_9505 (w.core P).W' Z) :=
    dist_eq_lem_113 ((w.core P).aux_eq_lem_14581 _ _).1 ((w.core P).aux_eq_lem_14581 _ 0).2 ((w.core P).aux_eq_lem_14581 _ 0).2
  rw [hd]
  calc _ ≤ dist (zmodPrimeNnrealDef_6 (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (zmodPrimeNnrealDef_6 (w.sys P h7) n a E') +
        dist (aux_sym_9505 (w.core P).W' Z) (aux_sym_9505 (w.core P).W' Z) := AuxNs3948.dist_lem_19 _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end aux_sym_9833
