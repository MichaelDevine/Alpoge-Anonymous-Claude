import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5810

theorem aux_sym_302 (l : AuxNs263) (sc : auxDef_3614) (pc : auxDef_9984) {X : Type} [TopologicalSpace X]
    (C : aux_sym_2191 X 1) (B : X → ℝ) (m : ℕ) (hC : C.mvpolyEvalDef_9) (hB : C.AuxNs670 B) (hm : 1 ≤ m) :
    dim (C.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.aux_decl_76 (B + (m : ℝ) • C.α)) + C.aux_sym_377 := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, aux_sym_4153, aux_sym_2090⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a aux_sym_2090
  rw [aux_sym_4153, pc X _ _ hs, hd]

theorem sum_lem_2 {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - complexOptionDef_10 (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, complexOptionDef_10 (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - complexOptionDef_10 (β i) (e i)) + e i - 1 =
      2 * a i - complexOptionDef_10 (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [complexOptionDef_10] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end AuxNs5810

theorem AuxNs5810 : auxDef_13005 := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, h_step_1219, -, -, h_step_6903⟩ := l.aux_sym_11016 1 X C hC
  obtain ⟨-, -, h_step_26621, -, aux_sym_8921, hsum, -⟩ := l.fld_1389 X C k β e σ r hC hE
  have hInt : C.AuxNs179 B := ⟨B, 0, hB, h_step_1219, by simp⟩
  choose a ha using fun i => h_step_26621 B i hInt
  have hcont : ContinuousOn B C.Ω := (h_step_6903 B (Submodule.subset_span hB)).1
  have h_step_22057 : C.aux_sym_327 B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (aux_sym_8921 B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.aux_sym_377 := hsum none (by simp)
  have h_step_52092 := (om X C k β e σ r B hC hE hcont).2 a
  have h_step_37040 := lc X C k β e σ r (fun i => a i - complexOptionDef_10 (β i) (e i)) hC hE
  have aux_sym_398 : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.aux_decl_76 (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.aux_sym_377 - 2 * ∑ i, a i + ∑ i, complexOptionDef_10 (β i) (e i) := by
    filter_upwards [h_step_37040] with M hM
    rw [h_step_52092 M ha, hM, AuxNs5810.sum_lem_2]
    have : (∑ i with β i = none, (e i : ℤ)) = C.aux_sym_377 := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.aux_decl_76 (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.aux_sym_377 with hg
  have aux_sym_5024 : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [AuxNs5810.aux_sym_302 l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, h_step_24035⟩ := (aux_sym_398.and (eventually_ge_atTop m)).exists
  have h_step_56129 : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h_step_24035
    exact aux_sym_5024 j
  have aux_sym_5944 : 2 * (dim (C.aux_decl_76 (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.aux_sym_377 - 2 * ∑ i, a i + ∑ i, complexOptionDef_10 (β i) (e i) := by
    simp only [hg] at h_step_56129
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) aux_sym_5944
  push_cast at hR
  rw [h_step_22057]
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs20
