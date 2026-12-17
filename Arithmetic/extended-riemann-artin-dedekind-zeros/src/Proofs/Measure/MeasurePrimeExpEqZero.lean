module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasurableMeasurePrimeLe7
public import Proofs.Measure.MeasureExpLogLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

theorem aux_eq_zero_lem_978 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : aux_sym_2427} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ AuxNs259.auxDef_13334 r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_step_39101 : ¬ j < r := by omega
    unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
    split_ifs <;> simp_all

theorem aux_eq_zero_lem_2113 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : aux_sym_2427}
    (hT : ∀ j k, ¬ AuxNs259.expDef_75 η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.aux_sym_3831 h η j μ = 0 := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem nnreal_eq_zero_lem_20 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_51540 α j k : ℝ) ≤ r * ((h_step_51540 α j k : ℝ) - h_step_51540 α (j + 1) k)) →
    (∀ α j k, h_step_51540 α j k ≤ AuxNs259.auxDef_13334 r η k₀ α.2 j k) → (∀ α j k, ¬ AuxNs259.expDef_75 η k → h_step_51540 α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : NnrealStruct2 (P : ℕ) sc.n, (L.a : ℝ) = aux_sym_9400 h ∧
      L.b = (h_step_51540 α).aux_sym_3831 h η ∧ L.c = aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η ∧
      ∀ j μ, μ ∉ auxDef_1974 (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := exp_log_le_lem_7
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc h_step_51540 hN hR hst hle hb P hP α
  obtain ⟨h_step_39489, h_step_30796⟩ := aux_eq_zero_lem_978 hN.fld_2639 (hle α)
  obtain ⟨_, hp2, h2, h_step_41930, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.fld_2681
  have aux_sym_6142 : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.fld_2185) hη.le
  have aux_sym_4200 : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr aux_sym_6142)
  obtain ⟨L, ha, -, -, hbL, aux_sym_10160⟩ := nnreal_eq_of_prime_lem_2 hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => h_step_41930 μ (by linarith) (by linarith)) (hst α) h_step_39489 h_step_30796 (hb α)
  refine ⟨L, ha, hbL, aux_sym_10160, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [auxDef_1974, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold aux_sym_9400 at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact aux_eq_zero_lem_2113 hh hη (hb α) hμ' j
  · rw [aux_sym_10160]
    exact aux_eq_zero_lem_2113 hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end aux_sym_10207.AuxNs200.AuxNs1915
