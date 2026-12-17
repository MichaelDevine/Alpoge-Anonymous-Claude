import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def AuxNs232 (U : aux_sym_2191 X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → AuxStruct22 (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.aux_decl_379 ((k : ℝ) • Λ),
    (∀ x ∈ U.aux_sym_124 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.auxDef_2247 σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma eq_zero_of_complex_lem_148 {U : aux_sym_2191 X (n + 1)} {σ : X → ℂ} {ξ : AuxStruct22 (n + 1)} {m : ℕ}
    (h : U.auxDef_2247 σ ξ m) (hm : 0 < m) : ∀ x ∈ U.aux_sym_124 ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma of_mvpoly_complex_lem_75 {U : aux_sym_2191 X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → AuxStruct22 (n + 1)}
    (hξ : AuxNs232 U Λ μ ξ) {η : AuxStruct22 (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.aux_decl_379 ((k : ℝ) • Λ)) (aux_sym_8036 : ∀ x ∈ U.aux_sym_124 η, σ x ≠ 0)
    (h_step_17180 : ∀ j, U.auxDef_2247 σ (ξ j) (k * μ)) :
    AuxNs232 U Λ μ (Fin.snoc ξ η : Fin (r + 1) → AuxStruct22 (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, aux_sym_8036, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using h_step_17180 j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', h_step_50782⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using h_step_50782 j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem aux_lem_31980 : auxDef_13388 := by
  intro l _ h_step_55255 n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have h_step_16355 := l.aux_sym_8886 (n + 1) X U hU.1
  have h_step_30536 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have aux_sym_8921 : 0 < U.aux_sym_377 := by
    rw [← h_step_16355.2.1 _ h_step_30536]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have h_step_23817 : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.aux_sym_124 ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [h_step_16355.2.1 ξ hξ]; exact aux_sym_8921.ne')
  have h_step_54498 : ∀ r (ξ : Fin r → AuxStruct22 (n + 1)), AuxNs232 U Λ μ ξ →
      r ≤ ⌈U.aux_sym_10069 (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := h_step_55255 n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.aux_sym_377 * μ ^ (n + 1) := by
      have : 1 ≤ U.aux_sym_377 * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero aux_sym_8921.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.aux_sym_10069 (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.aux_sym_377 * μ ^ (n + 1)) := by gcongr
        _ = r * U.aux_sym_377 * μ ^ (n + 1) := by ring
        _ ≤ U.aux_sym_10069 (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.aux_sym_10069 (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → AuxStruct22 (n + 1), AuxNs232 U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have h_step_43592 : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => h_step_54498 r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ h_step_43592
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, h_step_55255 n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, aux_sym_6589⟩ := hξ j
      obtain ⟨x, hx⟩ := h_step_23817 _ hΔ
      exact hσ x hx (eq_zero_of_complex_lem_148 (aux_sym_6589 i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra aux_sym_8036
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ h_step_17180
    by_contra h_step_41279
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply h_step_41279
      funext x
      by_cases hx : x ∈ U.Ω
      · exact aux_sym_3246 x hx
      · exact hσ.2.1 x hx
    have h_step_30039 := (h_step_16355.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : AuxStruct22 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have h_step_37865 := (hO.measure_pos volume ⟨U.p x₀, h_step_30536⟩).ne'
    obtain ⟨η, h_step_16440, h_step_569⟩ : ({η : AuxStruct22 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null h_step_30039])
    have aux_sym_9549 := of_mvpoly_complex_lem_75 hξ h_step_16440 hk hσ (fun x hx h0 => h_step_569 ⟨x, ⟨hx.1, h0⟩, hx.2⟩) h_step_17180
    have := le_csSup h_step_43592 ⟨_, aux_sym_9549⟩
    omega

end aux_sym_5167.aux_sym_7962.aux_sym_116
