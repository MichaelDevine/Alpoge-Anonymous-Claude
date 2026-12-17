module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldExists6
public import Proofs.Measure.MeasureGaloisNumberFieldLe74
public import Proofs.Measure.MeasureGaloisNumberField234
import Proofs.Measure.MeasureIntegralEventually2
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1799
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_15072 {w : AuxNs305.AuxNs1686 L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : aux_sym_7723 w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : aux_sym_7723 w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', aux_sym_740.mono hz' hρ, hd.trans ho⟩

private theorem card_of_finset_lem_5 {w : AuxNs305.AuxNs1686 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, aux_sym_7723 w.toExt ρ o (u i)) : aux_sym_7723 w.toExt (s.card * ρ) (s.card * o) (aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, aux_sym_7723 w.toExt ρ o (u i)) →
      aux_sym_7723 w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, AuxNs6519.aux_lem_21286 (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact AuxNs205.aux_lem_33418 hx hr
  unfold aux_sym_4518
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem of_finset_lem_230 {w : AuxNs305.AuxNs1686 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).aux_sym_181 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold aux_sym_4518
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem dist_le_lem_234 {w : AuxNs305.AuxNs1686 L} (x y : w.W.M.F) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  have h0 : ∀ z : w.W.M.F, aux_sym_2804 z = dist 0 z := fun z => by rw [← dist_eq_lem_127 (0 : w.W.M.F) z, aux_sym_3680]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem log_nnreal_le_lem_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → aux_sym_4209 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, aux_sym_1797 → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, AuxNs2909 (X i)) → (∀ j, AuxNs2909 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.AuxNs458 ((aux_sym_4518 Finset.univ fun i => s i • E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ⊞₂
        aux_sym_4518 Finset.univ fun j => t j • aux_sym_9505 E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := sqrt_exists_lem (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := zero_le_one.trans aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have aux_sym_5406 : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ aux_sym_1266 (hk.trans (le_max_right _ _))).trans hZT
  have h_step_44833 : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.aux_sym_5516 4
      _ ≤ E.sc.T := aux_sym_5406 4 (by omega)
  have h_step_10123 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.aux_sym_5516]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := aux_sym_5406 _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have h_step_51894 : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_step_6837 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_step_1054 κ) h_step_6837 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact aux_sym_5406 _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt aux_sym_9572
  have h_step_39874 : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt aux_sym_4786.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      aux_sym_7723 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.aux_sym_3555 (a i) (q i) (X i)) :=
    fun i _ => AuxNs205.of_nnreal_lem_216 (hs i) (hc₀ E h_step_35869 m (q i) (a i) (X i) (hF i) (hX i))
  have aux_sym_2202 : ∀ j ∈ (Finset.univ : Finset μ),
      aux_sym_7723 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • aux_sym_9505 E.w.W (Y j)) := by
    intro j _
    refine AuxNs205.of_nnreal_lem_216 (ht j) (MeasureGaloisNs121.sqrt_lem_6 E.w (hY j).1 h_step_44833 ?_)
    rw [(hY j).H]
    exact (hΓ j).trans h_step_51894
  have h_step_4125 := AuxNs205.aux_lem_33418 (card_of_finset_lem_5 _ _ hrd) (card_of_finset_lem_5 _ _ aux_sym_2202)
  rw [Finset.card_univ, Finset.card_univ] at h_step_4125
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have h_step_38920 : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h_step_38920 (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)).trans (by linarith)
  unfold AuxNs3964.AuxNs458 aux_sym_270
  refine ⟨⟨?_, ?_⟩, aux_lem_15072 h_step_4125 (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.aux_sym_3555 (a i) (q i) (X i)).aux_sym_181 = 0 := by
      intro i _
      have hmem : (E.ℛ.aux_sym_3555 (a i) (q i) (X i), E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ∈ auxDef_2511 E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.aux_sym_3555 (a i) (q i) (X i)).aux_sym_181 = 0 := (E.indep.size _ _ hmem).1.1
      rw [aux_sym_6440.aux_sym_1080, h0, mul_zero]
    have aux_sym_3668 : ∀ j ∈ (Finset.univ : Finset μ), (t j • aux_sym_9505 E.w.W (Y j)).aux_sym_181 = 0 := by
      intro j _
      have h0 : (aux_sym_9505 E.w.W (Y j)).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 (hY j).1)).1
      rw [aux_sym_6440.aux_sym_1080, h0, mul_zero]
    rw [aux_sym_6440.aux_eq_lem_2289, of_finset_lem_230 _ _ hm1, of_finset_lem_230 _ _ aux_sym_3668, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := h_step_4125
    have h_step_42243 : aux_sym_4249.aux_sym_127 (E.w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact E.w.W.mass
    have h_step_22983 := AuxNs6519.aux_le_lem_1753 h_step_42243 (by positivity) hz'
    refine (dist_le_lem_234 _ z').trans ?_
    linarith

end aux_sym_10207.AuxNs1799

end
