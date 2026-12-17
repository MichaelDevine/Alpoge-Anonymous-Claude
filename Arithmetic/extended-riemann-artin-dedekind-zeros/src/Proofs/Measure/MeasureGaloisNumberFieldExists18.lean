module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldExists6
public import Proofs.Measure.MeasureGaloisNumberField8
public import Proofs.Measure.MeasureGaloisNumberField95
public import Proofs.Measure.MeasureGaloisNumberField205
public import Proofs.Measure.MeasureGaloisNumberFieldLe303

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_exists_lem : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      aux_sym_7723 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.aux_sym_3555 a q X) :=
  aux_sym_10207.AuxNs1799.sqrt_exists_lem

theorem log_nnreal_le_lem_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → aux_sym_4209 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, aux_sym_1797 → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, AuxNs2909 (X i)) → (∀ j, AuxNs2909 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.AuxNs458 ((aux_sym_4518 Finset.univ fun i => s i • E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ⊞₂
        aux_sym_4518 Finset.univ fun j => t j • aux_sym_9505 E.w.W (Y j)) :=
  aux_sym_10207.AuxNs1799.log_nnreal_le_lem_2

theorem dist_finset_le_lem_15 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X →
      dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  aux_sym_10207.AuxNs1799.dist_finset_le_lem_15

theorem dist_card_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      E.auxDef_4480 X → ∀ n : E.S.X, E.S.aux_sym_10069 n = 0 → dist n AuxNs423.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.finsetDef_88 a q X) n :=
  aux_sym_10207.AuxNs1799.dist_card_eq_zero_lem

theorem aux_sym_314 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) {Γ : Type} [Fintype Γ] (T' : aux_sym_1797 → Γ)
      (z v : E.w.W.M.F), E.AuxNs2627 m a q → AuxNs2909 (fun ω => (X ω, T' ω)) → aux_sym_34 T' z → aux_sym_34 T' v → E.AuxNs458 z →
      E.AuxNs458 v → aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X ⊞₂ z)) (E.S.aux_sym_27 v) ≤ aux_sym_6129 (E.S.aux_sym_27 z) (E.S.aux_sym_27 v) + (E.Z ^ k)⁻¹ :=
  aux_sym_10207.AuxNs1799.aux_sym_314

theorem sqrt_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) {Γ : Type} [Fintype Γ] (T' : aux_sym_1797 → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.AuxNs2627 m a q → AuxNs2909 (fun ω => (X ω, T' ω)) → aux_sym_34 T' z → aux_sym_34 T' v →
      z.aux_sym_181 = 0 → aux_sym_2804 z ≤ E.Z ^ κ → aux_sym_7723 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X ⊞₂ z)) v ≤ aux_sym_6129 (E.S.aux_sym_27 z) v + aux_sym_2804 v * (E.Z ^ k)⁻¹ :=
  aux_sym_10207.AuxNs1799.sqrt_eq_zero_lem

theorem dist_card_le_lem_8 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → aux_sym_4209 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i))
      (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m (a i) (q' i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → E.auxDef_4480 X → E.auxDef_4480 X' →
      (∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (X i) o ≠ E.aux_sym_81 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  aux_sym_10207.AuxNs1799.dist_card_le_lem_8

theorem AuxNs2658.mono {E : AuxNs3964 L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : aux_sym_4209 L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.AuxNs2658 m r δ a) : E.AuxNs2658 m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have aux_sym_8036 : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.aux_sym_7409
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := aux_sym_8036
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.aux_sym_9979 P hP
    linarith [(E.sc.aux_sym_7862 P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_step_51285 : ∀ q, E.AuxNs421 m' r' q → E.AuxNs421 m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797),
      E.aux_sym_81 r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.aux_sym_81 r' X o j) := by
    intro q X o
    funext j
    simp [AuxNs3964.aux_sym_81, zmodDef_268]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (h_step_51285 q hq) (h_step_51285 q' hq') hX hX' (le_trans ?_ hpr)
  unfold aux_sym_297
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end aux_sym_10207.AuxNs3964

end
