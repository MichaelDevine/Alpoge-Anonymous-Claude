module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField88

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_of_nnreal_lem_45 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : aux_sym_4209 L} (hc : 1 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (hXZ : AuxNs2909 (aux_sym_352 X Z)) (hX' : AuxNs2909 X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (aux_sym_10975 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (aux_sym_6518 : Δ → 𝓞 L)
    (h : aux_sym_297 (fun o => w.algHomDef_175 1 X' o ≠ ε * w.algHomDef_175 1 X o + aux_sym_6518 (Z o)) ≤ sc.τ / 8) :
    dist (R.aux_sym_3555 a q' X' ⊞₂ s • aux_sym_9505 w.W Z) (R.aux_sym_3555 a q X ⊞₂ s • aux_sym_9505 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, h_step_41219⟩ := aux_sym_3104.1 hXZ
  have aux_sym_5944 : Loc Z := h_step_41219.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, h_step_49311, aux_sym_10160⟩, -, h_step_23016⟩ := id ha
  have hn : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have h_step_14040 : w.aux_sym_9065 ≤ (AuxStruct286.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans aux_sym_10160
  have aux_sym_7472 : w.AuxStruct101 (AuxStruct286.depth sc m).ω := h_step_49311.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.aux_sym_5686]
  have hx' := R.fld_2934 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.fld_2934 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := AuxNs4660.dist_le_of_alg_hom_zmod_lem_3 w h_step_14040 aux_sym_7472
    (fun i => by rw [hn]; simpa using (h_step_23016 i.2).1) hs (fun i μ => by simpa using aux_sym_10975 i.2 0 μ) hx' hx aux_sym_5944 hH
    (fun _ => ε) (fun _ => hε) (fun _ => aux_sym_6518) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
      obtain ⟨hb, h_step_8840⟩ := AuxNs4660.card_le_lem_414 w hc ha hq hP
      have h_step_46695 : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q := by rw [hn]; exact h_step_8840
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, h_step_35869, h_step_28384⟩ := aux_sym_9833.Field.AuxNs305.AuxNs4125.alg_hom_zmod_exists_lem_3 w hSp _ h_step_46695 hX aux_sym_5944 h_step_41219
      exact ⟨E₀, ⟨h_step_35869.1, fun α σ => (h_step_35869.2 α σ).trans hb'⟩, h_step_28384⟩)
  simp only [Finset.univ_unique, aux_eq_lem_1467, one_smul] at key
  exact key

theorem dist_le_lem_210 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q} {X' : aux_sym_1797 → aux_sym_8728 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : aux_sym_1797 → Δ} (hXZ : AuxNs2909 (aux_sym_352 X Z)) (hX' : AuxNs2909 X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (aux_sym_6518 : Δ → 𝓞 L)
    (h : aux_sym_297 (fun o => w.algHomDef_175 1 X' o ≠ ε * w.algHomDef_175 1 X o + aux_sym_6518 (Z o)) ≤ sc.τ / 8) :
    dist (R.aux_sym_3555 a q' X' ⊞₂ aux_sym_9505 w.W Z) (R.aux_sym_3555 a q X ⊞₂ aux_sym_9505 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, h_step_23016⟩ := id ha
  have key := dist_le_of_nnreal_lem_45 R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (h_step_23016 τ).2.2 k μ) le_rfl
    ε hε aux_sym_6518 h
  simpa only [one_smul] using key

theorem dist_le_of_nnreal_lem_64 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q} {X' : aux_sym_1797 → aux_sym_8728 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : aux_sym_1797 → Δ} (hXZ : AuxNs2909 (aux_sym_352 X Z)) (hX' : AuxNs2909 X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (aux_sym_10975 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (aux_sym_6518 : Δ → 𝓞 L)
    (h : aux_sym_297 (fun o => w.algHomDef_175 1 X' o ≠ ε * w.algHomDef_175 1 X o + aux_sym_6518 (Z o)) ≤ sc.τ / 8) :
    dist (R.aux_sym_3555 a q' X' ⊞₂ s • aux_sym_9505 w.W Z) (R.aux_sym_3555 a q X ⊞₂ s • aux_sym_9505 w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := dist_le_of_nnreal_lem_45 R hc ha hq hq' hXZ hX' hH aux_sym_10975 hs ε hε aux_sym_6518 h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.aux_sym_1729.le (sq_nonneg _)
  linarith

theorem dist_finset_le_of_card_lem_3 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → aux_sym_4209 L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, AuxNs5212 w sc c B m (a i))
    (hq : ∀ i, aux_sym_7570 w sc m (q i)) (hq' : ∀ i, aux_sym_7570 w sc m (q' i)) {X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)}
    {X' : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (hXZ : AuxNs2909 (aux_sym_352 (fun o i => X i o) Z)) (hX' : ∀ i, AuxNs2909 (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (aux_sym_6518 : ν → Δ → 𝓞 L)
    (h : ∀ i, aux_sym_297 (fun o => w.algHomDef_175 1 (X' i) o ≠ ε i * w.algHomDef_175 1 (X i) o + aux_sym_6518 i (Z o)) ≤ sc.τ / 8) :
    dist ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q' i) (X' i)) ⊞₂ aux_sym_9505 w.W Z)
      ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i)) ⊞₂ aux_sym_9505 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_step_22776, -, h_step_41219⟩ := aux_sym_3104.1 hXZ
  have aux_sym_5944 : Loc Z := h_step_41219.2.1
  have hX : ∀ i, AuxNs2909 (X i) := (aux_iff_lem_1763.1 h_step_22776).1
  rcases isEmpty_or_nonempty ν with h_step_12390 | ⟨⟨i₀⟩⟩
  · have hb : (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q' i) (X' i)) =
        aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i) := aux_eq_lem_11186 fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.aux_sym_1729.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, h_step_49311, aux_sym_10160⟩, -, -⟩ := id (ha i₀)
  have hn : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have h_step_14040 : w.aux_sym_9065 ≤ (AuxStruct286.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans aux_sym_10160
  have aux_sym_7472 : w.AuxStruct101 (AuxStruct286.depth sc m).ω := h_step_49311.2.1
  have hx' := R.fld_2934 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.fld_2934 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := AuxNs4660.dist_le_of_alg_hom_zmod_lem_3 w h_step_14040 aux_sym_7472 (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, h_step_23016⟩ := id (ha i.1)
      rw [hn]; simpa using (h_step_23016 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, h_step_23016⟩ := id (ha i.1)
      simpa using (h_step_23016 i.2).2.2 0 μ) hx' hx aux_sym_5944 hH ε hε aux_sym_6518 h
    (fun P hP => by
      have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
      have h_step_46695 : ∀ α, (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (AuxNs4660.card_le_lem_414 w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (AuxNs4660.card_le_lem_414 w hc (ha α) (hq α) hP).1
      exact AuxNs4660.alg_hom_zmod_exists_of_card_lem w hSp _ h_step_46695 h_step_22776 aux_sym_5944 h_step_41219 hb')
  simp only [one_smul] at key
  exact key

end aux_sym_10207.AuxNs205
