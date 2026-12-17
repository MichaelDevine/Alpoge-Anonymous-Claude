module

public import Proofs.Measure.MeasurableMeasureIntegrable20
public import Proofs.Measure.MeasureZmodPrime36
import Proofs.Measure.MeasureZmodPrime44
import Proofs.Scheme.MeasurableMeasureIntegral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112
structure AuxNs1858 (X : AuxNs112 a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → AuxNs112 a
  aux_sym_8809 : ∀ l ∈ Λ, AuxNs6722 (l • X) (P l)
  base : ∀ l ∈ Λ, AuxNs415 X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, AuxNs415 (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l → Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem AuxNs1858.aux_lem_8555 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (P : AuxNs1858 X) {l₀ : ℝ≥0}
    (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (AuxNs4545.AuxNs451 X (P.P l₀) l₀ {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  classical
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (l₀ : ℝ) < p * l₀ := by exact_mod_cast lt_mul_of_one_lt_left hpos hp
  let Q : ℝ → AuxNs112 a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have h_step_49023 : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}, (t ≤ l₀ ∧ Q t = P.P l₀) ∨
      (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      ∃ l ∈ P.Λ, t = l ∧ l₀ < l ∧ l < p * l₀ ∧ Q t = P.P l := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, ite_eq_left h₁⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, (ite_eq_right h₁).trans (ite_eq_left h₂)⟩)
    obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans (not_le.1 h₁).le⟩, rfl⟩
    refine .inr (.inr ⟨l, by simpa [h₁, h₂] using ht, rfl, by exact_mod_cast not_le.1 h₁,
      by exact_mod_cast not_le.1 h₂, ?_⟩)
    simp only [Q, h₁, h₂, ite_false, Real.toNNReal_coe]
  have aux_sym_5078 : ∀ {W}, (∀ l ∈ P.Λ, AuxNs415 (P.P l) W) → ∀ t ∈ _, AuxNs415 (Q t) W := fun h t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := h_step_49023 t ht <;> rw [e]
    exacts [h _ h₀, AuxNs4545.of_nnreal_lem_451 (h _ h₀) _, h l hl]
  have hpP : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by simpa only [AuxNs112.nnreal_eq_lem] using aux_lem_6993 (P.P l₀) hp.le
  have ge : ∀ t ∈ _, Le (P.P l₀) (Q t) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := h_step_49023 t ht <;> rw [e]
    exacts [Le.aux_sym_169 _, hpP, (P.mono _ h₀ l hl hpos h₁ h₂).1]
  have le : ∀ t ∈ _, Le (Q t) ((p : ℝ≥0) • P.P l₀) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := h_step_49023 t ht <;> rw [e]
    exacts [hpP, Le.aux_sym_169 _, (P.mono _ h₀ l hl hpos h₁ h₂).2]
  have hle := fun l hl => (P.aux_sym_8809 l hl).le hM
  have aux_sym_8599 := P.base _ h₀
  refine AuxNs4545.aux_lem_8555 hM Q (P.aux_sym_8809 _ h₀).aux_sym_4357 aux_sym_8599.symm (aux_sym_5078 fun l hl => (P.base l hl).symm)
    (fun s hs t ht => aux_sym_5078 (fun l hl => (aux_sym_5078 (fun l' hl' => P.compat l' hl' l hl) t ht).symm) s hs)
    (fun t ht => ?_) ge le (fun s hs t ht h => ?_) (fun t _ h => ite_eq_left h.le)
    (fun t _ h => (ite_eq_right (hlt.trans_le h).not_ge).trans (ite_eq_left h)) (fun t ht => ?_) fun t ht h => ?_
  · obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := h_step_49023 t ht <;> rw [e]
    exacts [(P.aux_sym_8809 _ h₀).aux_sym_4357, by simpa using (P.aux_sym_8809 _ h₀).aux_sym_4357.nnreal_lem_42 hM 1, (P.aux_sym_8809 l hl).aux_sym_4357]
  · obtain ⟨-, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := h_step_49023 s hs
    · exact e ▸ ge t ht
    · rw [e, show Q t = _ from (ite_eq_right (hlt.trans_le (h₁.trans h)).not_ge).trans (ite_eq_left (h₁.trans h))]
      exact Le.aux_sym_169 _
    obtain ⟨h₃, -⟩ | ⟨-, e'⟩ | ⟨l', hl', rfl, h₃, h₄, e'⟩ := h_step_49023 t ht
    · exact absurd (h.trans h₃) (by exact_mod_cast h₁.not_ge)
    · exact e' ▸ le _ hs
    rw [e, e']
    rcases (NNReal.coe_le_coe.1 h).eq_or_lt with rfl | h
    · exact Le.aux_sym_169 _
    · exact (P.mono l hl l' hl' (hpos.trans h₁) h (h₄.trans (mul_lt_mul_of_pos_left h₁ (zero_lt_one.trans hp)))).1
  · obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := h_step_49023 t ht <;> rw [e]
    · exact (aux_lem_6993 X (Real.toNNReal_le_iff_le_coe.2 ((min_le_left _ _).trans h₁))).trans (hle _ h₀).1
        (AuxNs4545.of_nnreal_lem_451 aux_sym_8599 _)
    · have := (hle _ h₀).1.smul p
      rwa [AuxNs112.eq_of_nnreal_lem_3, ← Real.toNNReal_coe (r := p * l₀), NNReal.coe_mul, NNReal.coe_natCast,
        ← min_eq_right h₁] at this
    · rw [min_eq_left (by exact_mod_cast h₂.le), Real.toNNReal_coe]
      exact (hle l hl).1
  · have key : ∀ l ∈ P.Λ, Le (P.P l) ((p * (l : ℝ)).toNNReal • X) := fun l hl => by
      have := (hle l hl).2
      rwa [AuxNs112.eq_of_nnreal_lem_3, ← Real.toNNReal_coe (r := p * l), NNReal.coe_mul, NNReal.coe_natCast] at this
    obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := h_step_49023 t ht <;> rw [e]
    · exact le_antisymm h h₁ ▸ key _ h₀
    · have := (hle _ h₀).2.smul p
      rw [AuxNs112.eq_of_nnreal_lem_3, AuxNs112.eq_of_nnreal_lem_3] at this
      refine this.trans (aux_lem_6993 X ?_) (aux_sym_8599.symm.smul _ _)
      rw [Real.le_toNNReal_iff_coe_le (mul_nonneg p.cast_nonneg (l₀.2.trans h))]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ p.cast_nonneg
    · exact key l hl

theorem AuxNs1858.aux_sym_8417 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (P : AuxNs1858 X) :
    Nonempty (AuxNs6157 X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.aux_lem_8555 hM h₀ (zero_lt_one.trans h₁)
  have hD : Dense {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ} := fun t => by
    rcases le_total t l₀ with h | h
    · exact subset_closure (.inl h)
    · obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans h⟩, rfl⟩
      exact map_mem_closure NNReal.continuous_coe (P.dense l) fun x hx => .inr (.inr (by simpa using hx))
  obtain ⟨S⟩ := R.aux_lem_13775 hM hD (P.aux_sym_8809 _ h₀).aux_sym_4357
  exact S.aux_sym_8417 (by exact_mod_cast h₁) (by exact_mod_cast h₂) hM

end aux_sym_4249.aux_sym_1256
