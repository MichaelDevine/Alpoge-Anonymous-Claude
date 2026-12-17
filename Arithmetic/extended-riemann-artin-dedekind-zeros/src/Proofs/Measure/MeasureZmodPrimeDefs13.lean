module

public import Proofs.Measure.MeasurableMeasureIntegrable98
public import Proofs.Measure.MeasureZmodPrime113
import Proofs.Measure.MeasureZmodPrime129
import Proofs.Scheme.MeasurableMeasureIntegral2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112
structure AuxNs1858 (X : AuxNs112 a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → AuxNs112 a
  aux_sym_8809 : ∀ l ∈ Λ, AuxNs6722 (l • X) (P l)
  base : ∀ l ∈ Λ, AuxNs415 X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, AuxNs415 (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l →
    Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem AuxNs1858.aux_lem_8555 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a}
    (P : AuxNs1858 X) {l₀ : ℝ≥0} (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (AuxNs4545.AuxNs451 X (P.P l₀) l₀
      {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : (0 : ℝ) < l₀ := hpos
  have hX l (h : l ∈ P.Λ) := (P.aux_sym_8809 l h).le hM
  have aux_sym_7039 : ∀ t : ℝ, 0 ≤ t → (p * t).toNNReal = (p : ℝ≥0) * t.toNNReal := fun t ht => by
    rw [Real.toNNReal_mul (by positivity), Real.toNNReal_natCast]
  have c₀ := P.base l₀ h₀
  have u₀ : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by
    simpa only [AuxNs112.nnreal_eq_lem] using aux_lem_6993 (P.P l₀) (s := 1) (by exact_mod_cast hp.le)
  let Q : ℝ → AuxNs112 a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have cases : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ},
      (t ≤ l₀ ∧ Q t = P.P l₀) ∨ (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      (l₀ < t ∧ t < p * l₀ ∧ t.toNNReal ∈ P.Λ ∧ Q t = P.P t.toNNReal) := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, by simp [Q, h₁]⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, by simp [Q, h₁, h₂]⟩)
    refine .inr (.inr ⟨not_le.1 h₁, not_le.1 h₂, ?_, by simp [Q, h₁, h₂]⟩)
    exact (ht.resolve_left h₁).resolve_left h₂
  have lt {s t : ℝ} (hs : 0 < s) (h : s < t) : s.toNNReal < t.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (hs.trans h)).2 h
  have aux_sym_8265 : ∀ t ∈ _, (Le (P.P l₀) (Q t) ∧ Le (Q t) ((p : ℝ≥0) • P.P l₀)) ∧ (Q t).AuxNs5483 ∧
      ∃ l ∈ P.Λ, ∃ c : ℝ≥0, Q t = c • P.P l := fun t ht => by
    rcases cases t ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h₁, h₂, hΛ, e⟩ <;> rw [e]
    · exact ⟨⟨Le.aux_sym_169 _, u₀⟩, (P.aux_sym_8809 l₀ h₀).aux_sym_4357, l₀, h₀, 1, (AuxNs112.nnreal_eq_lem _).symm⟩
    · exact ⟨⟨u₀, Le.aux_sym_169 _⟩, (nnreal_iff_lem_2 hM).2 (P.aux_sym_8809 l₀ h₀).aux_sym_4357, l₀, h₀, p, rfl⟩
    refine ⟨P.mono l₀ h₀ _ hΛ hpos ?_ ?_, (P.aux_sym_8809 _ hΛ).aux_sym_4357, _, hΛ, 1, (AuxNs112.nnreal_eq_lem _).symm⟩
    · simpa using lt hl h₁
    · simpa [aux_sym_7039 _ hl.le] using lt (by linarith) h₂
  refine AuxNs4545.aux_lem_8555 hM Q (P.aux_sym_8809 l₀ h₀).aux_sym_4357 c₀.symm ?_ ?_
    (fun t h => (aux_sym_8265 t h).2.1) (fun t h => (aux_sym_8265 t h).1.1) (fun t h => (aux_sym_8265 t h).1.2) ?_
    (fun t _ h => by simp [Q, h.le]) (fun t _ h => by simp [Q, h, show ¬ t ≤ l₀ by nlinarith]) ?_ ?_
  · intro t ht
    obtain ⟨l, hl, c, e⟩ := (aux_sym_8265 t ht).2.2
    simpa only [e, AuxNs112.nnreal_eq_lem] using ((P.base l hl).smul 1 c).symm
  · intro s hs t ht
    obtain ⟨⟨l, hl, c, e⟩, ⟨l', hl', c', e'⟩⟩ := And.intro (aux_sym_8265 s hs).2.2 (aux_sym_8265 t ht).2.2
    exact e ▸ e' ▸ (P.compat l hl l' hl').smul c c'
  · intro s hs t ht hst
    by_cases h₁ : s ≤ l₀
    · simpa [Q, h₁] using (aux_sym_8265 t ht).1.1
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · simpa [Q, h₂, show ¬ t ≤ l₀ by nlinarith] using (aux_sym_8265 s hs).1.2
    have h₃ : ¬ p * (l₀ : ℝ) ≤ s := fun h => h₂ (h.trans hst)
    simp only [Q, h₁, h₂, h₃, show ¬ t ≤ l₀ by linarith, ↓reduceIte]
    rcases hst.eq_or_lt with rfl | hlt
    · exact Le.aux_sym_169 _
    refine (P.mono _ ((hs.resolve_left h₁).resolve_left h₃) _
      ((ht.resolve_left (by linarith)).resolve_left h₂) (Real.toNNReal_pos.2 (by linarith))
      (lt (by linarith) hlt) ?_).1
    rw [← aux_sym_7039 _ (by linarith)]
    exact lt (by linarith) (by nlinarith)
  · intro t ht
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, h, hΛ, e⟩ <;> rw [e]
    · rw [min_eq_left (by nlinarith)]
      exact (aux_lem_6993 X (Real.toNNReal_le_iff_le_coe.2 h)).trans (hX l₀ h₀).1
        (by simpa only [AuxNs112.nnreal_eq_lem] using c₀.smul _ 1)
    · rw [min_eq_right h, aux_sym_7039 _ hl.le, Real.toNNReal_coe, ← AuxNs112.eq_of_nnreal_lem_3]
      exact (hX l₀ h₀).1.smul _
    · rw [min_eq_left h.le]
      exact (hX _ hΛ).1
  · intro t ht hlt
    rw [aux_sym_7039 t (hl.le.trans hlt), ← AuxNs112.eq_of_nnreal_lem_3]
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, hΛ, e⟩ <;> rw [e]
    · rw [le_antisymm h hlt, Real.toNNReal_coe]
      exact (hX l₀ h₀).2
    · have h' : (p : ℝ≥0) * l₀ ≤ t.toNNReal := by
        simpa only [aux_sym_7039 _ hl.le, Real.toNNReal_coe] using Real.toNNReal_le_toNNReal h
      refine ((hX l₀ h₀).2.smul p).trans (Le.smul ?_ p) ?_
      · rw [AuxNs112.eq_of_nnreal_lem_3]; exact aux_lem_6993 X h'
      · simpa only [AuxNs112.eq_of_nnreal_lem_3] using (c₀.smul (p * t.toNNReal) p).symm
    · exact (hX _ hΛ).2
theorem AuxNs1858.aux_sym_8417 [IsAlgClosed K] (hM : M.aux_sym_127 = 1) {X : AuxNs112 a} (P : AuxNs1858 X) :
    Nonempty (AuxNs6157 X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.aux_lem_8555 hM h₀ (zero_lt_one.trans h₁)
  have h₁' : (1 : ℝ) < l₀ := by exact_mod_cast h₁
  refine (R.aux_lem_13775 hM (Metric.dense_iff.2 fun x r hr => ?_) (P.aux_sym_8809 l₀ h₀).aux_sym_4357).elim
    fun S => S.aux_sym_8417 h₁' (by exact_mod_cast h₂) hM
  rcases le_or_gt x l₀ with hx | hx
  · exact ⟨x, Metric.mem_ball_self hr, .inl hx⟩
  obtain ⟨z, hz, hxz, hzr⟩ := P.dense.exists_between
    ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (lt_add_of_pos_right x hr))
  have := (Real.toNNReal_lt_iff_lt_coe (by linarith)).1 hxz
  have := Real.lt_toNNReal_iff_coe_lt.1 hzr
  exact ⟨z, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, by simp [hz]⟩

end aux_sym_4249.aux_sym_1256
