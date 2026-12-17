module

public import Mathlib

@[expose] public section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace aux_sym_4249.aux_sym_1256.AuxNs6756

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
  {P : Matrix σ σ R → Prop}

def aux_sym_9047 (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure AuxNs3684 (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), aux_sym_9047 s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem aux_sym_9047.aux_sym_191 {l l' : σ} {c : R} (h : aux_sym_9047 s l l' c) : aux_sym_9047 s l l' (-c) :=
  ⟨h.1, fun hl hl' => by rw [IsUnit.neg_iff]; exact h.2 hl hl'⟩

theorem matrix_lem_39 : AuxNs3684 s (IsUnit : Matrix σ σ R → Prop) := by
  refine ⟨fun g l β hg => ?_, fun g l l' c h hg => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det] at hg
    simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul] using β.isUnit.mul hg
  · simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self g h.1] using hg

theorem AuxNs3684.aux_sym_3980 (hP : AuxNs3684 s P) (g : Matrix σ σ R) (l : σ) (β : Rˣ)
    (h : P (g.updateRow l ((β : R) • g l))) : P g := by
  convert hP.scale _ l β⁻¹ h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply]

theorem AuxNs3684.of_matrix_lem_5 (hP : AuxNs3684 s P) (g : Matrix σ σ R) {l l' : σ} {c : R}
    (hc : aux_sym_9047 s l l' c) (h : P (g.updateRow l (g l + c • g l'))) : P g := by
  convert hP.add _ l l' (-c) hc.aux_sym_191 h using 1
  ext i k; by_cases hi : i = l <;> simp [hi, Matrix.updateRow_apply, hc.1.symm]

theorem AuxNs3684.matrix_mem_of_finset_lem (hP : AuxNs3684 s P) (g : Matrix σ σ R) (j : σ) (c : σ → R) (u : Finset σ)
    (hu : ∀ l ∈ u, aux_sym_9047 s l j (c l)) (h : P g) :
    P (Matrix.of fun l => if l ∈ u then g l + c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => exact h
  | insert a u ha ih =>
    have h_step_47659 : j ∉ u := fun hj => (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    convert hP.add _ a j (c a) (hu a (Finset.mem_insert_self a u))
      (ih fun l hl => hu l (Finset.mem_insert_of_mem hl)) using 1
    ext i k; by_cases hi : i = a <;> simp [hi, ha, h_step_47659]

structure AuxNs3481 (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}

theorem aux_lem_10800 {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) : ¬IsUnit (a + b) :=
  IsLocalRing.nonunits_add ha hb

theorem AuxNs3481.aux_lem_6353 (h : AuxNs3481 s t g) {j : σ} (hj : j ∉ t) : ∃ l ∉ t, IsUnit (g l j) := by
  by_contra! hno; obtain ⟨h', h_step_51965⟩ := h.unit.exists_left_inv
  have h_step_12338 : ∀ l, h' j l * g l j ∈ IsLocalRing.maximalIdeal R := fun l => by
    by_cases hl : l ∈ t
    · have e := congrFun (congrFun h_step_51965 j) l
      simp [Matrix.mul_apply, h.done l hl, (ne_of_mem_of_not_mem hl hj).symm] at e; simp [e]
    · exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hno l hl))
  have hsum := Ideal.sum_mem (IsLocalRing.maximalIdeal R) (t := Finset.univ) fun l _ => h_step_12338 l
  rw [← Matrix.mul_apply, h_step_51965, Matrix.one_apply_eq] at hsum
  exact (IsLocalRing.mem_maximalIdeal _).1 hsum isUnit_one

omit [IsLocalRing R] in
theorem AuxNs3481.aux_sym_226 (h : AuxNs3481 s t g) {l : σ} (hl : l ∉ t) (β : Rˣ) :
    AuxNs3481 s t (g.updateRow l ((β : R) • g l)) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact (matrix_lem_39 (s := s)).scale g l β h.unit
  all_goals rcases eq_or_ne k l with rfl | aux_sym_8910 <;>
    simp [Matrix.updateRow_apply, h.block, h.done, *] <;> grind

theorem AuxNs3481.aux_lem_26941 (h : AuxNs3481 s t g) {l l' : σ} {c : R} (hc : aux_sym_9047 s l l' c) (hl : l ∈ s)
    {k : σ} (hk : k ∉ s) : ¬IsUnit (g l k + c * g l' k) := by
  refine IsLocalRing.nonunits_add (h.block l hl k hk) fun hu => ?_
  by_cases hl' : l' ∈ s
  · exact h.block l' hl' k hk (isUnit_of_mul_isUnit_right hu)
  · exact hc.2 hl hl' (isUnit_of_mul_isUnit_left hu)

theorem AuxNs3481.add (h : AuxNs3481 s t g) {l l' : σ} {c : R} (hc : aux_sym_9047 s l l' c) (hl' : l' ∉ t) :
    AuxNs3481 s t (g.updateRow l (g l + c • g l')) := by
  refine ⟨?_, fun k hk k' hk' => ?_, fun j hj k => ?_⟩
  · exact matrix_lem_39.add g l l' c hc h.unit
  all_goals rcases eq_or_ne k l with rfl | aux_sym_8910
  · simpa using h.aux_lem_26941 hc hk hk'
  all_goals simp [Matrix.updateRow_apply, h.block, h.done, *]
  rintro rfl; contradiction

theorem AuxNs3481.clear (hP : AuxNs3684 s P) (h : AuxNs3481 s t g) {j : σ} (hj : j ∉ t) (one : g j j = 1)
    (next : ∀ g', AuxNs3481 s (insert j t) g' → P g') : P g := by
  have aux_sym_3246 : ∀ k ∈ Finset.univ.erase j, ∀ c : R, (¬IsUnit (g k j) → ¬IsUnit c) →
      aux_sym_9047 s k j c :=
    fun k hk c hc => ⟨Finset.ne_of_mem_erase hk, fun aux_sym_1427 hjs => hc (h.block k aux_sym_1427 j hjs)⟩
  have hneg : ∀ k ∈ Finset.univ.erase j, aux_sym_9047 s k j (-g k j) := fun k hk =>
    aux_sym_3246 k hk _ fun hn hu => hn (by simpa using hu.neg)
  let g' : Matrix σ σ R :=
    Matrix.of fun k => if k ∈ Finset.univ.erase j then g k + (-g k j) • g j else g k
  refine (congrArg P ?_).mp (hP.matrix_mem_of_finset_lem g' j (fun k => g k j) _
    (fun k hk => aux_sym_3246 k hk _ id) (next g' ⟨?_, fun k hk k' hk' => ?_, fun i hi k => ?_⟩))
  · ext k i; rcases eq_or_ne k j with rfl | hkj <;> simp [g', *]
  · exact matrix_lem_39.matrix_mem_of_finset_lem g j _ _ hneg h.unit
  · rcases eq_or_ne k j with rfl | hkj
    · simpa [g'] using h.block k hk k' hk'
    · simpa [g', hkj] using h.aux_lem_26941 (hneg k (by simp [hkj])) hk hk'
  · rcases Finset.mem_insert.mp hi with rfl | aux_sym_6565
    · rcases eq_or_ne k i with rfl | hki <;> simp [g', *]
    · have hji : j ≠ i := fun e => hj (e ▸ aux_sym_6565)
      rcases eq_or_ne k j with rfl | hkj <;> simp [g', h.done i aux_sym_6565, *]

theorem AuxNs3481.aux_sym_302 (hP : AuxNs3684 s P) (h : AuxNs3481 s t g) {j : σ} (hj : j ∉ t)
    (first : j ∈ s → ∀ l ∉ t, l ∈ s) (next : ∀ g', AuxNs3481 s (insert j t) g' → P g') : P g := by
  have h_step_46101 : ∀ {g : Matrix σ σ R}, AuxNs3481 s t g → IsUnit (g j j) → P g := by
    rintro g hg ⟨β, hβ⟩; refine hP.aux_sym_3980 g j β⁻¹ ((hg.aux_sym_226 hj β⁻¹).clear hP hj ?_ next)
    simp [Matrix.updateRow_self, ← hβ]
  by_cases h_step_34372 : IsUnit (g j j)
  · exact h_step_46101 h h_step_34372
  obtain ⟨l, hlt, hl⟩ := h.aux_lem_6353 hj
  have hc : aux_sym_9047 s j l (1 : R) :=
    ⟨by rintro rfl; exact h_step_34372 hl, fun hj' hl' => (hl' (first hj' l hlt)).elim⟩
  refine hP.of_matrix_lem_5 g hc (h_step_46101 (h.add hc hlt) ?_)
  simpa [Matrix.updateRow_self, h_step_34372] using
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := g j j + g l j) (b := -g j j)
      (by simpa using hl)

theorem AuxNs3684.induction (hP : AuxNs3684 s P) (h1 : P 1) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) : P g := by
  suffices key : ∀ u : Finset σ, ∀ g : Matrix σ σ R, AuxNs3481 s uᶜ g → P g from
    key Finset.univ g ⟨hg, hs, fun j hj => by simp at hj⟩
  refine Finset.strongInduction (p := fun u => ∀ g, AuxNs3481 s uᶜ g → P g) fun u ih g hg => ?_
  rcases u.eq_empty_or_nonempty with rfl | ⟨j₀, aux_sym_1391⟩
  · exact (Matrix.ext fun l j => by simpa [Matrix.one_apply] using hg.done j (by simp) l :
      g = 1) ▸ h1
  obtain ⟨j, h_step_47659, hjs⟩ : ∃ j ∈ u, j ∈ s → ∀ l ∈ u, l ∈ s := by
    by_cases h : ∀ j ∈ u, j ∈ s
    exacts [⟨j₀, aux_sym_1391, fun _ => h⟩, let ⟨j, hj, hjs⟩ := not_forall₂.mp h; ⟨j, hj, (absurd · hjs)⟩]
  exact hg.aux_sym_302 hP (by simpa using h_step_47659) (fun h l hl => hjs h l (by simpa using hl))
    fun g' hg' => ih _ (Finset.erase_ssubset h_step_47659) g' (by rwa [Finset.compl_erase])

end aux_sym_4249.aux_sym_1256.AuxNs6756
