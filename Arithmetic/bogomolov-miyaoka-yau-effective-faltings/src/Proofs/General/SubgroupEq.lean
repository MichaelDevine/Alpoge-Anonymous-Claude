import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs1540.SubgroupNs
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem aux_sym_2502 (i : Fin d) : gen i * gen i = (1 : Order.aux_sym_348 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.aux_sym_348 d) :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private theorem aux_eq_lem_10462 (i : Fin d) (x : Order.aux_sym_348 d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, aux_sym_2502, one_mul]

private theorem aux_mem_lem_1749 {e : Sym2 V} {v : V} (h : v ∈ e) : aux_sym_159 e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [aux_sym_159, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem aux_eq_lem_7667 {e : Sym2 V} {v : V} (h : v ∉ e) : aux_sym_159 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [aux_sym_159, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem aux_eq_lem_236 (e : Sym2 V) (v : V) : aux_sym_159 e (aux_sym_159 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [aux_sym_159]

private theorem aux_iff_lem_271 (e : Sym2 V) (v : V) : aux_sym_159 e v ∈ e ↔ v ∈ e :=
  ⟨fun h => aux_eq_lem_236 e v ▸ aux_mem_lem_1749 h, aux_mem_lem_1749⟩

private theorem aux_eq_lem_6121 (e : Sym2 V) (v : V) : (aux_sym_159 e)⁻¹ v = aux_sym_159 e v := by
  rw [Perm.inv_eq_iff_eq, aux_eq_lem_236]

private theorem aux_eq_lem_12424 (e : Sym2 V) (σ : Perm V) (v : V) :
    aux_sym_159 (e.map σ) v = σ (aux_sym_159 e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [aux_sym_159, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem aux_iff_lem (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem aux_eq_lem_5237 (hW : cardDef_3) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.aux_sym_348 (d + 2))) (hφ : auxDef_2442 a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (aux_sym_159 (ε a))) (c : V → Order.aux_sym_348 (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.aux_sym_348 (d + 2))
    (hg : g ∈ aux_sym_60 {a, b}) : ∀ v,
    auxDef_106 ε' v (φ g) = auxDef_106 ε v g ∧ aux_sym_310 ε' v (φ g) = (c v)⁻¹ * φ (aux_sym_310 ε v g) * c (auxDef_106 ε v g) := by
  have d1 : ∀ e w, auxDef_106 e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, aux_sym_310 e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, auxDef_106 e w (gen i) = aux_sym_159 (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have aux_sym_6360 : ∀ e w i, aux_sym_310 e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have aux_sym_3558 : ∀ e w x y, auxDef_106 e w (x * y) = auxDef_106 e (auxDef_106 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, aux_sym_310 e w (x * y) = aux_sym_310 e w x * aux_sym_310 e (auxDef_106 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, auxDef_106 ε' v (φ (gen i)) = auxDef_106 ε v (gen i) ∧
      aux_sym_310 ε' v (φ (gen i)) = (c v)⁻¹ * φ (aux_sym_310 ε v (gen i)) * c (auxDef_106 ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, aux_sym_6360, aux_sym_6360, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, aux_mem_lem_1749 hA, hφ.2.1]
      · simp [hA, aux_eq_lem_7667 hA]
    · rw [hφ.2.2.1]
      simp only [aux_sym_3558, lm, dg, aux_sym_6360, h1, h2, aux_iff_lem, aux_eq_lem_12424, aux_eq_lem_6121, aux_eq_lem_236, aux_iff_lem_271]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have h_step_10938 := aux_mem_lem_1749 hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : aux_sym_159 (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, h_step_10938, hc, hφ.2.2.1, aux_eq_lem_7166, aux_eq_lem_10462, mul_assoc, aux_sym_2502]
      · rw [aux_eq_lem_7667 hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, aux_sym_2502]
  unfold aux_sym_60 at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [aux_eq_lem_7166]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨aux_sym_1538, aux_sym_2961⟩ := ihx v
    obtain ⟨aux_sym_5488, aux_sym_7560⟩ := ihy (auxDef_106 ε v x)
    rw [map_mul, aux_sym_3558, aux_sym_1538, aux_sym_5488, aux_sym_3558, lm, aux_sym_1538, aux_sym_2961, aux_sym_7560, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem aux_eq_lem_13052 (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.aux_sym_348 (d + 2)))
    (hφ : auxDef_2442 a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (aux_sym_159 (ε a))) (v : V)
    (g : Order.aux_sym_348 (d + 2)) (hg : g ∈ aux_sym_60 {a, b}) :
    auxDef_106 ε' v (φ g) = auxDef_106 ε v g ∧
      aux_sym_310 ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (aux_sym_310 ε v g) *
        (if auxDef_106 ε v g ∈ ε b ∧ auxDef_106 ε v g ∉ ε a then gen b else 1) :=
  aux_eq_lem_5237 hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs1540.SubgroupNs
