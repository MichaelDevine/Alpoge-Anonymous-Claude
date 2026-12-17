module
public import Proofs.Derivation.DerivationMatrixDetDefs
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.aux_sym_6479
open Fintype (card)

namespace AuxNs1494

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem sum_eq_lem_15 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem eq_of_derivation_lem_403 (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem eq_of_derivation_lem_35 (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem submodule_of_derivation_lem {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    derivationSubmoduleDef (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [eq_of_derivation_lem_35]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [eq_of_derivation_lem_403]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem aux_lem_26264 {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩

variable (aux_sym_1168 : derivationMvpolyLogDef)
include aux_sym_1168

theorem eq_of_derivation_lem_711 (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(aux_sym_1168 ℚ 𝒢 0 0 0).2.2.1 d, (aux_sym_1168 ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem submodule_le_lem_22 (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(aux_sym_1168 ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def aux_decl_147 (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((aux_sym_1168 ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (submodule_le_lem_22 aux_sym_1168 𝒢)

theorem derivation_finrank_eq_lem (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (aux_decl_147 aux_sym_1168 𝒢), Fintype.card_fin]

omit aux_sym_1168 in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.AuxNs447 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.AuxNs447 𝒢')

omit aux_sym_1168 in
theorem aux_lem_29869 (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit aux_sym_1168 in
theorem eq_zero_of_derivation_lem_12 (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, sum_eq_lem_15]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit aux_sym_1168 in
theorem of_derivation_lem_278 (el : auxDef_10347) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.aux_sym_8954 X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.aux_sym_8954 X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [aux_lem_29869]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [eq_zero_of_derivation_lem_12 ε d hl]
    exact DerivationMvpolyNs44.aux_lem_32595 hX

theorem eq_of_derivation_lem_432 (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(aux_sym_1168 ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem eq_of_derivation_lem_714 (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine eq_of_derivation_lem_711 aux_sym_1168 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, aux_lem_29869]
  · rw [h₂ l hl, eq_zero_of_derivation_lem_12 ε d hl]

theorem sum_eq_of_derivation_lem_15 {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (eq_of_derivation_lem_714 aux_sym_1168 ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [aux_lem_29869, map_sum]
  · simp [eq_zero_of_derivation_lem_12 ε _ hl]

theorem eq_of_derivation_lem_246 (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine eq_of_derivation_lem_714 aux_sym_1168 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, aux_lem_29869, aux_lem_29869, eq_of_derivation_lem_432 aux_sym_1168,
      eq_of_derivation_lem_432 aux_sym_1168, map_sub]
  · rw [Derivation.commutator_apply, eq_zero_of_derivation_lem_12 ε _ hl, eq_zero_of_derivation_lem_12 ε _ hl, map_zero, map_zero,
      sub_zero]

omit aux_sym_1168 in
theorem eq_zero_of_derivation_lem_66 (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem eq_zero_of_derivation_lem_125 (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine eq_of_derivation_lem_711 aux_sym_1168 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, eq_zero_of_derivation_lem_66, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [aux_lem_29869, (ε.deriv _).2 m hm, sub_zero]
  · rw [eq_zero_of_derivation_lem_12 ε d hl, map_zero, sub_zero]

theorem aux_eq_zero_lem_392 (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  eq_of_derivation_lem_711 aux_sym_1168 𝒢' fun l => by
    rw [Derivation.commutator_apply, eq_zero_of_derivation_lem_66, eq_zero_of_derivation_lem_66, sub_zero, Derivation.zero_apply]

theorem aux_eq_lem_13585 (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine eq_of_derivation_lem_714 aux_sym_1168 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end AuxNs1494

open AuxNs1494 in
theorem aux_sym_8750 : AuxNs1494 := by
  intro aux_sym_1168 el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, aux_sym_1379, h_step_46235, h_step_41856⟩ := aux_lem_26264 ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => eq_of_derivation_lem_432 aux_sym_1168 ε _ x,
    fun m => (ε.deriv x).2 _ (h_step_46235 m), fun i => eq_of_derivation_lem_432 aux_sym_1168 ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (aux_decl_147 aux_sym_1168 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [derivation_finrank_eq_lem aux_sym_1168, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((submodule_le_lem_22 aux_sym_1168 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [aux_eq_lem_13585 aux_sym_1168 ε, ← hp, sum_eq_of_derivation_lem_15 aux_sym_1168 ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := h_step_41856 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [derivation_finrank_eq_lem aux_sym_1168]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact of_derivation_lem_278 ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((aux_sym_1168 ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact of_derivation_lem_278 ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine submodule_of_derivation_lem v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [eq_of_derivation_lem_246 aux_sym_1168 ε, ← hp, sum_eq_of_derivation_lem_15 aux_sym_1168 ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [eq_zero_of_derivation_lem_125 aux_sym_1168 ε _ (h_step_46235 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, eq_zero_of_derivation_lem_125 aux_sym_1168 ε _ (h_step_46235 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [aux_eq_zero_lem_392 aux_sym_1168]
      exact zero_mem _

end aux_sym_5167.V.AuxNs1303
