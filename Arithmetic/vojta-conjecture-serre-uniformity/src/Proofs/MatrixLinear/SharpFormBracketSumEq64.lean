module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace MatrixLinearBracketNs

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem sum_eq_lem_64 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem matrix_linear_eq_lem_7688 (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem submodule_mem_lem_24 (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem submodule_prop_lem_20 {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    IsSubmoduleMemPred (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [submodule_mem_lem_24]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [matrix_linear_eq_lem_7688]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem artin_galois_eq_zero_of_submodule_card_lem {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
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

variable (matrix_linear_iff_lem_120 : MvpolyPolySumStruct8)
include matrix_linear_iff_lem_120

theorem submodule_le_lem_238 (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(matrix_linear_iff_lem_120 ℚ 𝒢 0 0 0).2.2.1 d, (matrix_linear_iff_lem_120 ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem submodule_le_lem_160 (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(matrix_linear_iff_lem_120 ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def finrankDef (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((matrix_linear_iff_lem_120 ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (submodule_le_lem_160 matrix_linear_iff_lem_120 𝒢)

theorem finrank_card_eq_lem_38 (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (finrankDef matrix_linear_iff_lem_120 𝒢), Fintype.card_fin]

omit matrix_linear_iff_lem_120 in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ArtinGaloisDefsNs 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ArtinGaloisDefsNs 𝒢')

omit matrix_linear_iff_lem_120 in
theorem matrix_linear_eq_zero_lem_1514 (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit matrix_linear_iff_lem_120 in
theorem matrix_linear_eq_zero_lem_122 (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, sum_eq_lem_64]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit matrix_linear_iff_lem_120 in
theorem matrix_linear_prop_lem_2452 (el : MatrixLinearStruct268) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.MatrixLinearNs2330 X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.MatrixLinearNs2330 X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [matrix_linear_eq_zero_lem_1514]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [matrix_linear_eq_zero_lem_122 ε d hl]
    exact PolynomialRingsSizedNs.convex_measure_le_lem_4266 hX

theorem deriv_eq_zero_lem_84 (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(matrix_linear_iff_lem_120 ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem matrix_linear_eq_lem_12458 (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine submodule_le_lem_238 matrix_linear_iff_lem_120 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, matrix_linear_eq_zero_lem_1514]
  · rw [h₂ l hl, matrix_linear_eq_zero_lem_122 ε d hl]

theorem sum_eq_lem_1136 {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (matrix_linear_eq_lem_12458 matrix_linear_iff_lem_120 ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [matrix_linear_eq_zero_lem_1514, map_sum]
  · simp [matrix_linear_eq_zero_lem_122 ε _ hl]

theorem matrix_linear_eq_zero_lem_580 (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine matrix_linear_eq_lem_12458 matrix_linear_iff_lem_120 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, matrix_linear_eq_zero_lem_1514, matrix_linear_eq_zero_lem_1514, deriv_eq_zero_lem_84 matrix_linear_iff_lem_120,
      deriv_eq_zero_lem_84 matrix_linear_iff_lem_120, map_sub]
  · rw [Derivation.commutator_apply, matrix_linear_eq_zero_lem_122 ε _ hl, matrix_linear_eq_zero_lem_122 ε _ hl, map_zero, map_zero,
      sub_zero]

omit matrix_linear_iff_lem_120 in
theorem matrix_linear_eq_zero_lem_1056 (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem matrix_linear_eq_zero_lem_1712 (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine submodule_le_lem_238 matrix_linear_iff_lem_120 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, matrix_linear_eq_zero_lem_1056, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [matrix_linear_eq_zero_lem_1514, (ε.deriv _).2 m hm, sub_zero]
  · rw [matrix_linear_eq_zero_lem_122 ε d hl, map_zero, sub_zero]

theorem matrix_linear_eq_zero_lem_274 (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  submodule_le_lem_238 matrix_linear_iff_lem_120 𝒢' fun l => by
    rw [Derivation.commutator_apply, matrix_linear_eq_zero_lem_1056, matrix_linear_eq_zero_lem_1056, sub_zero, Derivation.zero_apply]

theorem matrix_linear_ne_lem_114 (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine matrix_linear_eq_lem_12458 matrix_linear_iff_lem_120 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end MatrixLinearBracketNs

open MatrixLinearBracketNs in
theorem matrix_linear_eq_lem_11140 : MatrixLinearBracketNs := by
  intro matrix_linear_iff_lem_120 el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, polynomial_rings_prop_of_inj_lem_6, h_step_hyp_52232, h_step_hyp_47348⟩ := artin_galois_eq_zero_of_submodule_card_lem ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => deriv_eq_zero_lem_84 matrix_linear_iff_lem_120 ε _ x,
    fun m => (ε.deriv x).2 _ (h_step_hyp_52232 m), fun i => deriv_eq_zero_lem_84 matrix_linear_iff_lem_120 ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (finrankDef matrix_linear_iff_lem_120 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [finrank_card_eq_lem_38 matrix_linear_iff_lem_120, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((submodule_le_lem_160 matrix_linear_iff_lem_120 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [matrix_linear_ne_lem_114 matrix_linear_iff_lem_120 ε, ← hp, sum_eq_lem_1136 matrix_linear_iff_lem_120 ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := h_step_hyp_47348 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [finrank_card_eq_lem_38 matrix_linear_iff_lem_120]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact matrix_linear_prop_lem_2452 ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((matrix_linear_iff_lem_120 ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact matrix_linear_prop_lem_2452 ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine submodule_prop_lem_20 v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [matrix_linear_eq_zero_lem_580 matrix_linear_iff_lem_120 ε, ← hp, sum_eq_lem_1136 matrix_linear_iff_lem_120 ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [matrix_linear_eq_zero_lem_1712 matrix_linear_iff_lem_120 ε _ (h_step_hyp_52232 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, matrix_linear_eq_zero_lem_1712 matrix_linear_iff_lem_120 ε _ (h_step_hyp_52232 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [matrix_linear_eq_zero_lem_274 matrix_linear_iff_lem_120]
      exact zero_mem _

end Arithmetic2.V.SharpForm
