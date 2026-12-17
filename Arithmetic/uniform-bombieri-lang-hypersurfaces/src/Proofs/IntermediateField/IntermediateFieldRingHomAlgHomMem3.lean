import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2425.W
open Set AuxNs2186.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_mem_lem_1180 (O : ValuationSubring K) (o : aux_sym_10583.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem aux_eq_lem_3205 [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : aux_sym_10583.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, aux_mem_lem_1180 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, aux_mem_lem_1180 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem aux_lem_30415 {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.h_step_23832.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem aux_le_lem_5114 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ aux_sym_9017.ht z O := by
  unfold aux_sym_9017.ht
  exact le_max_left _ _

theorem aux_lem_12321 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : aux_sym_9049 k z c x) (e : c ≤ c') :
    aux_sym_9049 k z c' x := by
  unfold aux_sym_9049 at h ⊢
  obtain ⟨φ, aux_sym_5027, hφ⟩ := h
  exact ⟨φ, aux_sym_5027, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (aux_le_lem_5114 z O) e
    | exact pow_le_pow_right_of_le_one' (aux_le_lem_5114 z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (aux_le_lem_5114 z O) e))⟩
end base

theorem aux_lem_21135 {n s B B' : ℕ} (h : aux_sym_1701 n s B) (e : B ≤ B') : aux_sym_1701 n s B' := by
  unfold aux_sym_1701 aux_sym_9017.auxDef_959 at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => aux_lem_12321 (m ξ hξ) e, v⟩

theorem aux_lem_3470 {n s B : ℕ} (e : s < n) : aux_sym_1701 n s B := by
  unfold aux_sym_1701 aux_sym_9017.auxDef_959
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem aux_sym_8536 {s B : ℕ} (b : 1 ≤ B) : aux_sym_1701 0 s B := by
  unfold aux_sym_1701 aux_sym_9017.auxDef_959
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, aux_sym_8380, -⟩ := d
  haveI := aux_lem_30415 tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold aux_sym_9049
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : aux_sym_9017.ht ![(1 : K)] O ≤ 1 := by
      unfold aux_sym_9017.ht aux_sym_10583.aux_sym_9734
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (aux_le_lem_5114 z O) B
    | exact one_le_pow' (aux_le_lem_5114 z O)
    | exact (pow_zero (aux_sym_9017.ht z O)).symm.trans_le (pow_le_pow_right' (aux_le_lem_5114 z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact aux_eq_lem_3205 O' o' fun h0 => aux_sym_8380 (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem aux_lem_13892 (aux_sym_2807 : auxDef_8501) : ∀ n s, aux_sym_1701 n s (aux_sym_2532 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact aux_sym_8536 (aux_sym_5701.aux_sym_373 (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine aux_lem_21135 (aux_sym_2807 n s _ (ih _)) ?_
    have hf : aux_sym_5701 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.aux_decl_289 .aux_decl_256) (.pow (.aux_decl_289 .aux_decl_256) .aux_sym_373)
    have hE : aux_sym_5701 6 (5 * n + 1 + 3) s (aux_sym_2532 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := aux_sym_5701.aux_sym_387 le_rfl hf
    have hs := aux_sym_5701.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((aux_sym_5701.mul hs hs).mono (by omega))

end AuxNs2186.AuxNs2425.W
