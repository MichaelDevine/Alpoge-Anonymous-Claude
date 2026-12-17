import Proofs.LinearMap.LinearMapEqZero
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_3085.P.MatrixLinearMapNs3
open Matrix aux_sym_1701 AuxNs2092.K aux_sym_9716.P.AuxNs3812 aux_sym_3085.P.AuxNs3942
open aux_sym_9716 (aux_sym_364)

theorem aux_le_lem_8607 (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (aux_sym_2758 : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using AuxNs2348.aux_le_lem_6773 0 d w k a a c e' hd hk le_rfl hb (he.trans aux_sym_2758) t (by simpa using h)

theorem aux_sym_1197 (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem aux_sym_472 {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 aux_sym_5336, add_mem h2 aux_sym_5555, by rw [map_add]; exact add_mem h3 aux_sym_3657⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem aux_lem_4264 {h : ℕ} {W N : aux_sym_9078.aux_sym_3628 h} (hN : ∀ a ∈ aux_sym_2950.T.aux_sym_5109 h, ∃ a' ∈ aux_sym_2950.T.aux_sym_5109 h, aux_sym_5201 W a' = N *ᵥ aux_sym_5201 W a) :
    ∃ y : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h), (∀ a, aux_sym_5201 W (aux_sym_152 (y a)) = N *ᵥ aux_sym_5201 W (aux_sym_152 a)) ∧ ∀ l ∈ AuxStruct291 (Fin h), y l ∈ AuxStruct291 (Fin h) := by
  have key : ∀ k : aux_sym_9078.aux_sym_6975 h, ∃ m : aux_sym_9078.aux_sym_6975 h → ℤ, (aux_sym_9078.aux_sym_9036 W *ᵥ fun i => (m i : ℂ)) = (N * aux_sym_9078.aux_sym_9036 W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (aux_sym_2950.T.aux_sym_4814.aux_sym_9014.2 (AuxNs4764.aux_iff_lem_1106.1 (aux_iff_lem_1416.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := aux_sym_2950.T.aux_sym_4814.aux_sym_9014.1 m
    have e1 : aux_sym_5846 l = aux_decl_24 fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [aux_decl_24, aux_sym_5846]
    rw [e1, complex_eq_lem_519, complex_eq_lem_102, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : aux_sym_9078.aux_sym_9036 W * aux_sym_364 ℂ (of m)ᵀ = N * aux_sym_9078.aux_sym_9036 W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨aux_decl_389 (of m)ᵀ, fun a => ?_, aux_mem_lem_2737 _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [aux_eq_lem_14496, complex_eq_lem_102, complex_eq_lem_102, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end aux_sym_3085.P.MatrixLinearMapNs3
