import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace AlgHomNnrealNs2

variable {L : Type} [Field L] {S : AuxNs5357 L} (G : AuxNs120 S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.aux_sym_166 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (aux_sym_9762.aux_eq_lem_14664 (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.aux_sym_1028]
      exact congrArg (Sigma.mk _) (aux_sym_9762.aux_eq_lem_14664 (by ext a; rfl))

theorem aux_lem_361 {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.aux_sym_6738 k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end AlgHomNnrealNs2

open AlgHomNnrealNs2 in
theorem aux_lem_19401 : auxDef_11248 := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, h_step_54295, h_step_20114, -, hiso⟩ := hS L S
  obtain ⟨n1, aux_sym_6544⟩ := (hiso S G.I).2 fun β => by rw [← G.aux_sym_1028, ← G.aux_sym_1028, G.aux_sym_2786]
  have aux_sym_7150 : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.aux_sym_6738 k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have aux_sym_5336 : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have aux_sym_9236 : ∀ β, (G.π β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114) ∧ (G.π β ∈ S.aux_sym_1207 ↔ β ∈ S.aux_sym_1207) := fun β => by
    refine ⟨G.aux_sym_1028 β ▸ n1 β, ?_⟩
    rw [AuxNs5357.aux_sym_1207, mem_filter, mem_filter, G.aux_sym_1028, n1, ← (aux_sym_6544 β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.aux_sym_1028]; rfl
  have aux_sym_3546 : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114 := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (aux_sym_9236 _).1, ih]
  have aux_sym_9569 : ∀ k i φ, G.aux_sym_6738 k i φ → ∀ m, G.aux_sym_6738 (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := aux_sym_7150 (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [aux_lem_361 G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨aux_sym_5336, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, aux_sym_9236, fun β hβ => ?_, aux_sym_7150,
    fun k i φ h => ⟨fun ψ h' => aux_lem_361 G h h'.2.1, aux_sym_9569 k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := aux_sym_7150 e i (by rw [aux_sym_5336]; rfl)
    rw [h.2.2, ← aux_lem_361 G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.aux_sym_2786]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (aux_sym_9236 β).1.2 h1
    obtain ⟨a1, a2, -, aux_sym_6438⟩ := h_step_54295 β h1 ((h_step_20114 D.aux_sym_1380 β h1).2 hβ).1
    obtain ⟨-, -, -, aux_sym_9087⟩ := h_step_54295 _ h2 ((h_step_20114 D.aux_sym_1380 _ h2).2 ((aux_sym_9236 β).2.2 hβ)).1
    have aux_sym_6135 := (aux_sym_6438 _ (S.aux_sym_1375.2 a1)).2 (.inr rfl)
    rcases (aux_sym_9087 (S.aux_sym_2786 (G.π (S.aux_sym_3399 β))) (S.aux_sym_1375.2 ((aux_sym_9236 _).1.2 a1))).1
      (by rw [← G.aux_sym_2786, ← G.aux_sym_2786, fst, fst, aux_sym_6135]) with h | h
    · exact (a2 (G.π.injective (S.aux_sym_9172 h))).elim
    · exact (S.aux_sym_9172 h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * aux_sym_2928 L (S.K i) - 2 + (S.aux_sym_5043 i).aux_sym_377 := by
      rw [AuxNs5357.d, AuxNs84.aux_lem_25787, hC.fld_1093]
    refine ⟨D.pos, D.prim, (aux_lem_361 G (aux_sym_9569 k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [aux_sym_3546]

end aux_sym_5167.AuxNs6291.AuxNs3879
