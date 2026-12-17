import Proofs.MvPolynomial.MvpolyMatrixRingHom40
import Proofs.MvPolynomial.MvpolyPolyComplexEq7
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.AuxNs2714
open aux_sym_4729.K Filter Topology

theorem aux_eq_lem_6854 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_378 : aux_sym_556 := fun _ _ _ _ _ _ p0 p1 v aux_sym_5420 e =>
  ⟨fun h => (aux_sym_3240 p0 p1 v aux_sym_5420 e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (aux_sym_3240 p0 p1 v aux_sym_5420 e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem complex_of_eventually_nhds_lem_2 {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : aux_sym_6058 R) (l : Fintype.card σ ≤ R) (h : aux_sym_7604 R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : auxDef_6426 ℂ (A 5 R) x := fun j => by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card σ) 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) h).aux_decl_24.comp
  have d : aux_sym_6662 (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := aux_lem_3209 b
  have c : aux_decl_368 ℝ (σ → ℂ) ≤ A 1 R := aux_le_lem_3231 b _
  have r : aux_sym_9152 ℝ (A 2 (A 1 R)) () x := ((AuxNs366.aux_lem_12226 Unit _ _ ((aux_sym_10768 b).aux_sym_8675 1) (Nat.zero_le _) c _ d () () x ⟨s, aux_lem_15149.1 i⟩).2 (by simpa only [aux_lem_15149] using aux_sym_4293 S)).1
  rw [aux_eq_lem_6854] at r
  have t : auxDef_6426 ℝ (A 1 (A 3 R)) x := AuxNs366.aux_sym_8548.2.1 Unit _ _ ((aux_sym_10768 b).aux_sym_8675 3) (Nat.zero_le _) (c.trans ((aux_sym_10768 b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [aux_eq_lem_6854] at t
  exact aux_eq_lem_6854 1 4 R ▸ (AuxNs366.aux_sym_8548.2.2 _ (x j.1) ((aux_sym_10768 b).aux_sym_8675 4)).2 fun k => t (j.1, k)
theorem aux_sym_369 : auxDef_388 := fun _ _ _ _ _ b l h s i j => AuxNs924.aux_sym_8505 (complex_of_eventually_nhds_lem_2 b l h s i j) ((aux_sym_10768 b).up (i := 5) (j := 15))

end aux_sym_4729.aux_sym_6445.AuxNs2714
