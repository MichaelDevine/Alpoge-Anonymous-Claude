import Proofs.MvPolynomial.MvpolyAlgHomAeval4
import Proofs.Scheme.SchemeMvpolySubmoduleEq4

namespace AuxNs4536

namespace AuxNs4989

open CategoryTheory AlgebraicGeometry MvPolynomial AuxNs6036

variable {K : aux_decl_563} {A : AuxNs6036 K} {r : ℕ}

theorem aeval_iff_of_mvpoly_lem_24 (c : A.AuxNs6103 (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.ringHomDef_45 j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, h_step_22970, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of aux_sym_335)) := inferInstanceAs (Nonempty (PrimeSpectrum aux_sym_335))
  have hsub : Subsingleton (Spec (.of aux_sym_335)) := inferInstanceAs (Subsingleton (PrimeSpectrum aux_sym_335))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have aux_sym_1515 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * aux_sym_42 P.left _ (c.ringHomDef_45 j q) := by
    intro j h
    have hyw : y = fun i => y j * aux_sym_42 P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul aux_sym_335 P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.eval_eq_of_mvpoly_lem_24 P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, AuxNs4846.eval_eq_of_ring_hom_lem_6 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, aux_iff_lem_2090 h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [aux_sym_1515 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (aux_iff_lem_2090 hdj _).1 ((htop _).2 hj)
    have h_step_52459 : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero h_step_22970.ne_zero ((c.iff_of_scheme_lem_5 h₀ j).1 hdj).ne_zero
    rw [aux_sym_1515 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ h_step_52459))

end AuxNs4989

end AuxNs4536
