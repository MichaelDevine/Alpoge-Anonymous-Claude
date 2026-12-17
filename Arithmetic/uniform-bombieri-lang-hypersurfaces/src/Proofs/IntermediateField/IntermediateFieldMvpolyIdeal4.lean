import Proofs.IntermediateField.IntermediateFieldMvpolyComplex

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

def intermediateFieldMvpolyIdealDef_9 : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : ProjVarietyInternal F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.aux_decl_954 x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ HasTrdeg2 F (ProjVarietyInternal.mk X.M I hI hr).auxDef_212 n ∧
        AuxNs5216.algHomDef_82 F (ProjVarietyInternal.mk X.M I hI hr).auxDef_212}.Finite

theorem aux_lem_26441 (dense : AuxNs5216.intermediateFieldDef_24) (component : auxDef_128) : intermediateFieldMvpolyIdealDef_9 := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, aux_sym_6778, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have aux_sym_2202 : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, aux_sym_2202 x hx, hn, aux_sym_6778, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, aux_sym_2202 y hy⟩)

end aux_sym_5167.AuxNs5459
