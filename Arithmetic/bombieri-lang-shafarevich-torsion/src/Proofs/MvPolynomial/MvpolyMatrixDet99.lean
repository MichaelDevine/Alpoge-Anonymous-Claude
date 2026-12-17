module
public import Proofs.Convex.ConvexDerivationMvpolyMem
public import Proofs.MvPolynomial.MvpolyIdealRingHom6
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

private def algHomSubalgebraDef_5 (g M : ℕ) : Subalgebra ℚ (aux_sym_765 g) where
  carrier := {F | algebraMap (aux_sym_765 g) (aux_sym_10545 g) F ∈ subfieldDef_14 g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (aux_sym_765 g) (aux_sym_10545 g) (a * b) ∈ subfieldDef_14 g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (aux_sym_765 g) (aux_sym_10545 g) (a + b) ∈ subfieldDef_14 g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (aux_sym_765 g) (aux_sym_10545 g) (algebraMap ℚ (aux_sym_765 g) q) ∈ subfieldDef_14 g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem det_mem_of_matrix_subfield_lem {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem aux_subset_lem_79 (h : auxDef_2144 g M) :
    (subalgebraDef_12 g M : Set (aux_sym_10545 g)) ⊆ subfieldDef_14 g M := by
  obtain ⟨-, -, -, -, aux_sym_6778, -, -, h_step_3470, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := aux_ne_zero_lem_522 h_step_3470
  obtain ⟨D, -, h_step_54662, hchain⟩ := derivation_sum_eq_lem aux_sym_6778 hf₀
  have hgen : ∀ o : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M)), algebraMap (aux_sym_765 g) (aux_sym_10545 g)
      (o.elim (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M))
        (Sum.elim (aux_sym_3115 M) (Sum.elim (auxDef_10476 M) (matrixDetDef_33 M)))) ∈ subfieldDef_14 g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : aux_sym_7552 g M ≤ algHomSubalgebraDef_5 g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : optionDef_95 g → aux_sym_765 g := Function.update (fun s => aux_sym_3115 M (f s)) i F
    have hF' : ∀ s, algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F' s) ∈ subfieldDef_14 g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (aux_sym_765 g) (aux_sym_10545 g) (cardDef_99 F') ∈ subfieldDef_14 g M
    rw [← matrix_det_lem_38]
    have h_step_47478 : (Matrix.of fun a j : optionDef_95 g =>
        aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F' j))) =
        (Matrix.of fun a k : optionDef_95 g => aux_sym_2545 a (algHomDef_40 M (f₀ k))) *
          Matrix.of fun k j : optionDef_95 g => D k (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [h_step_47478, Matrix.det_mul]
    refine mul_mem ?_ (det_mem_of_matrix_subfield_lem _ _ fun k j => h_step_54662 k _ (hF' j))
    rw [show (Matrix.of fun a k : optionDef_95 g => aux_sym_2545 a (algHomDef_40 M (f₀ k))) =
      Matrix.of fun a k => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (aux_sym_3115 M (f₀ k))) from rfl,
      matrix_det_lem_38]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem aux_lem_28902 : subfieldDef_6 := by
  intro g M h x hx
  have hK : subfieldDef_2 g M ≤ subfieldDef_14 g M :=
    Subfield.closure_le.mpr (aux_subset_lem_79 h)
  have aux_sym_5060 : subfieldDef_14 g M ≤
      (Subfield.closure (Set.range fun o => aux_sym_10183 g M (.inl o))).comap (localizationRingHomDef_4 g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change localizationRingHomDef_4 g (algHomComplexOptionDef g M o) ∈ Subfield.closure (Set.range fun o => aux_sym_10183 g M (.inl o))
    rw [eq_of_option_lem_68]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact aux_sym_5060 (hK hx)

end aux_sym_5167.aux_sym_6953.AuxNs5683
