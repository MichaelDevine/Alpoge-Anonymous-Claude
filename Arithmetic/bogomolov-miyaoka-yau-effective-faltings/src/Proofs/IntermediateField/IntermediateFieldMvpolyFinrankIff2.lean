import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs3407

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem aux_iff_lem_718 {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem aux_eq_lem_10449 : G U p ∅ = U := by
  ext φ; simp [aux_iff_lem_718]

theorem aux_eq_lem_16660 (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [aux_iff_lem_718, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem linear_map_le_lem_4 [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, aux_iff_lem_718, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem finrank_submodule_eq_lem_4 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem submodule_eq_zero_of_nnreal_lem {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : AuxNs5836 (aux_sym_181 (L := L) (t := t))) (ν : aux_sym_3292 L t → Y → ℝ≥0) :
    aux_sym_2348 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : aux_sym_3292 L t, aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [aux_sym_10069, Finset.univ_eq_empty, aux_sym_1385]
  show aux_sym_181 (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.aux_sym_256

theorem aux_decl_204 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : aux_sym_3292 L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : AuxNs1126 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end AuxNs3407

theorem AuxNs3407 : auxDef_3223 := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).fld_1035
  let F : ι → Submodule Ω Y := fun i => AuxNs3407.G U p {j | i < j}
  have hF : ∀ i, AuxNs1126 ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have h_step_55963 : ∀ i, FiniteDimensional Ω (F i) := fun i => AuxNs3407.aux_decl_204 (hF i)
  have aux_sym_6465 : FiniteDimensional Ω U := AuxNs3407.aux_decl_204 hU
  refine ⟨fun i b => aux_decl_310 (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.aux_sym_8109 ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (AuxNs3407.G U p {j | i < j}) : ℤ) -
          finrank Ω (AuxNs3407.G U p {j | i ≤ j}) := by
      intro i
      have := AuxNs3407.finrank_submodule_eq_lem_4 (F i) (p i)
      rw [AuxNs3407.linear_map_le_lem_4] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (AuxNs3407.G U p {j | i < j}) : ℤ) -
        finrank Ω (AuxNs3407.G U p {j | i ≤ j})) =
        (finrank Ω (AuxNs3407.G U p ∅) : ℤ) - finrank Ω (AuxNs3407.G U p Set.univ) :=
      AuxNs3407.telescope (fun S => (finrank Ω (AuxNs3407.G U p S) : ℤ))
    rw [AuxNs3407.aux_eq_lem_10449, AuxNs3407.aux_eq_lem_16660 hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, aux_sym_2348 (fun b => aux_decl_310 (ν b) (p i) (F i)) ((F i).map (p i)) =
        aux_sym_2348 ν (AuxNs3407.G U p {j | i < j}) - aux_sym_2348 ν (AuxNs3407.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.aux_sym_8109 ν (p i) (F i) (hF i)).2, AuxNs3407.linear_map_le_lem_4]
    have hs := AuxNs3407.telescope (fun S => aux_sym_2348 ν (AuxNs3407.G U p S))
    simp only [← key, AuxNs3407.aux_eq_lem_10449, AuxNs3407.aux_eq_lem_16660 hinj, AuxNs3407.submodule_eq_zero_of_nnreal_lem hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ aux_sym_6589
    have h_step_10959 : φ ∈ F i := AuxNs3407.aux_iff_lem_718.mpr ⟨hφ, aux_sym_6589⟩
    exact ⟨Submodule.mem_map_of_mem h_step_10959, fun b => aux_le_lem_3150 (p i) h_step_10959⟩
  · intro b a ha
    obtain ⟨v, aux_sym_6589, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).linear_map_nnreal_fld_2 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, aux_sym_10642⟩ := AuxNs3407.aux_iff_lem_718.mp aux_sym_6589
    exact ⟨v, hvU, aux_sym_10642, hva, heq⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
