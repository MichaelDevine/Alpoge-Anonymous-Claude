import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1514

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem submodule_iff_lem_66 {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem artin_galois_eq_zero_lem_598 : G U p ∅ = U := by
  ext φ; simp [submodule_iff_lem_66]

theorem submodule_abs_le_lem_60 (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [submodule_iff_lem_66, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem abs_le_lem_1362 [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, submodule_iff_lem_66, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem finrank_submodule_eq_lem_10 (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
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

theorem artin_galois_prop_lem_1338 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t))) (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [convex_measure_eq_lem_7024, Finset.univ_eq_empty, matrix_linear_eq_zero_lem_146]
  show integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.mvpoly_poly_eq_lem_20

theorem deriv_eq_lem_6 {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : MatrixLinearLocalNs ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end ArtinGaloisNs1514

theorem ArtinGaloisNs1514 : IsArtinGaloisEqPred514 := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).val_fld_2324
  let F : ι → Submodule Ω Y := fun i => ArtinGaloisNs1514.G U p {j | i < j}
  have hF : ∀ i, MatrixLinearLocalNs ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have h_diff_hyp_104 : ∀ i, FiniteDimensional Ω (F i) := fun i => ArtinGaloisNs1514.deriv_eq_lem_6 (hF i)
  have prop_fld_1338 : FiniteDimensional Ω U := ArtinGaloisNs1514.deriv_eq_lem_6 hU
  refine ⟨fun i b => coreArithmeticDef_68 (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.schemes_curves_prop_lem_1224 ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (ArtinGaloisNs1514.G U p {j | i < j}) : ℤ) -
          finrank Ω (ArtinGaloisNs1514.G U p {j | i ≤ j}) := by
      intro i
      have := ArtinGaloisNs1514.finrank_submodule_eq_lem_10 (F i) (p i)
      rw [ArtinGaloisNs1514.abs_le_lem_1362] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (ArtinGaloisNs1514.G U p {j | i < j}) : ℤ) -
        finrank Ω (ArtinGaloisNs1514.G U p {j | i ≤ j})) =
        (finrank Ω (ArtinGaloisNs1514.G U p ∅) : ℤ) - finrank Ω (ArtinGaloisNs1514.G U p Set.univ) :=
      ArtinGaloisNs1514.telescope (fun S => (finrank Ω (ArtinGaloisNs1514.G U p S) : ℤ))
    rw [ArtinGaloisNs1514.artin_galois_eq_zero_lem_598, ArtinGaloisNs1514.submodule_abs_le_lem_60 hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) (p i) (F i)) ((F i).map (p i)) =
        submoduleDef_78 ν (ArtinGaloisNs1514.G U p {j | i < j}) - submoduleDef_78 ν (ArtinGaloisNs1514.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.schemes_curves_prop_lem_1224 ν (p i) (F i) (hF i)).2, ArtinGaloisNs1514.abs_le_lem_1362]
    have hs := ArtinGaloisNs1514.telescope (fun S => submoduleDef_78 ν (ArtinGaloisNs1514.G U p S))
    simp only [← key, ArtinGaloisNs1514.artin_galois_eq_zero_lem_598, ArtinGaloisNs1514.submodule_abs_le_lem_60 hinj, ArtinGaloisNs1514.artin_galois_prop_lem_1338 hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ core_arithmetic_eq_lem_15176
    have h_step_hyp_12420 : φ ∈ F i := ArtinGaloisNs1514.submodule_iff_lem_66.mpr ⟨hφ, core_arithmetic_eq_lem_15176⟩
    exact ⟨Submodule.mem_map_of_mem h_step_hyp_12420, fun b => matrix_linear_le_lem_744 (p i) h_step_hyp_12420⟩
  · intro b a ha
    obtain ⟨v, core_arithmetic_eq_lem_15176, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).prop_fld_1910 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, abs_sum_le_lem_246⟩ := ArtinGaloisNs1514.submodule_iff_lem_66.mp core_arithmetic_eq_lem_15176
    exact ⟨v, hvU, abs_sum_le_lem_246, hva, heq⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
