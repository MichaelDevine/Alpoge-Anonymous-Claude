module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly14
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom4

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def aux_decl_252 : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.aux_sym_124 v.embedding (aux_sym_118 j)

variable (η v B) in
def aux_sym_109 (u : K) : ℝ := ⨆ φ : η.aux_decl_252 v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem alg_hom_le_of_ring_hom_complex_lem {φ : K →+* ℂ} (hφ : φ ∈ η.aux_decl_252 v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = aux_sym_118 j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem alg_hom_norm_eq_of_ring_hom_lem {φ : K →+* ℂ} (hφ : φ ∈ η.aux_decl_252 v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (alg_hom_le_of_ring_hom_complex_lem hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem aux_sym_1476 {j : ℕ} (hj : j ≤ B) : η.aux_sym_124 v.embedding (aux_sym_118 j) ⊆ η.aux_decl_252 v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem aeval_eq_lem_43 {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem aux_sym_9016 (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem aux_lem_3895 : (η.aux_decl_252 v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := ring_hom_complex_eq_lem_22 η v.embedding (aux_lem_4352 j)
  exact hφ ▸ Set.finite_range φ

theorem aux_nonempty_lem_76 : (η.aux_decl_252 v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := ring_hom_complex_eq_lem_22 η v.embedding (aux_lem_4352 0)
  have : Nonempty (Fin η.aux_sym_327) := ⟨⟨0, η.aux_lt_lem_2⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (aux_sym_1476 (Nat.zero_le B))

theorem aux_sym_1086 {φ : K →+* ℂ} (hφ : φ ∈ η.aux_decl_252 v B) (u : K) : ‖φ u‖ ≤ η.aux_sym_109 v B u := by
  have := (aux_lem_3895 (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.aux_decl_252 v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem norm_eq_lem_99 (u : K) : ∃ φ ∈ η.aux_decl_252 v B, η.aux_sym_109 v B u = ‖φ u‖ := by
  have := (aux_lem_3895 (η := η) (v := v) (B := B)).to_subtype
  have := (aux_nonempty_lem_76 (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.aux_decl_252 v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem aux_le_lem_63 (u : K) : 0 ≤ η.aux_sym_109 v B u := by
  obtain ⟨φ, -, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem aux_le_lem_8509 (u w : K) : η.aux_sym_109 v B (u + w) ≤ η.aux_sym_109 v B u + η.aux_sym_109 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (aux_sym_1086 hφ u) (aux_sym_1086 hφ w))

omit [NumberField F] in
theorem aux_eq_lem_4080 (c : F) (u : K) : η.aux_sym_109 v B (c • u) = v c * η.aux_sym_109 v B u := by
  have h : ∀ φ : η.aux_decl_252 v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, alg_hom_norm_eq_of_ring_hom_lem φ.2]
  simp only [aux_sym_109, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem aux_le_lem_7651 (u w : K) : η.aux_sym_109 v B (u * w) ≤ η.aux_sym_109 v B u * η.aux_sym_109 v B w := by
  obtain ⟨φ, hφ, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (aux_sym_1086 hφ u) (aux_sym_1086 hφ w) (norm_nonneg _) (aux_le_lem_63 u)

theorem prod_le_of_finset_lem_9 {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.aux_sym_109 v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.aux_sym_109 v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (aux_le_lem_7651 _ _).trans (mul_le_mul_of_nonneg_left ih (aux_le_lem_63 _))

theorem aux_eq_lem_7836 (u : K) (j : ℕ) : η.aux_sym_109 v B (u ^ j) = η.aux_sym_109 v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_1086 hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.norm_eq_lem_99 (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact aux_sym_1086 hφ _

theorem aeval_le_of_poly_coeff_lem_2 {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.aux_sym_109 v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.norm_eq_lem_99 (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := alg_hom_le_of_ring_hom_complex_lem hφ
  rw [he, aeval_eq_lem_43 hσ hT]
  exact norm_eval_le_of_poly_lem_6 ((natDegree_map_le).trans hQ) (fun i ↦ (aux_sym_9016 Q i).trans_le (h i)) j

theorem AuxNs314.coeff_le_lem_31 {u : K} (hu : η.AuxNs314 B u) (i : ℕ) :
    v ((η.polyTraceDef u).coeff i) ≤ normFinsetCoeffDef B * η.aux_sym_327 * η.aux_sym_109 v B u := by
  rw [mul_assoc, ← aux_sym_9016]
  refine norm_coeff_le_of_poly_lem_9 ((natDegree_map_le).trans hu.poly_le_lem_68) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := ring_hom_complex_eq_lem_22 η v.embedding (aux_lem_4352 j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.aux_sym_327, η.aux_sym_109 v B u :=
        Finset.sum_le_sum fun a _ ↦ aux_sym_1086 (aux_sym_1476 hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.aux_sym_327 * η.aux_sym_109 v B u := by simp

theorem AuxNs314.coeff_le_lem_32 {D : ℕ} {u : K} (hu : η.AuxNs314 D u) (hD : η.aux_sym_327 * D ≤ B) (i j : ℕ) :
    v (((η.polyFinsetCoeffDef u).coeff j).coeff i) ≤
      normFinsetCoeffDef B * 2 ^ η.aux_sym_327 * max 1 (η.aux_sym_109 v B u) ^ η.aux_sym_327 := by
  rw [mul_assoc, ← aux_sym_9016]
  have aux_sym_8921 : (((η.polyFinsetCoeffDef u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.poly_coeff_le_lem_28 j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine norm_coeff_le_of_poly_lem_9 aux_sym_8921 (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := ring_hom_complex_eq_lem_22 η v.embedding (aux_lem_4352 k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.aux_sym_109 v B u) := fun a ↦
    (aux_sym_1086 (aux_sym_1476 hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (norm_coeff_le_of_complex_lem _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end aux_sym_5167.aux_sym_3096
