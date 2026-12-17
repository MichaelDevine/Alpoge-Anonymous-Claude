module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace81
public import Proofs.IntermediateField.IntermediateFieldPolyComplexLe

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem complex_norm_le_lem_156 {D n : ℕ} {u : K} (hu : η.AuxNs314 D u) (hn : η.aux_sym_327 ≤ n) :
    ∃ (z : Fin η.aux_sym_327 → ℂ) (a₀ : Fin η.aux_sym_327), η.aux_sym_109 v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.aux_sym_327 → ∀ M : ℝ, (∀ i, v ((η.polyTraceDef (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.norm_eq_lem_99 (v := v) (B := B) u
  have hmem := hφ₀
  simp only [aux_decl_252, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, aux_sym_1391, h_step_53571⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := ring_hom_complex_eq_lem_22 η v.embedding (aux_lem_4352 j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ h_step_53571
  have h_step_31441 : ∀ a, φ a ∈ η.aux_decl_252 v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 aux_sym_1391) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact aux_sym_1086 (h_step_31441 a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.polyTraceDef (u ^ (j + 1))).map v.embedding).eval (aux_sym_118 j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have aux_sym_8921 : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine norm_eval_le_of_poly_lem_6 ((natDegree_map_le).trans (hb.poly_le_lem_68.trans aux_sym_8921)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem le_of_coeff_lem_9 {D n : ℕ} {u : K} (hu : η.AuxNs314 D u) (hn : η.aux_sym_327 ≤ n) {A : ℝ}
    (h : ∀ j, j < η.aux_sym_327 → ∀ i, v ((η.polyTraceDef (u ^ (j + 1))).coeff i) ≤ A) :
    η.aux_sym_109 v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := complex_norm_le_lem_156 (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.aux_lt_lem_2 0)
  rw [hsup]
  refine (norm_card_le_of_complex_lem_16 z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem le_of_coeff_lem_3 {D n : ℕ} {u : K} (hu : η.AuxNs314 D u) (hn : η.aux_sym_327 ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.aux_sym_327 → ∀ i, v ((η.polyTraceDef (u ^ (j + 1))).coeff i) ≤ δ * η.aux_sym_109 v B u ^ j) :
    η.aux_sym_109 v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := complex_norm_le_lem_156 (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.aux_lt_lem_2 0).trans (by simp))
  rw [hsup]
  refine (norm_card_le_of_complex_lem_22 z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.aux_sym_327 := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end aux_sym_5167.aux_sym_3096
