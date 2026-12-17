module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe19
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

variable {t : L}

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
private theorem aux_ne_zero_lem_1125 {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem AuxNs4300.aux_eq_lem_14262 (ht : R.AuxNs4300 t) :
    (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻.degree = (aux_sym_3308 k t)⁻.degree := by
  rw [finrank_eq_lem_58 ht.transcendental, finrank_eq_lem_58 (aux_lem_4948 ht.transcendental), ht.finrank_eq]

theorem AuxNs4300.aux_mem_lem_309 (ht : R.AuxNs4300 t) {m : ℕ} {f : L}
    (hf : f ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻)) : R.aux_sym_269 f ∈ aux_sym_2217 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) := by
  have aux_sym_9449 : t ≠ 0 := aux_ne_zero_lem_1125 (aux_lem_4948 ht.transcendental)
  have h_step_17426 : R.aux_sym_269 t ≠ 0 := aux_ne_zero_lem_1125 ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [aux_eq_zero_lem_384 hW]
    exact (aux_sym_2217 _).zero_mem
  rw [aux_iff_lem_1857 aux_sym_9449] at hf
  rw [aux_iff_lem_1857 h_step_17426]
  refine ⟨ht.aux_mem_lem_2701 hf.1, ?_⟩
  have h2 := ht.aux_decl_130.aux_mem_lem_2701 hf.2
  rwa [aux_eq_lem_5377 hW (pow_mem ht.aux_decl_130.mem m), aux_eq_lem_15916, aux_eq_lem_14107] at h2

theorem AuxNs4300.aux_le_lem_6016 (ht : R.AuxNs4300 t) : aux_sym_2928 aux_sym_1352 aux_sym_1288 ≤ aux_sym_2928 k L := by
  have aux_sym_1930 : 0 < (aux_sym_3308 k t)⁻.degree := aux_lt_lem_1131 (aux_lem_4948 ht.transcendental)
  set m : ℕ := 2 * (aux_sym_2928 k L + aux_sym_2928 aux_sym_1352 aux_sym_1288) with hm
  have hmn : (m : ℤ) ≤ m * (aux_sym_3308 k t)⁻.degree := le_mul_of_one_le_right (by positivity) aux_sym_1930
  have hd : (m • (aux_sym_3308 k t)⁻).degree = m * (aux_sym_3308 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻).degree = m * (aux_sym_3308 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.aux_eq_lem_14262]
  have hg0 : (0 : ℤ) ≤ aux_sym_2928 aux_sym_1352 aux_sym_1288 := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ aux_sym_2928 k L := Nat.cast_nonneg _
  have aux_sym_2239 : (m : ℤ) = 2 * ((aux_sym_2928 k L : ℤ) + aux_sym_2928 aux_sym_1352 aux_sym_1288) := by rw [hm]; push_cast; ring
  have e := aux_eq_lem_11697 (D := m • (aux_sym_3308 k t)⁻) (by rw [hd]; linarith)
  have aux_sym_8738 := aux_eq_lem_11697 (D := m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) (by rw [hdb]; linarith)
  have hle : aux_sym_284 (m • (aux_sym_3308 k t)⁻) ≤ aux_sym_284 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) :=
    ht.finrank_le_of_submodule_lem_5 fun _ hf => ht.aux_mem_lem_309 hf
  have hle' : (aux_sym_284 (m • (aux_sym_3308 k t)⁻) : ℤ) ≤ aux_sym_284 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at aux_sym_8738
  have : (aux_sym_2928 aux_sym_1352 aux_sym_1288 : ℤ) ≤ aux_sym_2928 k L := by linarith
  exact_mod_cast this

theorem AuxNs4300.aux_eq_lem_5306 (ht : R.AuxNs4300 t) (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ aux_sym_2217 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻),
      ∃ f ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻), f ∈ R.W ∧ R.aux_sym_269 f = b := by
  have aux_sym_1930 : 0 < (aux_sym_3308 k t)⁻.degree := aux_lt_lem_1131 (aux_lem_4948 ht.transcendental)
  refine ⟨2 * aux_sym_2928 k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * aux_sym_2928 k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (aux_sym_3308 k t)⁻.degree := le_mul_of_one_le_right (by positivity) aux_sym_1930
  have hd : (m • (aux_sym_3308 k t)⁻).degree = m * (aux_sym_3308 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻).degree = m * (aux_sym_3308 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.aux_eq_lem_14262]
  push_cast at hm'
  have e := aux_eq_lem_11697 (D := m • (aux_sym_3308 k t)⁻) (by rw [hd]; linarith)
  have aux_sym_8738 := aux_eq_lem_11697 (D := m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at aux_sym_8738
  have hle : (aux_sym_284 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻) : ℤ) ≤ aux_sym_284 (m • (aux_sym_3308 k t)⁻) := by linarith
  have hres := ht.eq_of_finrank_submodule_lem (E := aux_sym_2217 (m • (aux_sym_3308 k t)⁻)) (E' := aux_sym_2217 (m • (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻))
    (fun _ hf => ht.aux_mem_lem_309 hf) (by exact_mod_cast hle)
  rw [← hres, iff_of_submodule_lem_20] at hb
  exact hb

theorem AuxNs4300.aux_eq_lem_4499 (ht : R.AuxNs4300 t) (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288) {b : aux_sym_1288}
    (hb : b ∈ valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t)) : ∃ f ∈ valuationSubalgebraDef k t, f ∈ R.W ∧ R.aux_sym_269 f = b := by
  have aux_sym_9449 : t ≠ 0 := aux_ne_zero_lem_1125 (aux_lem_4948 ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.aux_eq_lem_5306 hg
  obtain ⟨m₁, hm₁⟩ := aux_iff_lem_84.mp hb
  obtain ⟨f, hf, h_step_44254, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((aux_iff_lem_1857 aux_sym_9449 _).mp hf).1, h_step_44254, hfb⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
