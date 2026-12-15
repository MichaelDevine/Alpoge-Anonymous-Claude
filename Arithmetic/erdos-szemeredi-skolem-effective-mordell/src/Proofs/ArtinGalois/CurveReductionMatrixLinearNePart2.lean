module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart7
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart7

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

variable {t : L}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
private theorem matrix_linear_ne_zero_lem_824 {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem ArtinGaloisNs1984.deg_eq_lem_112 (ht : R.ArtinGaloisNs1984 t) :
    (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻.degree = (val_iff_lem_160 k t)⁻.degree := by
  rw [finrank_deg_eq_lem_2 ht.transcendental, finrank_deg_eq_lem_2 (matrix_linear_eq_lem_2086 ht.transcendental), ht.finrank_eq]

theorem ArtinGaloisNs1984.artin_galois_mem_lem_162 (ht : R.ArtinGaloisNs1984 t) {m : ℕ} {f : L}
    (hf : f ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻)) : R.combinatoricsGraphDef_30 f ∈ matrixDef_200 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := matrix_linear_ne_zero_lem_824 (matrix_linear_eq_lem_2086 ht.transcendental)
  have h_le_hyp_4824 : R.combinatoricsGraphDef_30 t ≠ 0 := matrix_linear_ne_zero_lem_824 ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [artin_galois_eq_zero_lem_152 hW]
    exact (matrixDef_200 _).zero_mem
  rw [artin_galois_iff_lem_774 matrix_linear_exists_lem_1318] at hf
  rw [artin_galois_iff_lem_774 h_le_hyp_4824]
  refine ⟨ht.artin_galois_mem_lem_1358 hf.1, ?_⟩
  have h2 := ht.core_arithmetic_eq_lem_90.artin_galois_mem_lem_1358 hf.2
  rwa [polynomial_rings_eq_lem_2366 hW (pow_mem ht.core_arithmetic_eq_lem_90.mem m), abs_ne_zero_lem_310, artin_galois_eq_zero_lem_860] at h2

theorem ArtinGaloisNs1984.artin_galois_le_of_finrank_lem_4 (ht : R.ArtinGaloisNs1984 t) : genus coreArithmeticDef_352 MatrixLinearNs380 ≤ genus k L := by
  have core_arithmetic_le_lem_1142 : 0 < (val_iff_lem_160 k t)⁻.degree := deg_lt_lem_38 (matrix_linear_eq_lem_2086 ht.transcendental)
  set m : ℕ := 2 * (genus k L + genus coreArithmeticDef_352 MatrixLinearNs380) with hm
  have hmn : (m : ℤ) ≤ m * (val_iff_lem_160 k t)⁻.degree := le_mul_of_one_le_right (by positivity) core_arithmetic_le_lem_1142
  have hd : (m • (val_iff_lem_160 k t)⁻).degree = m * (val_iff_lem_160 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻).degree = m * (val_iff_lem_160 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.deg_eq_lem_112]
  have hg0 : (0 : ℤ) ≤ genus coreArithmeticDef_352 MatrixLinearNs380 := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ genus k L := Nat.cast_nonneg _
  have matrix_eq_lem_588 : (m : ℤ) = 2 * ((genus k L : ℤ) + genus coreArithmeticDef_352 MatrixLinearNs380) := by rw [hm]; push_cast; ring
  have e := deg_eq_lem_80 (D := m • (val_iff_lem_160 k t)⁻) (by rw [hd]; linarith)
  have artin_galois_le_lem_2990 := deg_eq_lem_80 (D := m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) (by rw [hdb]; linarith)
  have hle : tensorLiouvilleDef_12 (m • (val_iff_lem_160 k t)⁻) ≤ tensorLiouvilleDef_12 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) :=
    ht.finrank_le_of_submodule_lem_6 fun _ hf => ht.artin_galois_mem_lem_162 hf
  have hle' : (tensorLiouvilleDef_12 (m • (val_iff_lem_160 k t)⁻) : ℤ) ≤ tensorLiouvilleDef_12 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at artin_galois_le_lem_2990
  have : (genus coreArithmeticDef_352 MatrixLinearNs380 : ℤ) ≤ genus k L := by linarith
  exact_mod_cast this

theorem ArtinGaloisNs1984.artin_galois_exists_lem_320 (ht : R.ArtinGaloisNs1984 t) (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ matrixDef_200 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻),
      ∃ f ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻), f ∈ R.W ∧ R.combinatoricsGraphDef_30 f = b := by
  have core_arithmetic_le_lem_1142 : 0 < (val_iff_lem_160 k t)⁻.degree := deg_lt_lem_38 (matrix_linear_eq_lem_2086 ht.transcendental)
  refine ⟨2 * genus k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * genus k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (val_iff_lem_160 k t)⁻.degree := le_mul_of_one_le_right (by positivity) core_arithmetic_le_lem_1142
  have hd : (m • (val_iff_lem_160 k t)⁻).degree = m * (val_iff_lem_160 k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻).degree = m * (val_iff_lem_160 k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.deg_eq_lem_112]
  push_cast at hm'
  have e := deg_eq_lem_80 (D := m • (val_iff_lem_160 k t)⁻) (by rw [hd]; linarith)
  have artin_galois_le_lem_2990 := deg_eq_lem_80 (D := m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at artin_galois_le_lem_2990
  have hle : (tensorLiouvilleDef_12 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻) : ℤ) ≤ tensorLiouvilleDef_12 (m • (val_iff_lem_160 k t)⁻) := by linarith
  have hres := ht.artin_galois_eq_of_finrank_submodule_lem (E := matrixDef_200 (m • (val_iff_lem_160 k t)⁻)) (E' := matrixDef_200 (m • (val_iff_lem_160 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t))⁻))
    (fun _ hf => ht.artin_galois_mem_lem_162 hf) (by exact_mod_cast hle)
  rw [← hres, artin_galois_iff_of_submodule_lem_6] at hb
  exact hb

theorem ArtinGaloisNs1984.artin_galois_exists_lem_258 (ht : R.ArtinGaloisNs1984 t) (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380) {b : MatrixLinearNs380}
    (hb : b ∈ artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t)) : ∃ f ∈ artinGaloisDef_962 k t, f ∈ R.W ∧ R.combinatoricsGraphDef_30 f = b := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := matrix_linear_ne_zero_lem_824 (matrix_linear_eq_lem_2086 ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.artin_galois_exists_lem_320 hg
  obtain ⟨m₁, hm₁⟩ := artin_galois_mem_lem_38.mp hb
  obtain ⟨f, hf, h_mem_hyp_3396, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((artin_galois_iff_lem_774 matrix_linear_exists_lem_1318 _).mp hf).1, h_mem_hyp_3396, hfb⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
