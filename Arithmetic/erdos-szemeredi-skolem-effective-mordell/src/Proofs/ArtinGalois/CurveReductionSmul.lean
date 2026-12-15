module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs3080
public import Proofs.ArtinGalois.CurveReductionWittSubspaceEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem ArtinGaloisNs3080.smul {x z h : K} {n : ℕ} (hh : R.ArtinGaloisNs3080 F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.ArtinGaloisNs3080 F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem artin_galois_iff_lem_270 (hx : Transcendental F x) : matrixLinearDef_196 F x x = 1 :=
  (algebraMap K L).injective (by
    rw [artin_galois_eq_lem_6052 k L hx, artin_galois_eq_lem_9070 (artin_galois_eq_lem_8542 k L hx), map_one])

theorem artin_galois_iff_lem_886 (hx : Transcendental F x) {h : K} :
    R.ArtinGaloisNs3080 F x x n h ↔ h ∈ submoduleDef_2 F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / matrixLinearDef_196 F x x ^ n = h := by rw [artin_galois_iff_lem_270 k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem MatrixLinearNs2368.artin_galois_iff_lem_886 (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = submoduleDef_2 F k L x n)
    (ho : R.MatrixLinearNs2368 fun a => algebraMap K L (e a)) {h : K} :
    R.ArtinGaloisNs3080 F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / matrixLinearDef_196 F x x ^ n = g := fun g =>
    by rw [artin_galois_iff_lem_270 k L hx, one_pow, div_one]
  have matrix_linear_eq_zero_lem_1192 : ∀ a, e a ∈ submoduleDef_2 F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.MatrixLinearNs2368 fun a => algebraMap K L (e a / matrixLinearDef_196 F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (MatrixLinearNs2368.sum_iff_lem_40 matrix_linear_eq_zero_lem_1192 ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (MatrixLinearNs2368.sum_iff_lem_40 matrix_linear_eq_zero_lem_1192 ho' c).2 hc

variable [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

theorem IsFrame.coeff_iff_of_deg_lem_4 (hx : Transcendental F x)
    (hz : R.ArtinGaloisNs92 (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.IsFrame (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.ArtinGaloisNs92 (algebraMap K L u)) (hy : R.artinGaloisDef_2 (algebraMap K L y) = 1)
    (hh : h ∈ submoduleDef_2 F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * matrixLinearDef_196 F x u ^ n = h * y) :
    R.ArtinGaloisNs3080 F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [artin_galois_iff_lem_118 hx hz hu]
  have hd : matrixLinearDef_196 F x u ^ n ≠ 0 := pow_ne_zero _ (hu.matrix_linear_ne_zero_lem_466 hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / matrixLinearDef_196 F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have core_arithmetic_eq_lem_15176 : algebraMap K L (h / matrixLinearDef_196 F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, val_iff_lem_396, val_iff_lem_396, map_div₀, hy, div_one]
  rw [← hf.coeff_iff_of_deg_lem_2 hA, ← core_arithmetic_eq_lem_15176]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem ArtinGaloisNs3080.artin_galois_mem_lem_546 {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp)
    (hg : R.ArtinGaloisNs20) (hx : Transcendental F x) (hz : R.ArtinGaloisNs92 (algebraMap K L z)) {h : K}
    (hh : R.ArtinGaloisNs3080 F x z n h) :
    algebraMap K L (h / matrixLinearDef_196 F x z ^ n) ∈ submoduleDef_316 k (algebraMap K L z) n ∧
      R.combinatoricsGraphDef_30 (algebraMap K L (h / matrixLinearDef_196 F x z ^ n)) ∈ submoduleDef_316 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / matrixLinearDef_196 F x z ^ n) ∈ submoduleDef_316 k (algebraMap K L z) n :=
    (artin_galois_iff_lem_844 hx (hz.artin_galois_ne_zero_lem_836 F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8620 hg hz n]
  exact mvpoly_poly_submodule_exists_lem_6 _ _ h1

end MatrixLinearNs112

end Arithmetic2.CurveReduction
