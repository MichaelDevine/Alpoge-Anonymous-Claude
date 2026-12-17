module
public import Proofs.Galois.GaloisIntermediateFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem AuxNs6697.smul {x z h : K} {n : ℕ} (hh : R.AuxNs6697 F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.AuxNs6697 F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [aux_sym_6047 k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem aux_eq_lem_5508 (hx : Transcendental F x) : aux_sym_1376 F x x = 1 :=
  (algebraMap K L).injective (by
    rw [alg_hom_eq_lem_232 k L hx, aux_eq_lem_14274 (alg_hom_lem_174 k L hx), map_one])

theorem alg_hom_iff_lem_71 (hx : Transcendental F x) {h : K} :
    R.AuxNs6697 F x x n h ↔ h ∈ aux_decl_58 F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / aux_sym_1376 F x x ^ n = h := by rw [aux_eq_lem_5508 k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem AuxNs5679.alg_hom_iff_lem_71 (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = aux_decl_58 F k L x n)
    (ho : R.AuxNs5679 fun a => algebraMap K L (e a)) {h : K} :
    R.AuxNs6697 F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / aux_sym_1376 F x x ^ n = g := fun g =>
    by rw [aux_eq_lem_5508 k L hx, one_pow, div_one]
  have aux_sym_7719 : ∀ a, e a ∈ aux_decl_58 F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.AuxNs5679 fun a => algebraMap K L (e a / aux_sym_1376 F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (AuxNs5679.alg_hom_sum_iff_lem aux_sym_7719 ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (AuxNs5679.alg_hom_sum_iff_lem aux_sym_7719 ho' c).2 hc

variable [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

theorem AuxNs564.alg_hom_coeff_iff_of_poly_lem_3 (hx : Transcendental F x)
    (hz : R.AuxNs456 (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.AuxNs564 (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.AuxNs456 (algebraMap K L u)) (hy : R.valuationDef (algebraMap K L y) = 1)
    (hh : h ∈ aux_decl_58 F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * aux_sym_1376 F x u ^ n = h * y) :
    R.AuxNs6697 F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [iff_of_alg_hom_lem_7 hx hz hu]
  have hd : aux_sym_1376 F x u ^ n ≠ 0 := pow_ne_zero _ (hu.aux_ne_zero_lem_641 hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / aux_sym_1376 F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have aux_sym_6589 : algebraMap K L (h / aux_sym_1376 F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, aux_iff_lem_1694, aux_iff_lem_1694, map_div₀, hy, div_one]
  rw [← hf.alg_hom_coeff_iff_of_poly_lem hA, ← aux_sym_6589]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem AuxNs6697.alg_hom_mem_lem_22 {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288} (aux_sym_2720 : R.AuxNs2483 sp)
    (hg : R.AuxNs168) (hx : Transcendental F x) (hz : R.AuxNs456 (algebraMap K L z)) {h : K}
    (hh : R.AuxNs6697 F x z n h) :
    algebraMap K L (h / aux_sym_1376 F x z ^ n) ∈ submoduleDef_147 k (algebraMap K L z) n ∧
      R.aux_sym_269 (algebraMap K L (h / aux_sym_1376 F x z ^ n)) ∈ submoduleDef_147 aux_sym_1352 (R.aux_sym_269 (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / aux_sym_1376 F x z ^ n) ∈ submoduleDef_147 k (algebraMap K L z) n :=
    (aux_iff_lem_2018 hx (hz.of_alg_hom_lem_211 F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [aux_sym_2720.aux_eq_lem_13526 hg hz n]
  exact aux_sym_2720 _ _ h1

end AuxNs353

end aux_sym_5167.aux_sym_3096
