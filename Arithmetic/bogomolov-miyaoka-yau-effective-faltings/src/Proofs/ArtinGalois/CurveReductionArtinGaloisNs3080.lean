module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart4
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart9
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart19
public import Proofs.ArtinGalois.CurveReductionSumProdMem
public import Proofs.ArtinGalois.CurveReductionArtinGalois1256

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure ArtinGaloisNs3080 (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ submoduleDef_2 F k L x n
  mem : algebraMap K L (h / matrixLinearDef_196 F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem ArtinGaloisNs3080.mul {h h' : K} (hh : R.ArtinGaloisNs3080 F x z m h)
    (hh' : R.ArtinGaloisNs3080 F x z n h') : R.ArtinGaloisNs3080 F x z (m + n) (h * h') := by
  refine ⟨artin_galois_mem_lem_1006 hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / matrixLinearDef_196 F x z ^ (m + n) = h / matrixLinearDef_196 F x z ^ m * (h' / matrixLinearDef_196 F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] [IsGalois F k] [CharZero F] in
variable (F) in
theorem ArtinGaloisNs92.artin_galois_ne_zero_lem_836 (hz : R.ArtinGaloisNs92 (algebraMap K L z)) : Transcendental F z :=
  (matrix_linear_iff_lem_856 k L).1 hz.isSeparating.1

omit [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem ArtinGaloisNs92.matrix_linear_ne_zero_lem_466 (hx : Transcendental F x) (hz : R.ArtinGaloisNs92 (algebraMap K L z)) :
    matrixLinearDef_196 F x z ≠ 0 := by
  intro h0
  have e := artin_galois_eq_lem_6052 k L hx z
  rw [h0, map_zero] at e
  exact (artin_galois_iff_lem_552 (artin_galois_eq_lem_8542 k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
theorem artin_galois_iff_lem_844 (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / matrixLinearDef_196 F x z ^ n ∈ submoduleDef_2 F k L z n ↔ h ∈ submoduleDef_2 F k L x n := by
  rw [artin_galois_iff_lem_2, artin_galois_iff_lem_2, map_div₀, map_pow, artin_galois_eq_lem_6052 k L hx]
  exact (artin_galois_iff_lem_534 (artin_galois_eq_lem_8542 k L hx) (artin_galois_eq_lem_8542 k L hz) n _).symm

theorem ArtinGaloisNs92.artin_galois_eq_lem_3804 (hx : Transcendental F x) (hz : R.ArtinGaloisNs92 (algebraMap K L z))
    (hz' : R.ArtinGaloisNs92 (algebraMap K L z')) :
    R.artinGaloisDef_2 (algebraMap K L (matrixLinearDef_196 F x z)) = R.artinGaloisDef_2 (algebraMap K L (matrixLinearDef_196 F x z')) := by
  have hX := artin_galois_eq_lem_8542 k L hx
  rw [artin_galois_eq_lem_6052 k L hx, artin_galois_eq_lem_6052 k L hx,
    artin_galois_eq_lem_5720 hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.artin_galois_eq_lem_4206 hz'.mem hz'.val_fld_4008, mul_one]

theorem artin_galois_iff_lem_118 (hx : Transcendental F x) (hz : R.ArtinGaloisNs92 (algebraMap K L z))
    (hz' : R.ArtinGaloisNs92 (algebraMap K L z')) {h : K} :
    R.ArtinGaloisNs3080 F x z n h ↔ R.ArtinGaloisNs3080 F x z' n h := by
  have key : algebraMap K L (h / matrixLinearDef_196 F x z ^ n) ∈ R.W ↔ algebraMap K L (h / matrixLinearDef_196 F x z' ^ n) ∈ R.W := by
    simp only [val_iff_lem_396, map_div₀, map_pow, ArtinGaloisNs92.artin_galois_eq_lem_3804 hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem MatrixLinearNs2368.sum_iff_lem_40 {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ submoduleDef_2 F k L x n)
    (ho : R.MatrixLinearNs2368 fun a => algebraMap K L (e a / matrixLinearDef_196 F x z ^ n)) (c : ι → F) :
    R.ArtinGaloisNs3080 F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / matrixLinearDef_196 F x z ^ n = ∑ a, c a • (e a / matrixLinearDef_196 F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (MatrixLinearNs2368.sum_iff_lem_42 ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (MatrixLinearNs2368.sum_iff_lem_42 ho c).2 hc

omit [IsAlgClosed coreArithmeticDef_352] in
theorem ArtinGaloisNs2934.finrank_sum_iff_lem_6 (h : R.ArtinGaloisNs2934 K) (hx : Transcendental F x)
    (hz : R.ArtinGaloisNs92 (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (submoduleDef_2 F k L x n))) F (submoduleDef_2 F k L x n),
      (R.MatrixLinearNs2368 fun a => algebraMap K L ((e a : K) / matrixLinearDef_196 F x z ^ n)) ∧
      ∀ c : Fin (finrank F (submoduleDef_2 F k L x n)) → F,
        R.ArtinGaloisNs3080 F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.artin_galois_ne_zero_lem_836 F
  have hw : matrixLinearDef_196 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.matrix_linear_ne_zero_lem_466 hx)
  have := artin_galois_finite_lem_14 k L hzt n
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h.finrank_eq_of_submodule_lem_30 (submoduleDef_2 F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = matrixLinearDef_196 F x z ^ n * g := fun g => rfl
  have mvpoly_poly_coeff_eq_lem_106 : (submoduleDef_2 F k L z n).map (φ : K →ₗ[F] K) = submoduleDef_2 F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← artin_galois_iff_lem_844 hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / matrixLinearDef_196 F x z ^ n, (artin_galois_iff_lem_844 hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ mvpoly_poly_coeff_eq_lem_106
  have hr : finrank F (submoduleDef_2 F k L z n) = finrank F (submoduleDef_2 F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / matrixLinearDef_196 F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.MatrixLinearNs2368 fun a => algebraMap K L ((e a : K) / matrixLinearDef_196 F x z ^ n) := by
    convert matrix_linear_eq_zero_lem_1192.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => MatrixLinearNs2368.sum_iff_lem_40 (fun a => (e a).2) ho c⟩

theorem ArtinGaloisNs2934.submodule_eq_of_sum_lem_2 (h : R.ArtinGaloisNs2934 K) (hx : Transcendental F x)
    (hz : R.ArtinGaloisNs92 (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ genus k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.ArtinGaloisNs3080 F x z n (e a))
    (hgen : ∀ f, R.ArtinGaloisNs3080 F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span coreArithmeticDef_352 (Set.range fun a => R.combinatoricsGraphDef_30 (algebraMap K L (e a / matrixLinearDef_196 F x z ^ n))) =
      submoduleDef_316 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 (algebraMap K L z)) n := by
  obtain ⟨sp, mvpoly_poly_submodule_exists_lem_6⟩ := h.core_arithmetic_prop_lem_38.artin_galois_exists_lem_100
  have hzt := hz.artin_galois_ne_zero_lem_836 F
  have hw : matrixLinearDef_196 F x z ^ n ≠ 0 := pow_ne_zero _ (hz.matrix_linear_ne_zero_lem_466 hx)
  rw [mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_lem_8620 h.core_arithmetic_prop_lem_38 hz n]
  refine mvpoly_poly_submodule_exists_lem_6.submodule_eq_of_deg_lem h (D := (n : ℤ) • submoduleSuppDef k (algebraMap K L z))
    (E := submoduleDef_2 F k L z n) ?_ (submodule_eq_lem_214 k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := deg_le_lem_34 hz.isSeparating hn hg
    omega
  · exact (artin_galois_iff_lem_844 hx hzt).2 (he i).mem_sections
  · intro f hf h_mem_hyp_3396
    have hf' : f * matrixLinearDef_196 F x z ^ n ∈ submoduleDef_2 F k L x n := by
      rw [← artin_galois_iff_lem_844 hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * matrixLinearDef_196 F x z ^ n / matrixLinearDef_196 F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / matrixLinearDef_196 F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end MatrixLinearNs112

end Arithmetic2.CurveReduction
