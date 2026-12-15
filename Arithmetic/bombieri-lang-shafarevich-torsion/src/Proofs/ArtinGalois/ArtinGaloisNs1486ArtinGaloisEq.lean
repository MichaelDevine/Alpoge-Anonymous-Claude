import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1486
open IntermediateField Set
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
theorem artin_galois_eq_lem_2626 {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem polynomial_rings_mem_lem_276 {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem artin_galois_eq_lem_6502 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (jac : UniformPoints2.MvpolyPolyMatrixStruct36) (artin_galois_eq_lem_6422 : UniformPoints2.IsValNePred2) (core_arithmetic_eq_lem_1284 : UniformPoints2.IsValExistsPred46) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) : UniformPoints2.IsPolynomialRingsExistsPred170 := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ x top ac o matrix_linear_le_lem_2338
  have t := fun b => artin_galois_eq_lem_2626 top o (matrix_linear_le_lem_2338 b).1
  have j := fun b => jac k K fg σ z D polynomial_rings_iff_lem_218 ι _ (t b) ac (matrix_linear_le_lem_2338 b).2
  refine ⟨fun O b ⟨_, h, u, i, val_iff_lem_160, hu⟩ => ?_, fun m g h => UniformBounds.submodule_iff_lem_30.2 fun O IsConvexMeasureLePred102 => ?_⟩
  · obtain ⟨J, Δ, galois_mem_lem, v, tb⟩ := j b O (val_abs_ne_zero_lem_4 k K fg σ O u i val_iff_lem_160).1.2 h
    exact ⟨J, artin_galois_eq_lem_6422 k K fg σ z D polynomial_rings_iff_lem_218 ι _ (t b) J Δ O u i galois_mem_lem tb h v val_iff_lem_160 hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (polynomial_rings_mem_lem_276 O _ (matrix_linear_le_lem_2338 b).1).2 (hb l)
  obtain ⟨J, Δ, galois_mem_lem, v, tb⟩ := j b O IsConvexMeasureLePred102.2 mem
  have n := pow_ne_zero m ((matrixLinearDef_1116 k K fg σ _ tb).2 z D polynomial_rings_iff_lem_218).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (polynomial_rings_mem_lem_276 O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, val_iff_lem_160, hu, m', v', q'⟩ := core_arithmetic_eq_lem_1284 k K fg σ z D polynomial_rings_iff_lem_218 ι _ (t b) Δ galois_mem_lem.1 _ ⟨O, IsConvexMeasureLePred102.2, mem, v, q⟩
  have := ((core_arithmetic_eq_lem_4714 k K fg σ z D polynomial_rings_iff_lem_218 O' _ (val_abs_ne_zero_lem_4 k K fg σ O' u i val_iff_lem_160).1.2 (artin_galois_eq_lem_6422 k K fg σ z D polynomial_rings_iff_lem_218 ι _ (t b) J Δ O' u i galois_mem_lem tb m' v' val_iff_lem_160 hu)).2.1 m g 1).1
    (h O' b ⟨(matrix_linear_le_lem_2338 b).1, m', u, i, val_iff_lem_160, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((polynomial_rings_mem_lem_276 O' g n).2 this)
end UniformPoints2.ArtinGaloisNs1486
