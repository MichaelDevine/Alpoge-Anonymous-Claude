module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open SchemesCurvesNs610

private def coreArithmeticDef_1516 {K F G : Type} [Field K] [Field F] [Field G] [Algebra F K] [Algebra G K]
    (A : Subalgebra F K) (S : Subalgebra G K) (h : (A : Set K) = S) : A ≃+* S where
  toFun a := ⟨a, by rw [← SetLike.mem_coe, ← h]; exact a.2⟩
  invFun s := ⟨s, by rw [← SetLike.mem_coe, h]; exact s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem ideal_iff_of_prime_lem_2 {K F G : Type} [Field K] [Field F] [Field G]
    [Algebra F K] [Algebra G K] (A : Subalgebra F K) (S : Subalgebra G K)
    (h : (A : Set K) = S) (q : PrimeSpectrum A) :
    ∃ q' : PrimeSpectrum S, ∀ y : K,
      (∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A) ↔
        (∃ s : S, s ∉ q'.asIdeal ∧ (s : K) * y ∈ S) := by
  let e := coreArithmeticDef_1516 A S h
  refine ⟨⟨q.asIdeal.comap e.symm, Ideal.comap_isPrime _ _⟩, fun y => ?_⟩
  have hm : ∀ z : K, z ∈ A ↔ z ∈ S := fun z => by
    rw [← SetLike.mem_coe, h, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨e s, by simpa [Ideal.mem_comap] using hs, (hm _).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨e.symm s, by simpa [Ideal.mem_comap] using hs, (hm _).2 hy⟩

theorem core_arithmetic_eq_lem_2256 : IsSchemesCurvesEqPred168 := by
  intro h_step_hyp_46194 h_step_hyp_49488 k _ _ V D d j q
  obtain ⟨q', hq'⟩ := ideal_iff_of_prime_lem_2 (K := V.K) (d.idealDef_2.artin_galois_eq_lem_7100 j) _
    (h_step_hyp_46194 k V d.θ d.val_fld_4352 d.prop_fld_1784 j) q
  obtain ⟨x, hx, hreg⟩ := h_step_hyp_49488 k V ⟨j / 2, by have := j.isLt; omega⟩ q'
  exact ⟨x, hx, fun y => (hq' y).trans (hreg y)⟩

end Arithmetic2.V.SchemeSetting
