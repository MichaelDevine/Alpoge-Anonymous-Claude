module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AuxNs4306

private def ringHomSubalgebraDef_2 {K F G : Type} [Field K] [Field F] [Field G] [Algebra F K] [Algebra G K]
    (A : Subalgebra F K) (S : Subalgebra G K) (h : (A : Set K) = S) : A ≃+* S where
  toFun a := ⟨a, by rw [← SetLike.mem_coe, ← h]; exact a.2⟩
  invFun s := ⟨s, by rw [← SetLike.mem_coe, h]; exact s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem iff_of_subalgebra_lem_4 {K F G : Type} [Field K] [Field F] [Field G]
    [Algebra F K] [Algebra G K] (A : Subalgebra F K) (S : Subalgebra G K)
    (h : (A : Set K) = S) (q : PrimeSpectrum A) :
    ∃ q' : PrimeSpectrum S, ∀ y : K,
      (∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A) ↔
        (∃ s : S, s ∉ q'.asIdeal ∧ (s : K) * y ∈ S) := by
  let e := ringHomSubalgebraDef_2 A S h
  refine ⟨⟨q.asIdeal.comap e.symm, Ideal.comap_isPrime _ _⟩, fun y => ?_⟩
  have hm : ∀ z : K, z ∈ A ↔ z ∈ S := fun z => by
    rw [← SetLike.mem_coe, h, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨e s, by simpa [Ideal.mem_comap] using hs, (hm _).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨e.symm s, by simpa [Ideal.mem_comap] using hs, (hm _).2 hy⟩

theorem aux_lem_3063 : auxDef_5533 := by
  intro h_step_40785 h_step_43811 k _ _ V D d j q
  obtain ⟨q', hq'⟩ := iff_of_subalgebra_lem_4 (K := V.K) (d.aux_sym_163.aux_sym_7565 j) _
    (h_step_40785 k V d.θ d.fld_1915 d.intermediate_field_fld_4 j) q
  obtain ⟨x, hx, hreg⟩ := h_step_43811 k V ⟨j / 2, by have := j.isLt; omega⟩ q'
  exact ⟨x, hx, fun y => (hq' y).trans (hreg y)⟩

end aux_sym_5167.V.aux_sym_956
