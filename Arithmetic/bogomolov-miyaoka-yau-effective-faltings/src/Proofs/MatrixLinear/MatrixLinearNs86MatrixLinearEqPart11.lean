import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem matrix_linear_eq_lem_12690 : IsMatrixLinearEqPred1554 := by
  intro cl artin_galois_le_lem_818 L ι _ S n z Y π D e r q hn hY hG ap hD he hq
  obtain ⟨-, matrix_linear_eq_lem_2250, ge, -, -, sec, -⟩ := artin_galois_le_lem_818.skel L S
  have sh : ∀ β ∈ S.convexMeasureDef_14, ∀ i f, Y.G β (i - n) f → β.2.suppSumProdDef i (f β.1 * S.gen β ^ n) := fun β hβ i f h => by
    refine β.2.sum_mem_lem_1812 (le_of_eq ?_) (β.2.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((hG _ _ _).1 h) (Or.inr le_rfl))
    rw [β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 (ge β).1, (ge β).2, matrix_linear_eq_lem_2250, if_pos hβ]
    ring
  have s0 : ∀ β ∈ S.convexMeasureDef_14, ∀ f, Y.G β (-n) f → β.2.suppSumProdDef 0 (f β.1 * S.gen β ^ n) := fun β hβ f h =>
    sh β hβ 0 f (by simpa using h)
  let Γ : Submodule L (∀ i, S.K i) :=
    { carrier := {f | (∀ β ∈ S.convexMeasureDef_14, Y.G β (-n) f) ∧ ∀ β ∈ S.convexMeasureDef_14,
        β.2.val (f β.1 * S.gen β ^ n) = (-1) ^ n * (S.matrix_linear_eq_lem_3368 β).2.val (f (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ n)}
      zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun β _ => by
        simp [(Place.matrix_linear_iff_lem_4 _ cl (Place.matrix_linear_le_lem_2294 _ 0)).2 (Place.matrix_linear_le_lem_2294 _ 1)]⟩
      add_mem' := fun {f g} hf hg => ⟨fun β hβ l hl => by rw [map_add, hf.1 β hβ l hl, hg.1 β hβ l hl, add_zero],
        fun β hβ => by
          have a := fun γ hγ => Place.artin_galois_mem_lem_22 _ cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (s0 γ hγ f (hf.1 γ hγ))
            (s0 γ hγ g (hg.1 γ hγ))
          rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, a β hβ, a _ (S.artin_galois_ne_zero_lem_92.2 hβ), hf.2 β hβ, hg.2 β hβ,
            mul_add]⟩
      smul_mem' := fun c f hf => ⟨fun β hβ l hl => by rw [map_smul, hf.1 β hβ l hl, smul_zero], fun β hβ => by
        have a := fun γ hγ => Place.val_eq_of_prime_spectrum_ideal_lem _ cl c (s0 γ hγ f (hf.1 γ hγ))
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, a β hβ, a _ (S.artin_galois_ne_zero_lem_92.2 hβ),
          hf.2 β hβ, mul_left_comm]⟩ }
  have mem : ∀ (E : ∀ i, SchemesCurvesNs8 L (S.K i)) f, (∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0) →
      (f ∈ S.CoreArithmeticStepNs2 n E ↔ f ∈ Γ ∧ ∀ β ∉ S.convexMeasureDef_14, Y.G β (-E β.1 β.2) f) := fun E f hE => by
    rw [sec n E f hE]
    simp only [artin_galois_iff_lem_136 cl, Finsupp.add_apply, Finsupp.smul_apply, matrix_linear_eq_lem_2250]
    refine ⟨fun h => ⟨⟨fun β hβ => (hG _ _ _).2 ?_, h.2⟩, fun β hβ => (hG _ _ _).2 ?_⟩, fun h => ⟨fun i P => ?_, h.1.2⟩⟩
    · simpa [hβ, hE β hβ] using h.1 β.1 β.2
    · simpa [hβ] using h.1 β.1 β.2
    · split_ifs with c
      · simpa [hE _ c] using (hG _ _ _).1 (h.1.1 _ c)
      · simpa using (hG _ _ _).1 (h.2 _ c)
  refine ⟨Γ, hn, hD.1, hD.2.1, fun f h => ⟨fun β hβ l hl => h β hβ l (by omega), fun β hβ => ?_⟩, fun f h => h.1, hq.1,
    fun f => by simpa [hq.2] using mem 0 f (by simp), fun x hx j => ?_, fun v => ?_⟩
  · have a := fun γ hγ => (Place.matrix_linear_iff_lem_4 _ cl (Place.sum_mem_lem_1812 _ zero_le_one (sh γ hγ 1 f (h γ hγ)))).2
      (sh γ hγ 1 f (h γ hγ))
    rw [a β hβ, a _ (S.artin_galois_ne_zero_lem_92.2 hβ), mul_zero]
  · obtain ⟨h1, h2⟩ := (mem _ _ fun β hβ => by
      rw [core_arithmetic_eq_lem_2342, if_neg fun c : π x = β => hD.2.1 x hx (c ▸ hβ)]).1 (he x hx j).1
    refine ⟨h1, fun β hβ i => ?_⟩
    by_cases h : β = π x
    · simp [h, hY, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact h2 β hβ _ (by rw [core_arithmetic_eq_lem_2342, if_neg (Ne.symm h), matrix_linear_eq_lem_8260]; omega)
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by convert hQ y.1.1)⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
