import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.TensorLiouville.CoreArithmeticNs3588ConvexMeasure2
import Proofs.CoreArithmetic.CoreArithmeticNs3588CoreArithmeticNs782

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open CoreArithmeticNs3588

theorem core_arithmetic_eq_lem_8652 (_h : CoreArithmeticStruct272) : PolynomialRingsStruct176 := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, linear_recurrence_exists_lem⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : IsCoreArithmeticExistsPred500 Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, h_step_hyp_9174, hM, hmax⟩ := val_exists_lem_2 Γ hΓ
  have hE := core_arithmetic_prop_lem_2984 hM hmax
  let W : ValuationSubring K :=
    { matrix_linear_prop_of_mvpoly_poly_lem_2 M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (matrix_linear_prop_of_mvpoly_poly_lem_2 M).zero_mem
        · exact val hE x0 }
  have h_step_hyp_32752 : R ≤ W.toSubring := fun a ha => core_arithmetic_mem_lem_390 (h_step_hyp_9174 ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => polynomial_rings_eq_lem_74 hM ⟨a.1, a.2⟩
      map_one' := (polynomial_rings_eq_lem_74 hM).map_one
      map_mul' := fun a b => (polynomial_rings_eq_lem_74 hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (polynomial_rings_eq_lem_74 hM).map_zero
      map_add' := fun a b => (polynomial_rings_eq_lem_74 hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, h_step_hyp_32752, ψ', fun a => combinatorics_graph_eq_lem_4398 hM (h_step_hyp_9174 ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := CoreArithmeticNs3588.core_arithmetic_eq_lem_236 hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (matrix_linear_ne_zero_lem_146 c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end Arithmetic2.CoreArithmeticNs50
