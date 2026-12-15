import Proofs.ArtinGalois.Data2ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_5374 : IsArtinGaloisEqPred2142 := by
  intro ad h_step_hyp_60096 core_arithmetic_eq_lem_17194 core_arithmetic_eq_lem_16174 L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ artin_galois_eq_lem_1764 hA ψ hψ
  have artin_galois_le_lem_818 := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (artin_galois_eq_lem_1764.2 ▸ hA) artin_galois_eq_lem_1764.1
  have key : ψ = (-1 : ℝ) • fun β : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← AbelianHeightsNs22.finrank_matrix_eq_lem hon he, ← artin_galois_eq_lem_1764.2, finrank_span_eq_card artin_galois_eq_lem_1764.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ LinearRecurrenceNs4.convex_measure_mem_lem_12 artin_galois_eq_lem_1764 i)
    have := hB.char
    have hu : IsIntegralExistsPred β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [core_arithmetic_eq_lem_17096, this]
    obtain ⟨-, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_eq_lem_16174 Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := core_arithmetic_ne_zero_lem_70 (IsIntegralExistsPred β.1)
    have h1 : detProdDef (IsIntegralExistsPred β.1) (val_prod_le_lem Q e) (wt (IsIntegralExistsPred β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((core_arithmetic_eq_lem_17194.defect Ω _ r' (IsIntegralExistsPred β.1) _ _ (core_arithmetic_eq_lem_6932 _) fun j => (core_arithmetic_ne_zero_lem_70 j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← matrix_linear_le_lem_512 (core_arithmetic_eq_lem_6932 _) hu a, core_arithmetic_eq_lem_17096, h_step_hyp_60096 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [AbelianHeightsStateNs.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 Ω _ r' (val_prod_le_lem Q e)).2 (IsIntegralExistsPred β.1) (wt (IsIntegralExistsPred β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := core_arithmetic_ne_zero_lem_70 j
      rw [hc]
      exact (IsIntegralExistsPred β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).matrix_prod_eq_lem_10 _ r' e _ hon]
    simp [matrixLinearDef_900, core_arithmetic_eq_lem_17096]
  rw [key, artin_galois_le_lem_818.val_fld_2324.smul _ _ d1, ← d2, artin_galois_eq_lem_1764.2]
  exact ⟨artin_galois_le_lem_818.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end Arithmetic2.Parshin.Data2
