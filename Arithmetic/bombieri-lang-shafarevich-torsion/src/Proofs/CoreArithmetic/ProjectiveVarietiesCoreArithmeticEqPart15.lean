import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisNs1974SumProd10
import Proofs.MatrixLinear.MatrixLinearNs1214ComplexAnalyticEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1352Ext

set_option autoImplicit false
namespace ProjectiveVarieties
open SmoothHypersurfaces ArtinGaloisNs1974 MatrixLinearNs1214
theorem core_arithmetic_eq_lem_5820 : CoreArithmeticNs14 → MatrixLinearStruct172 := by
  intro o k K _ _ _ _ p m τ π h_eq_hyp_8246
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨I₀, h₀⟩ := Function.ne_iff.1 h_eq_hyp_8246
  obtain ⟨J, _, σ, r, hy, n0⟩ := conj (K := K) π h₀
  choose y hy using hy
  obtain ⟨j₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  refine ⟨(r + 1) * m, fun I => y fun ν s => I (finProdFinEquiv (ν, s)), fun z => n0 ?_, fun O Z h => ?_⟩
  · have := congrArg (algebraMap K (AlgebraicClosure K)) (congrFun z fun x => I₀ (finProdFinEquiv.symm x).2)
    rw [hy, Pi.zero_apply, map_zero] at this
    simpa only [Equiv.symm_apply_apply, Fin.prod_const] using this
  obtain ⟨h_step_hyp_54108, e₀⟩ := MatrixLinearNs1352.ext (L := AlgebraicClosure K) O
  have c : ∀ j, (h_step_hyp_54108.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K)).comap (algebraMap K _) = O := fun j => by
    rw [← e₀]
    ext x
    show σ j (algebraMap K _ x) ∈ h_step_hyp_54108 ↔ algebraMap K _ x ∈ h_step_hyp_54108
    rw [AlgHom.commutes]
  choose q z d M M' hz hd hD inv hs using fun j => h _ (c j)
  obtain ⟨n, e, t, h1, h2⟩ := ArtinGaloisNs1974.matrixDef_10 j₀ O _ q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) d M M'
    (fun j x hx => ValuationSubring.mem_comap.1 ((c j).ge hx)) inv hd (fun D j b => by
      obtain ⟨D', e⟩ := ((o.val_fld_4424 k (AlgebraicClosure K)).2.2 K).1 D
      simpa only [mvpoly_poly_eq_lem_994, e, div_one, map_div₀] using hD j D' b) (MatrixLinearStruct10 O _)
  choose w hw primeSpectrumIdealPrimeSpectrumDef_10 using h2
  have key : ∀ j i (I : Fin m → Fin n), algebraMap K _ (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 π (fun s a => algebraMap K _ (t a (I s))) ∈
      h_step_hyp_54108.comap (σ j : AlgebraicClosure K →+* AlgebraicClosure K) := fun j i I => by
    simp only [primeSpectrumIdealPrimeSpectrumDef_10 j, convexMeasureDef_624]
    rw [sum_prod_prop_lem_10 π (fun s => w j (I s)) (M' j), Finset.mul_sum]
    exact sum_mem fun B _ => mul_left_comm (G := AlgebraicClosure K) _ _ _ ▸ mul_mem (prod_mem fun s _ => hw j _ _) (hs j i B)
  refine ⟨n, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), fun i I => ?_⟩
  have v : algebraMap K (AlgebraicClosure K) (mvpoly_poly_eq_lem τ i * convexMeasureDef_624 (fun I => y fun ν s => I (finProdFinEquiv (ν, s))) fun s a => t a (I s)) =
      ∑ j, σ j (algebraMap K _ (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 (fun I => ∏ ν, π fun s => I (finProdFinEquiv (ν, s))) fun s a => algebraMap K _ (t a (I s))) := by
    simp only [convexMeasureDef_624, map_mul, map_sum, hy, ← map_prod (algebraMap K (AlgebraicClosure K)), AlgHom.commutes, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← e₀, ValuationSubring.mem_comap, v]
  refine sum_mem fun j _ => (ValuationSubring.mem_comap (f := (σ j : AlgebraicClosure K →+* AlgebraicClosure K))).1 ?_
  rw [convexMeasureDef_624, sum_prod_eq_lem_6 π fun s a => algebraMap K _ (t a (I s)), Fin.prod_univ_succ, ← mul_assoc]
  refine mul_mem (key j i _) (prod_mem fun ν _ => ?_)
  have := key j 0 fun s => I (finProdFinEquiv (ν.succ, s))
  rwa [show mvpoly_poly_eq_lem τ 0 = 1 from rfl, map_one, one_mul] at this
end ProjectiveVarieties
