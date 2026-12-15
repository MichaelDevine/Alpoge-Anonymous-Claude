import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.MatrixLinear.CoreArithmeticNs3310ArtinGalois1890

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open AbcStatement MvPolynomial Arithmetic2.V

theorem polynomial_rings_eq_lem_3940 : IsWittSubspaceEqPred1370 := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1126.sum_eq_lem_2288 hD hE
    (Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1126.artin_galois_prop_lem_30 P T hP)
  have hδ := Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1126.det_ne_zero_of_fin_place_matrix_lem P.deriv_sum_eq_of_coeff_lem b hbt
  set δ := (Matrix.of fun l j => P.deriv_sum_eq_of_coeff_lem j ((P.x ∘ T) l)).det
  let P' : Pair := { P with deriv_sum_eq_of_coeff_lem := b }
  have h_step_hyp_5298 : ∀ u, P.matrixDetDef_90 u = P'.matrixDetDef_90 u * δ := fun u =>
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.MatrixLinearNs1126.matrix_det_eq_of_sum_lem_16 P.deriv_sum_eq_of_coeff_lem b hb u
  let 𝒞' : WittSubspaceNs1084.CombinatoricsGraphNs30 P' m k fun i => f i / δ ^ m :=
    { convexMeasureDef_460 := 𝒞.convexMeasureDef_460, sum_eq_lem_2612 := 𝒞.sum_eq_lem_2612, artin_galois_eq_lem_7100 := 𝒞.artin_galois_eq_lem_7100, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [h_step_hyp_5298, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change WittSubspaceNs1084.mvpolyPolyDef_1186 P (𝒞.artin_galois_eq_lem_7100 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.artin_galois_eq_lem_7100 t) ^ k) = _
        rw [show WittSubspaceNs1084.mvpolyPolyDef_1186 P (𝒞.artin_galois_eq_lem_7100 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.artin_galois_eq_lem_7100 t) ^ k) =
          WittSubspaceNs1084.mvpolyPolyDef_1186 P (𝒞.artin_galois_eq_lem_7100 t) (𝒞.s t) * (f i / P.x (𝒞.artin_galois_eq_lem_7100 t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
