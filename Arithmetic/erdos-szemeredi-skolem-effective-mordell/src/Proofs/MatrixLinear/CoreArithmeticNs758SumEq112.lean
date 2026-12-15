module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

private theorem sum_eq_lem_112 {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, polynomialRingsDef_1042 B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomialRingsDef_1042, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem matrix_linear_prop_lem_1300 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : MatrixLinearNs1642 R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : ConvexMeasureNs1584 F B) (i : Fin g) : IsUnit (π.mvpolyPolyIdealDef i) := by
  unfold ConvexMeasureNs1584.mvpolyPolyIdealDef polynomialRingsDef_886
  split_ifs
  exacts [isUnit_one, π.val_fld_2844]

theorem matrix_linear_eq_lem_10022 : IsMatrixLinearEqPred952 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_hyp_58940 h_eq_hyp_5802 hμ
  classical
  obtain ⟨-, -, -, h_step_hyp_260, h_step_hyp_59630, -, -⟩ := h_eq_hyp_5802
  obtain ⟨s, hs⟩ := π.sum_exists_fld
  have h_step_hyp_7254 : ∀ z, z ∈ 𝒟.submoduleDef_2 (F.order + 2) ↔
      z ∈ LinearMap.range (matrixLinearDef_1342 F B T (F.order + 2)) := fun z => by
    rw [← (h_step_hyp_58940.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.artin_galois_eq_lem_7100 c) ↔ _
    simp only [h_step_hyp_59630, h_step_hyp_260]
  have h_step_hyp_44314 : ∀ ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord,
      ω ∈ 𝒟.forms ↔ ∀ i, ω i ∈ LinearMap.range (matrixLinearDef_1342 F B T (F.order + 2)) := fun ω => by
    simp [SchemesCurvesNs262.forms, Submodule.mem_pi, h_step_hyp_7254]
  have h_step_hyp_22058 := (hF B K _ _ g F.coord π.prop_fld_930 π.injective).2.2.1 π.base
  have sumDef_264 : ∀ (ω : 𝒟.forms) j l t, matrixLinearDef_1342 F B T _ t =
      algebraMap B T (π.mvpolyPolyIdealDef j) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) j →
      μ.form (π.base, j, l) ω = polynomialRingsDef_1042 B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem]
      · intro i _ hij
        simp [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, h_step_hyp_22058, hij]
      · simp
  let c : Fin g → T := fun j => ((((matrix_linear_prop_lem_1300 π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.mvpolyPolyIdealDef j) = 1 := fun j =>
    ((matrix_linear_prop_lem_1300 π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] convexMeasureDef_208 B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ matrixLinearDef_1342 F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.forms := fun j t => (h_step_hyp_44314 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.val_fld_2828) × Fin g × F.PolynomialRingsNs232 → 𝒟.forms := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, matrixLinearDef_1342 F B T _ t =
      algebraMap B T (π.mvpolyPolyIdealDef j) • (η : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) j := fun j =>
    (h_step_hyp_44314 _).1 (𝒟.forms.smul_mem (algebraMap B T (π.mvpolyPolyIdealDef j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, sumDef_264 η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← sum_eq_lem_112 _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
