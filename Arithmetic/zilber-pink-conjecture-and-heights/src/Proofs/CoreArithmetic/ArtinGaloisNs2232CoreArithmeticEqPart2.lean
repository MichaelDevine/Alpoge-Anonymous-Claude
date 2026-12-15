import Proofs.CoreArithmetic.ArtinGaloisNs2232MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
open MvPowerSeries IsLocalRing
theorem core_arithmetic_eq_lem_5584 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (cp : IsMatrixLinearEqPred1916) (wt : IsNcardAbsExistsPred22) : IsCoreArithmeticEqPred1658 := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, matrix_linear_eq_lem_7568, -, ideal_mem_lem_64, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, tensorPower, -⟩, mvpoly_poly_le_of_submodule_lem, pS, -, uS, mvpoly_poly_coeff_le_lem_128, -⟩ := mvpolyPolyIdealDef_138 p 1 e.W e.artinGaloisDef_1360 hp matrix_linear_eq_lem_7568 ideal_mem_lem_64
  obtain ⟨O, _, ι, φ, valDef_28, h_step_hyp_35010, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (mvpoly_poly_le_of_submodule_lem _ tensorPower)
  let π : MatrixLinearNs1250 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have h_step_hyp_20790 : ∀ s, π s = 0 ↔ (p : MatrixLinearNs1250 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ coeff_exists_lem_40 fun m =>
    (core_arithmetic_iff_lem_248 wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((core_arithmetic_iff_lem_248 wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (h_step_hyp_20790 _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have prop_fld_1606 : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have h_le_hyp_15164 : ρ τ = κ PowerSeries.X := by rw [hτ, prop_fld_1606, πX]
  have IsCoreArithmeticExistsPred468 : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : IsSaturated p ι := fun s h => (h_step_hyp_20790 s).1 (HahnSeries.ofPowerSeries_injective (((prop_fld_1606 s).symm.trans (IsCoreArithmeticExistsPred468 _ h)).trans (map_zero κ).symm))
  have h_step_hyp_57210 : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := IsCoreArithmeticExistsPred468 _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, prop_fld_1606, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, h_step_hyp_20790] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← h_le_hyp_15164, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, prop_fld_1606]; rfl
  choose θ hθ using fun d : ℕ => ((mvpolyPolyIdealDef_138 p 1 _ φ₁ hp pS (mvpoly_poly_le_of_submodule_lem _ tensorPower)).2.2.2.2.1 O _ valDef_28.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.artinGaloisDef_1360)) valDef_28.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.artinGaloisDef_1360).comp φ₁ = φ₁.comp (MvPowerSeries.map e.artinGaloisDef_1360) :=
    (uS _ _ mvpoly_poly_coeff_le_lem_128 (C.comp (e.artinGaloisDef_1360.comp e.artinGaloisDef_1360)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [tensorPower.2.2.2], fun i => by simp [tensorPower.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [tensorPower.2.2.2], fun i => by
        simp [tensorPower.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨tensorPower, cm, hτ⟩, ⟨valDef_28, h_step_hyp_35010, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (h_step_hyp_57210 y) (IsCoreArithmeticExistsPred468 y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, IsCoreArithmeticExistsPred468 _ dvd_rfl, h_le_hyp_15164.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => h_step_hyp_57210 _ (by
      rw [map_sub, prop_fld_1606, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (IsCoreArithmeticExistsPred468 _ q))).trans (prop_fld_1606 s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) valDef_28.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem core_arithmetic_eq_lem_24596 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsCoreArithmeticExistsPred44 := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨matrix_linear_eq_lem_7568, ideal_mem_lem_64, combinatorics_graph_mem_lem_228, polynomial_rings_eq_lem_3538⟩ := r.tensorPower.1
  obtain ⟨-, mvpoly_poly_le_of_submodule_lem, pS, -, u1, c1, -⟩ := mvpolyPolyIdealDef_138 p 1 e.W e.artinGaloisDef_1360 hp matrix_linear_eq_lem_7568 ideal_mem_lem_64
  obtain ⟨-, -, -, -, core_arithmetic_eq_lem_20322, c2, -⟩ := mvpolyPolyIdealDef_138 p 2 e.W e.artinGaloisDef_1360 hp matrix_linear_eq_lem_7568 ideal_mem_lem_64
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, h_step_hyp_52396, h_step_hyp_11132⟩ := mvpolyPolyIdealDef_138 p 1 _ r.φ₁ hp pS (mvpoly_poly_le_of_submodule_lem _ r.tensorPower.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have h_step_hyp_59818 : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have h_eq_hyp_8616 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have mvpolyPolyDef_502 : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, h_step_hyp_52396]),
    ε.injective (by rw [h2, map_pow, h_eq_hyp_8616, h_step_hyp_11132, combinatorics_graph_mem_lem_228, map_pow])⟩
  have polynomialRingsDef_228 : ∀ x, φ₂ (C x) = C (e.artinGaloisDef_1360 x) := fun x => ε.injective (by rw [h2, h_step_hyp_59818, h_step_hyp_59818, h_step_hyp_11132, polynomial_rings_eq_lem_3538])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : MatrixLinearNs1250 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose matrixDef_332 artinGaloisDef_152 mvpolyPolyDef_596 using fun i => (core_arithmetic_eq_lem_20322 _ _ c1 C _ (m1 i)).exists
  choose pr coreArithmeticDef_2754 mvpoly_poly_eq_lem_126 using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have h_step_hyp_4068 : ∀ i x, matrixDef_332 i (C x) = C x := fun i => RingHom.congr_fun (artinGaloisDef_152 i)
  have h_step_hyp_18850 : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (coreArithmeticDef_2754 i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = matrixDef_332 0 := (core_arithmetic_eq_lem_20322 _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [h_step_hyp_59818], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [h_eq_hyp_8616]⟩⟩ ⟨artinGaloisDef_152 0, mvpolyPolyDef_596 0⟩
  refine ⟨φ₂, matrixDef_332, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨matrix_linear_eq_lem_7568, ideal_mem_lem_64, mvpolyPolyDef_502, polynomialRingsDef_228⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [h_step_hyp_59818], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, coreArithmeticDef_2754 i, fun j => ?_⟩⟩
  · have : C (p : MatrixLinearNs1250 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := coeff_exists_lem_40 fun m => r.core_arithmetic_dvd_lem_44.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (mvpoly_poly_supp_eq_zero_lem_18 (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, h_step_hyp_52396, h_step_hyp_11132,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.tensorPower.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (core_arithmetic_eq_lem_20322 _ _ c1 (C.comp e.artinGaloisDef_1360) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [h_step_hyp_4068, polynomial_rings_eq_lem_3538], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [h_step_hyp_4068, polynomialRingsDef_228], fun k => by simp only [RingHom.comp_apply, mvpolyPolyDef_502, map_pow, mvpolyPolyDef_596]⟩
    rw [RingHom.comp_apply, mvpolyPolyDef_596]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], combinatorics_graph_mem_lem_228 0]
  · refine (core_arithmetic_eq_lem_20322 _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [h_step_hyp_4068], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, mvpolyPolyDef_596]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [h_step_hyp_4068, h_step_hyp_18850], fun k => by rw [RingHom.comp_apply, mvpoly_poly_eq_lem_126, mvpolyPolyDef_596]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end PureShimura.CoreArithmeticNs1734.ArtinGaloisNs2232
