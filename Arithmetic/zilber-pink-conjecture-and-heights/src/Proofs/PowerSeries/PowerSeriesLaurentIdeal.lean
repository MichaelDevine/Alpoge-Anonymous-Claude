import Proofs.PowerSeries.PowerSeriesLaurentIdeal3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_7689
open MvPowerSeries IsLocalRing
theorem aux_lem_7215 (aux_sym_6886 : powerSeriesIdealRingHomDef) (cp : auxDef_13510) (wt : auxDef_6781) : auxDef_7733 := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, aux_sym_5994, -, aux_sym_3329, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, aux_sym_9569, -⟩, aux_sym_4565, pS, -, uS, aux_sym_8599, -⟩ := aux_sym_6886 p 1 e.W e.ringHomDef_149 hp aux_sym_5994 aux_sym_3329
  obtain ⟨O, _, ι, φ, aux_sym_8634, h_step_30870, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (aux_sym_4565 _ aux_sym_9569)
  let π : aux_sym_4890 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have h_step_18391 : ∀ s, π s = 0 ↔ (p : aux_sym_4890 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ aux_lem_11033 fun m =>
    (aux_iff_lem_436 wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((aux_iff_lem_436 wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (h_step_18391 _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have aux_sym_7672 : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have h_step_55138 : ρ τ = κ PowerSeries.X := by rw [hτ, aux_sym_7672, πX]
  have aux_sym_9724 : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : aux_sym_305 p ι := fun s h => (h_step_18391 s).1 (HahnSeries.ofPowerSeries_injective (((aux_sym_7672 s).symm.trans (aux_sym_9724 _ h)).trans (map_zero κ).symm))
  have h_step_50641 : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := aux_sym_9724 _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, aux_sym_7672, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, h_step_18391] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← h_step_55138, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, aux_sym_7672]; rfl
  choose θ hθ using fun d : ℕ => ((aux_sym_6886 p 1 _ φ₁ hp pS (aux_sym_4565 _ aux_sym_9569)).2.2.2.2.1 O _ aux_sym_8634.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.ringHomDef_149)) aux_sym_8634.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.ringHomDef_149).comp φ₁ = φ₁.comp (MvPowerSeries.map e.ringHomDef_149) :=
    (uS _ _ aux_sym_8599 (C.comp (e.ringHomDef_149.comp e.ringHomDef_149)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [aux_sym_9569.2.2.2], fun i => by simp [aux_sym_9569.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [aux_sym_9569.2.2.2], fun i => by
        simp [aux_sym_9569.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨aux_sym_9569, cm, hτ⟩, ⟨aux_sym_8634, h_step_30870, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (h_step_50641 y) (aux_sym_9724 y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, aux_sym_9724 _ dvd_rfl, h_step_55138.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => h_step_50641 _ (by
      rw [map_sub, aux_sym_7672, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (aux_sym_9724 _ q))).trans (aux_sym_7672 s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) aux_sym_8634.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem aux_lem_31772 (aux_sym_6886 : powerSeriesIdealRingHomDef) : powerSeriesRingHomDef := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨aux_sym_5994, aux_sym_3329, aux_sym_6232, aux_sym_5426⟩ := r.aux_sym_9569.1
  obtain ⟨-, aux_sym_4565, pS, -, u1, c1, -⟩ := aux_sym_6886 p 1 e.W e.ringHomDef_149 hp aux_sym_5994 aux_sym_3329
  obtain ⟨-, -, -, -, aux_sym_8753, c2, -⟩ := aux_sym_6886 p 2 e.W e.ringHomDef_149 hp aux_sym_5994 aux_sym_3329
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, h_step_46371, h_step_9777⟩ := aux_sym_6886 p 1 _ r.φ₁ hp pS (aux_sym_4565 _ r.aux_sym_9569.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have h_step_52923 : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have h_step_49238 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have aux_sym_3776 : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, h_step_46371]),
    ε.injective (by rw [h2, map_pow, h_step_49238, h_step_9777, aux_sym_6232, map_pow])⟩
  have aux_sym_2037 : ∀ x, φ₂ (C x) = C (e.ringHomDef_149 x) := fun x => ε.injective (by rw [h2, h_step_52923, h_step_52923, h_step_9777, aux_sym_5426])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : aux_sym_4890 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose aux_sym_3354 aux_sym_905 aux_sym_4521 using fun i => (aux_sym_8753 _ _ c1 C _ (m1 i)).exists
  choose pr aux_sym_10347 aux_sym_768 using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have h_step_3584 : ∀ i x, aux_sym_3354 i (C x) = C x := fun i => RingHom.congr_fun (aux_sym_905 i)
  have h_step_16658 : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (aux_sym_10347 i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = aux_sym_3354 0 := (aux_sym_8753 _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [h_step_52923], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [h_step_49238]⟩⟩ ⟨aux_sym_905 0, aux_sym_4521 0⟩
  refine ⟨φ₂, aux_sym_3354, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨aux_sym_5994, aux_sym_3329, aux_sym_3776, aux_sym_2037⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [h_step_52923], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, aux_sym_10347 i, fun j => ?_⟩⟩
  · have : C (p : aux_sym_4890 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := aux_lem_11033 fun m => r.aux_sym_3807.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (aux_sym_6847 (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, h_step_46371, h_step_9777,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.aux_sym_9569.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (aux_sym_8753 _ _ c1 (C.comp e.ringHomDef_149) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [h_step_3584, aux_sym_5426], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [h_step_3584, aux_sym_2037], fun k => by simp only [RingHom.comp_apply, aux_sym_3776, map_pow, aux_sym_4521]⟩
    rw [RingHom.comp_apply, aux_sym_4521]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], aux_sym_6232 0]
  · refine (aux_sym_8753 _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [h_step_3584], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, aux_sym_4521]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [h_step_3584, h_step_16658], fun k => by rw [RingHom.comp_apply, aux_sym_768, aux_sym_4521]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end aux_sym_6671.aux_sym_4504.aux_sym_7689
