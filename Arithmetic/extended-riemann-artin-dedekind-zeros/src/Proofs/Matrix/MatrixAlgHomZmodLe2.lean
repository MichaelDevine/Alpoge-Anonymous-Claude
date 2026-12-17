module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureExpLog5
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureMatrixZmod20
public import Proofs.Measure.MeasureExpNnrealLt
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Measure.MeasurableAlgHomZmod
public import Proofs.General.ExpLogNnrealLt
public import Proofs.Measure.MeasureIntegrableZmod
public import Proofs.Measure.MeasureMatrixDet32
public import Proofs.Measure.MeasureMatrixZmod26
public import Proofs.Measure.MeasureMatrixZmod15
public import Proofs.Metric.ZmodPrimeDistEqZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.MatrixAlgHomNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs aux_sym_10207.AuxNs3354

theorem sqrt_nnreal_le_lem : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → aux_sym_6649 c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → aux_decl_575 a ν Hn wi →
    ∀ π, zmodDistNnrealDef_9 w sc ν a wi t (aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) (aux_sym_9581 h η (auxDef_10359 A f) (e.lo π))
      (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.up π)) (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl h_step_43816 _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH h_step_31412 h_step_22233 h_step_23726 h_step_26073 π
  classical
  have h_step_25833 : 0 < η := hH.fld_2681
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast hH.aux_sym_2130
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le aux_sym_9449 hH.aux_sym_3801
  have h_step_36657 : 1 ≤ Θ := by
    have aux_sym_9278 : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.aux_sym_4140.1
    have h_step_9279 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [h_step_31412.aux_sym_10458]
  have h_step_21851 : η ≤ 1 := by
    have h1 := h_step_31412.fld_1681
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ h_step_36657
    linarith
  have aux_sym_9068 : 3 ≤ k := hH.aux_sym_4204
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.aux_sym_10029
  have hsa : AuxNs5949 sc.n (aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) :=
    of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (hH.ok _) h η) hH.aux_sym_2600
  have aux_sym_8119 : AuxNs5949 sc.n (aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) :=
    of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (hH.ok _) h η) hH.aux_sym_2600
  have hX : AuxNs5949 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.up π)) :=
    of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (of_nnreal_lem_446 hH _) h η) hH.aux_sym_2600
  have hY : AuxNs5949 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f) (e.lo π)) :=
    of_nnreal_lem_328 (aux_sym_2427.aux_lem_32991 (of_nnreal_lem_446 hH _) h η) hH.aux_sym_2600
  have hint : ∀ j μ, aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ ≤ aux_sym_9581 h η (auxDef_10359 A f) (e.up π) j μ ∧
      aux_sym_9581 h η (auxDef_10359 A f) (e.up π) (j + 1) μ ≤ aux_sym_9581 h η (auxDef_10359 A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [aux_eq_zero_lem_1113 _ hμ]
    · rw [log_lt_of_nnreal_lem_4 _ _ hμ, log_lt_of_nnreal_lem_4 _ _ hμ, log_lt_of_nnreal_lem_4 _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.aux_sym_3472 π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have h_step_23142 : ∀ j μ, (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) j μ ≤ (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) j μ ∧
      (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) (j + 1) μ ≤ (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have aux_sym_3898 : ∀ j μ, (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) j μ = (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) j μ : ℝ) - (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) j μ ∧
        ((t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π)) j μ : ℝ) - (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [aux_eq_zero_lem_1113 _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, log_lt_of_nnreal_lem_4 _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.aux_sym_3472 π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, h_step_6790, h_step_27654, -⟩ := exp_log_le_of_nnreal_lem hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.aux_sym_4136
      have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have aux_sym_6910 : lam = k * (t : ℝ) := hH.aux_sym_2466
      have h_step_28674 : 16 * h ≤ lam := hH.aux_sym_6560
      constructor
      · rw [div_le_iff₀ aux_sym_6142]
        have : (t : ℝ) * A * k = A * lam := by rw [aux_sym_6910]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.aux_sym_3801]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨h_step_23559, aux_sym_10470, h_step_14010⟩ := aux_lem_13585 (k := k) (of_nnreal_lem_244 hsa t) (of_nnreal_lem_244 aux_sym_8119 t) h_step_23142 aux_sym_3898
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have aux_sym_7560 : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self aux_sym_8602.ne', mul_one]
    rw [aux_sym_7560]
    have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_step_46413 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have aux_sym_600 : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt h_step_25833.le
    have h_step_42604 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have h_step_24146 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr h_step_21851
    have h_step_56017 : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr h_step_36657
    have h_step_6015 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans h_step_24146 h_step_56017
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * aux_sym_600
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * h_step_42604
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg h_step_6015 (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine aux_lem_25815 _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU h_step_36340 ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
      w.aux_decl_194 P sc.n b E = (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P h7) sc.n b E) := fun b E => by
    simp only [AuxNs1686.aux_decl_194, dif_pos h7]
  have h_step_23297 : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' h_step_51869
    apply h_step_36340
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h_step_51869
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' h_step_51869 => h_step_23297 (OnePoint.coe_injective h_step_51869))]
    simp
  have h_step_42067 : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have h_step_47652 : AuxNs2909 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_step_42067 ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (AuxNs2796.aux_lem_12961 hU hg).aux_decl_90
    convert h using 1
    funext ω
    simp [aux_sym_378, Fin.sum_univ_two]
    ring
  have aux_sym_3777 : AuxNs2909 E₂ := hU.snd
  have aux_sym_6080 : ∀ v, z (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      (w.core P).aux_decl_62 (Cone.zmodNnrealDef_14 (w.sys P h7) sc.n (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := zmod_lem_35 (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.AuxNs4250.AuxNs6901.aux_sym_4795 hF hU
    rw [hz v, Cone.eq_of_zmod_lem_261 (w.sys P h7) (of_nnreal_lem_244 hsa t) (of_nnreal_lem_244 aux_sym_8119 t)
      (fun m' μ _ => h_step_23142 m' μ) hU hF, hcone, hcone, Cone.aux_lem_17964 (w.sys P h7) hsa t hL.aux_decl_90,
      Cone.aux_lem_17964 (w.sys P h7) aux_sym_8119 t hL.snd, ← aux_sym_10020.aux_sym_7451, Core.eq_of_nnreal_lem_250, Core.aux_eq_lem_1073]
  have h_step_23817 := alg_hom_zmod_of_prime_lem (w.core P) ν
    (fun u => Cone.zmodNnrealDef_14 (w.sys P h7) sc.n (t • aux_sym_9581 h η (auxDef_10359 A f) (e.up π))
        (t • aux_sym_9581 h η (auxDef_10359 A f) (e.lo π)) E₁ E₂ u) z aux_sym_6080
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have aux_sym_2202 : ((((wi : ℤ) : aux_sym_7243 P) + ((a : ℕ) : aux_sym_7243 P)⁻¹ : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.nnreal_card_of_zmod_lem (w.sys P h7) w.aux_sym_545 (of_nnreal_lem_244 hsa t) (of_nnreal_lem_244 aux_sym_8119 t)
    (fun i μ _ => h_step_23142 i μ) (by rw [hNcard]; exact aux_sym_9068) (fun m' μ _ => by rw [hNcard]; exact aux_sym_3898 m' μ) hU
    (AuxNs325.aux_lem_29309 hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => aux_sym_10174 _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [aux_sym_4274] at hcs
  rw [hNcard, show aux_sym_312 (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from ZmodPrimeNs6.aux_eq_zero_lem_2115 _ _,
    aux_sym_4274] at hcs
  rw [aux_sym_2202, h_step_23817, hcs, ← Core.eq_of_nnreal_lem_250, smul_smul]
  have aux_sym_7550 : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [aux_sym_7550, zmod_of_nnreal_lem_7 (w.sys P h7) h_step_23559 aux_sym_10470 (fun i μ _ => h_step_14010 i μ) hU wi a h_step_42067, aux_sym_10020.aux_sym_7451,
    ← Cone.aux_lem_17964 (w.sys P h7) h_step_23559 _ h_step_47652, ← Cone.aux_lem_17964 (w.sys P h7) aux_sym_10470 _ aux_sym_3777, hcone, hcone, ← Core.aux_eq_lem_1073,
    (w.core P).aux_lem_6748.dist_eq]
  refine (dist_lem_19 _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact dist_log_le_of_zmod_lem_18 (w.sys P h7) (of_nnreal_lem_244 h_step_23559 _) hX h_step_47652 aux_sym_8602 (by linarith) (by linarith)
      (fun i μ => (nnreal_le_lem_70 hH π i μ).1) (fun i μ aux_sym_8036 => (nnreal_le_lem_70 hH π i μ).2 aux_sym_8036)
  · exact dist_log_le_of_zmod_lem_18 (w.sys P h7) (of_nnreal_lem_244 aux_sym_10470 _) hY aux_sym_3777 aux_sym_8602 (by linarith) (by linarith)
      (fun i μ => (nnreal_le_lem_3 hH π i μ).1) (fun i μ aux_sym_8036 => (nnreal_le_lem_3 hH π i μ).2 aux_sym_8036)

end aux_sym_10207.aux_sym_5838.MatrixAlgHomNs
