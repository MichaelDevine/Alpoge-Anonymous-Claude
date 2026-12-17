module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Measure.MeasureGaloisNumberFieldEq155
public import Proofs.Measure.MeasureGaloisNumberField346
public import Proofs.Measure.MeasurableMeasureIntegrable163

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L}


private theorem eq_of_prime_nnreal_lem_5 {p : ℕ} [Fact p.Prime] (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.aux_decl_156 p n a b = integralNnrealFinsetDef n a b := by
  unfold Cone.aux_decl_156 integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_of_nnreal_lem_394 hW hlo (ha m), eq_of_nnreal_lem_394 hW hlo (hb m)]
  unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef
  refine integral_eq_of_prime_lem fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem log_le_of_measurable_nnreal_lem_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : integralNnrealFinsetDef n a a ≤ n * Real.log Y := by
  unfold integralNnrealFinsetDef
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have aux_sym_4153 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) : |aux_sym_2804 (J.Y X) ^ 2 - integralNnrealFinsetDef sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, h_step_32314, hP⟩ := AuxNs26.AuxNs6603.exists sc.ω (J.names X hX) sc.aux_lt_lem_115
  obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P h_step_32314
  have hd := hP E (hE.mono (by linarith [sc.aux_sym_3445]))
  have h7 := sc.ω.aux_sym_9979 P h_step_32314
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have hc : aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a E) ^ 2 = integralNnrealFinsetDef sc.n a a := by
    rw [← aux_sym_2604, w.of_nnreal_lem_367 P h7 J.aux_sym_3831 J.aux_sym_3831 hE.1, eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo J.supp J.supp]
  have h_step_40752 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.aux_sym_7862 P h_step_32314).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.aux_sym_7862 P h_step_32314).1, (sc.aux_sym_7862 P h_step_32314).2]⟩
  have h_step_3337 : integralNnrealFinsetDef sc.n a a ≤ sc.T := (log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs).trans sc.log_fld_46
  have hxc : |aux_sym_2804 (J.Y X) - aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a E)| ≤ sc.e := by
    rw [← (w.aux_eq_lem_16468 (J.aux_sym_1790 h_step_32314) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have h_step_14040 : aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _)]
    exact Real.sqrt_le_sqrt (hc ▸ h_step_3337)
  have he1 : sc.e ≤ 1 := sc.aux_lt_lem_115.le
  rw [← hc]
  exact aux_le_lem_8014 (aux_sym_6881 _) (aux_sym_6881 _) hxc h_step_14040 sc.aux_sym_1729 he1 sc.aux_sym_5686

theorem AuxNs1686.AuxNs3805.aux_sym_9458 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : aux_sym_2804 (J.Y X) ≤ 2 * √sc.T := by
  have h := J.le_of_nnreal_lem_24 w hX
  obtain ⟨P, h_step_32314, -⟩ := AuxNs26.AuxNs6603.exists sc.ω (J.names X hX) sc.aux_lt_lem_115
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P h_step_32314
  have h_step_40752 : 1 ≤ sc.Y := by linarith [(sc.aux_sym_7862 P h_step_32314).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.aux_sym_7862 P h_step_32314).1, (sc.aux_sym_7862 P h_step_32314).2]⟩
  have h_step_3337 : integralNnrealFinsetDef sc.n a a ≤ sc.T := (log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs).trans sc.log_fld_46
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have hsq : aux_sym_2804 (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt aux_sym_4786.le]
    have h_step_14050 : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.aux_sym_2272 aux_sym_4786.le
      rwa [div_mul_cancel₀ 1 aux_sym_4786.ne'] at this
    linarith [le_abs_self (aux_sym_2804 (J.Y X) ^ 2 - integralNnrealFinsetDef sc.n a a), sc.aux_sym_5686]
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) (by norm_num)).1 hsq

theorem AuxNs1686.AuxNs3805.aux_le_lem_3977 {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    (hc : w.aux_sym_9065 ≤ sc.T) (J' : w.AuxNs3805 sc β q a') {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    |aux_sym_6129 (J.Y X) (J'.Y X) - integralNnrealFinsetDef sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have hT := sc.aux_sym_5686
  have hτ := sc.aux_sym_3445
  have good : ∀ P ∈ sc.ω.S, ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n (sc.τ / 10) E (w.algHomDef_175 β X) →
      aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a E) ^ 2 = integralNnrealFinsetDef sc.n a a ∧
        aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a' E) ^ 2 = integralNnrealFinsetDef sc.n a' a' ∧
        dist (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a' E) ^ 2 =
          integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n a' a' - 2 * integralNnrealFinsetDef sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.aux_sym_9979 P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P hP).1
    have hu := hE.1
    have e1 : aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a E) ^ 2 = integralNnrealFinsetDef sc.n a a := by
      rw [← aux_sym_2604, w.of_nnreal_lem_367 P h7 J.aux_sym_3831 J.aux_sym_3831 hu, eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo J.supp J.supp]
    have e2 : aux_sym_2804 (w.aux_sym_345.aux_decl_194 P sc.n a' E) ^ 2 = integralNnrealFinsetDef sc.n a' a' := by
      rw [← aux_sym_2604, w.of_nnreal_lem_367 P h7 J'.aux_sym_3831 J'.aux_sym_3831 hu, eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo J'.supp J'.supp]
    have aux_sym_7858 : aux_sym_6129 (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a' E) = integralNnrealFinsetDef sc.n a a' := by
      rw [w.of_nnreal_lem_367 P h7 J.aux_sym_3831 J'.aux_sym_3831 hu, eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [dist_lem, e1, e2, aux_sym_7858]
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, aux_sym_6804⟩ := AuxNs26.AuxNs6603.exists sc.ω hM (by linarith)
  obtain ⟨aux_sym_5432, h_step_4308⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P0 hP0
  obtain ⟨g1, g2, aux_sym_8244⟩ := good P0 hP0 aux_sym_5432 h_step_4308
  have hQ : sc.ω.AuxNs6603 (sc.e + sc.e) fun P => dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X)) ≤
      dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) + 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P hP
    obtain ⟨-, -, aux_sym_2616⟩ := good P hP E hE
    have h_step_42762 : dist (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a' E) =
        dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) := by
      rw [← Real.sqrt_sq dist_nonneg, aux_sym_2616, ← aux_sym_8244, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a' E)
    have t2 := dist_triangle (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a' E)
    calc dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X))
        ≤ dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a' E) + dist (w.aux_sym_27 P (J'.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a' E) := t1
      _ ≤ (dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) +
            dist (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a' E)) +
            dist (w.aux_sym_27 P (J'.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432)) + sc.e :=
          add_le_add (add_le_add d1 h_step_42762.le) d2
      _ = dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) + 2 * sc.e := by ring
  have aux_sym_10764 := w.dist_le_lem_295 sc (J.approx X hX) (J'.approx X hX) J.aux_sym_1790 hc (by linarith) hQ
  have d1 := aux_sym_6804.1 aux_sym_5432 (h_step_4308.mono (by linarith))
  have d2 := aux_sym_6804.2 aux_sym_5432 (h_step_4308.mono (by linarith))
  have h_step_23599 := w.dist_le_lem_156 P0 (J.Y X) (J'.Y X)
  have aux_sym_8976 : dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have aux_sym_9222 : dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) ≤
        dist (w.aux_sym_27 P0 (J.Y X)) (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) + dist (w.aux_sym_27 P0 (J.Y X)) (w.aux_sym_27 P0 (J'.Y X)) +
          dist (w.aux_sym_27 P0 (J'.Y X)) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) := by
      have := dist_triangle4 (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_27 P0 (J.Y X)) (w.aux_sym_27 P0 (J'.Y X))
        (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432)
      rwa [dist_comm (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_27 P0 (J.Y X))] at this
    linarith
  have hx : |aux_sym_2804 (J.Y X) - aux_sym_2804 (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432)| ≤ sc.e := by
    rw [← (w.aux_eq_lem_16468 (J.aux_sym_1790 hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |aux_sym_2804 (J'.Y X) - aux_sym_2804 (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432)| ≤ sc.e := by
    rw [← (w.aux_eq_lem_16468 (J.aux_sym_1790 hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.aux_sym_9979 P0 hP0
  have h_step_40752 : 1 ≤ sc.Y := by linarith [(sc.aux_sym_7862 P0 hP0).2]
  have h_step_3337 : ∀ {b : ℕ → ℝ → ℝ≥0}, w.AuxNs3805 sc β q b → integralNnrealFinsetDef sc.n b b ≤ sc.T := fun {b} K =>
    (log_le_of_measurable_nnreal_lem_2 K.aux_sym_3831.1 K.le_one h_step_40752 fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.aux_sym_7862 P0 hP0).1, (sc.aux_sym_7862 P0 hP0).2]⟩).trans
      sc.log_fld_46
  have h_step_37202 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_53037 : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (aux_sym_6881 _) (g1 ▸ h_step_3337 J)
  have h_step_52055 := hcs (aux_sym_6881 _) (g2 ▸ h_step_3337 J')
  have hD : dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) ≤ 2 * √sc.T := by
    have := dist_triangle (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) 0 (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432)
    rw [dist_comm 0] at this
    exact this.trans (by unfold aux_sym_2804 at hcx h_step_52055; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have aux_sym_3409 := aux_le_lem_5937 (aux_sym_6881 _) (aux_sym_6881 _) hx hcx (by linarith)
  have aux_sym_4699 := aux_le_lem_5937 (aux_sym_6881 _) (aux_sym_6881 _) hy h_step_52055 (by linarith)
  have aux_sym_2926 := aux_le_lem_5937 dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : aux_sym_6129 (J.Y X) (J'.Y X) = (aux_sym_2804 (J.Y X) ^ 2 + aux_sym_2804 (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have h_step_9015 : integralNnrealFinsetDef sc.n a a' = (aux_sym_2804 (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) ^ 2 + aux_sym_2804 (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) ^ 2 -
      dist (w.aux_sym_345.aux_decl_194 P0 sc.n a aux_sym_5432) (w.aux_sym_345.aux_decl_194 P0 sc.n a' aux_sym_5432) ^ 2) / 2 := by rw [g1, g2, aux_sym_8244]; ring
  rw [hip, h_step_9015]
  have aux_sym_2136 : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left h_step_53037 he.le
  have h_step_14050 : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at aux_sym_3409 aux_sym_4699 aux_sym_2926 ⊢
  constructor <;> linarith [aux_sym_3409.1, aux_sym_3409.2, aux_sym_4699.1, aux_sym_4699.2, aux_sym_2926.1, aux_sym_2926.2]

theorem AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_51 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc β q a)
    (hc : w.aux_sym_9065 ≤ sc.T) (J' : w.AuxNs3805 sc β q' a) {X : aux_sym_1797 → aux_sym_8728 w.D q} {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X)
    (hX' : AuxNs2909 X') (h : aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.aux_sym_3445
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.AuxNs6603 (sc.e + sc.e) fun P => dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X')) ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.of_zmod_lem_13 h).mono (by linarith))
    calc dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X'))
        ≤ dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) + dist (w.aux_sym_27 P (J'.Y X')) (w.aux_sym_345.aux_decl_194 P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.dist_le_lem_295 sc (J.approx X hX) (J'.approx X' hX') J.aux_sym_1790 hc
    (by linarith [sc.aux_le_lem_4608]) hQ
  linarith [sc.aux_sym_1729]

theorem AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_80 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) (hc : w.aux_sym_9065 ≤ sc.T) (J' : w.AuxNs3805 sc β q' a) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') {τ₀ : ℝ} (h_step_13602 : τ₀ ≤ 1 / 4)
    (h : aux_sym_297 (fun o => w.algHomDef_175 β X o ≠ w.algHomDef_175 β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.aux_sym_3445
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have hT := sc.aux_sym_5686
  have h_step_9164 : 0 ≤ τ₀ := le_trans (by unfold aux_sym_297; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have aux_sym_706 : 0 ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n (sc.τ / 10) E (w.algHomDef_175 β X) →
      w.AuxNs4512 P sc.n (sc.τ / 10) E' (w.algHomDef_175 β X') →
        dist (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a E') ≤ 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE h_step_42058
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_step_38524 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2) (Nat.cast_nonneg _)).trans sc.log_fld_46
    have hpr : aux_sym_297 (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := AuxNs1686.AuxNs4512.aux_lem_22193 (hE.of_zmod_lem_13 h) h_step_42058
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.aux_sym_345.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one hE.1 h_step_42058.1 (hpr.trans (by linarith)) hx h_step_38524
      linarith
    · have hd := w.aux_sym_345.dist_le_of_zmod_log_lem_10 P J.aux_sym_3831 J.le_one hE.1 h_step_42058.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl h_step_38524
      have h_step_6520 : aux_sym_2300 (1 / 2) sc.T ≤ √sc.T := by
        unfold aux_sym_2300
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have h_step_24191 : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have aux_sym_8976 : √(sc.T / 2) ≤ aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold aux_sym_2300
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.AuxNs6603 (sc.e + sc.e) fun P => dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X')) ≤
      2 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine AuxNs26.AuxNs6603.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P hP
    obtain ⟨E', h_step_42058⟩ := J'.zmod_exists_of_nnreal_lem_2 w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (h_step_42058.mono (by linarith))
    have t1 := dist_triangle_right (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X')) (w.aux_sym_345.aux_decl_194 P sc.n a E')
    have t2 := dist_triangle (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a E')
    calc dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_27 P (J'.Y X'))
        ≤ dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E') + dist (w.aux_sym_27 P (J'.Y X')) (w.aux_sym_345.aux_decl_194 P sc.n a E') := t1
      _ ≤ (dist (w.aux_sym_27 P (J.Y X)) (w.aux_sym_345.aux_decl_194 P sc.n a E) +
            dist (w.aux_sym_345.aux_decl_194 P sc.n a E) (w.aux_sym_345.aux_decl_194 P sc.n a E')) +
            dist (w.aux_sym_27 P (J'.Y X')) (w.aux_sym_345.aux_decl_194 P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE h_step_42058)) d2
      _ = 2 * sc.e + 20 * aux_sym_2300 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.dist_le_lem_295 sc (J.approx X hX) (J'.approx X' hX') J.aux_sym_1790 hc (by linarith) hQ
  linarith

end aux_sym_9833.Field.AuxNs305
