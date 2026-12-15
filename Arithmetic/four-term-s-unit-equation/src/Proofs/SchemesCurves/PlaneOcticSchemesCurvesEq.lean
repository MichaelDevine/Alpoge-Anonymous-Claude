import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace SchemesCurvesNs924

theorem schemes_curves_eq_lem_160 {L M : Type} [Field L] [AddCommGroup M] [_root_.Module L M] {a b : L}
    {v w : M} (ha : a ≠ 0) (h : a • w = b • v) : w = (b / a) • v := by
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem matrix_linear_ne_zero_lem_552 (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (hC : MatrixLinearNs232 k L)
    (x : L) (hx : Transcendental k x) : KaehlerDifferential.D k L x ≠ 0 := by
  obtain ⟨⟨t, ht, hfin⟩, -⟩ := hC
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hti : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hxi : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have val_prod_le_lem_4 : IsTranscendenceBasis k (fun _ : Unit => t) := by
    rw [hti.isTranscendenceBasis_iff_isAlgebraic]
    have : FiniteDimensional (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L := by
      rw [Set.range_const]; exact hfin
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) L :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) _
  have hxb : IsTranscendenceBasis k (fun _ : Unit => x) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite hxi
      (by rw [← val_prod_le_lem_4.cardinalMk_eq_trdeg])
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    hxb.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L :=
    .of_isSeparable _ L
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range fun _ : Unit => x)) L :=
    .comp _ (IntermediateField.adjoin k (Set.range fun _ : Unit => x)) L
  let e := hxi.aevalEquiv
  let δ : Derivation k (Algebra.adjoin k (Set.range fun _ : Unit => x))
      (Algebra.adjoin k (Set.range fun _ : Unit => x)) :=
    Derivation.mk' (e.toLinearMap ∘ₗ (MvPolynomial.pderiv ()).toLinearMap ∘ₗ e.symm.toLinearMap)
      (fun a b => by
        simp [Derivation.leibniz])
  let xA : Algebra.adjoin k (Set.range fun _ : Unit => x) :=
    ⟨x, Algebra.subset_adjoin ⟨(), rfl⟩⟩
  have heX : e (MvPolynomial.X ()) = xA := Subtype.ext (by simp [e, xA])
  have hδ : δ xA = 1 := by
    rw [← heX]
    change e (MvPolynomial.pderiv () (e.symm (e (MvPolynomial.X ())))) = 1
    simp
  intro h
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k
    (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA
  rw [show algebraMap (Algebra.adjoin k (Set.range fun _ : Unit => x)) L xA = x from rfl, h,
    map_zero] at h1
  have h2 := congrArg (fun z => TensorProduct.rid (Algebra.adjoin k (Set.range fun _ : Unit => x)) L
    (LinearMap.lTensor L δ.liftKaehlerDifferential z)) h1
  simp [hδ] at h2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def S (O : ValuationSubring L) : Submodule k Ω[L⁄k] :=
  Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k L u}

theorem matrix_linear_eventually_of_ideal_lem {O : ValuationSubring L} {c u : L} (hc : c ∈ O) (hu : u ∈ O) :
    c • KaehlerDifferential.D k L u ∈ S (k := k) O :=
  Submodule.subset_span ⟨c, hc, u, hu, rfl⟩

theorem smul_mem' {O : ValuationSubring L} {a : L} (ha : a ∈ O) {ω : Ω[L⁄k]}
    (hω : ω ∈ S (k := k) O) : a • ω ∈ S (k := k) O := by
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    rw [smul_smul]; exact matrix_linear_eventually_of_ideal_lem (mul_mem ha hc) hu
  | zero => rw [smul_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
  | smul r z _ hz => rw [smul_comm]; exact Submodule.smul_mem _ r hz

theorem nat_deg_val_le_lem_2 {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k L c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hO c)
  have h2 := (O.valuation_le_one_iff _).mpr (hO c⁻¹)
  have h0 : 0 < O.valuation (algebraMap k L c) := by
    rw [Valuation.pos_iff]; simpa using hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem abs_ne_zero_lem_220 [CharZero k] {O : ValuationSubring L} (hO : ∀ c : k, algebraMap k L c ∈ O) {N : ℕ}
    (hN : N ≠ 0) : O.valuation (N : L) = 1 := by
  rw [← map_natCast (algebraMap k L)]; exact nat_deg_val_le_lem_2 hO (by exact_mod_cast hN)

theorem val_eq_lem_94 {O : ValuationSubring L} {b e : L} (hb : O.valuation b = 1)
    (he : O.valuation e < 1) : O.valuation (b + e) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (hb ▸ he), hb]

theorem val_lt_lem_64 {O : ValuationSubring L} {s a : L} (hs : O.valuation s < 1) (ha : a ∈ O) :
    O.valuation (s * a) < 1 := by
  rw [map_mul]
  exact (mul_le_one' le_rfl ((O.valuation_le_one_iff a).mpr ha)).trans_lt hs

theorem inv_mem' {O : ValuationSubring L} {b : L} (hb : O.valuation b = 1) : b⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hb, inv_one])

theorem polynomial_rings_exists_lem_588 {O : ValuationSubring L} {y : L} (h : y ^ 2 ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff two_ne_zero] at h

theorem schemes_curves_mem_lem_136 [CharZero k] {x y : L} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (h_step_hyp_13630 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) :
    y⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases hx : x ∈ O
  · have h_mem_hyp_2612 : y ∈ O := polynomial_rings_exists_lem_588 (by
      rw [hP]; exact add_mem (add_mem (pow_mem hx 3) hx) (ofNat_mem O 2))
    have hs : y⁻¹ = (56 : L)⁻¹ * (2 * (3 * x ^ 2 - 9 * x + 2) * ((3 * x ^ 2 + 1) / (2 * y))
        - (9 * x - 27) * y) := by
      field_simp
      linear_combination (9 * x - 27) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x = (56 : k)⁻¹ •
        ((2 * (3 * x ^ 2 - 9 * x + 2)) • KaehlerDifferential.D k L y +
          (-(9 * x - 27) * y) • KaehlerDifferential.D k L x) := by
      rw [← algebraMap_smul L ((56 : k)⁻¹), h_step_hyp_13630, hs]
      simp only [map_inv₀, map_ofNat]
      module
    rw [he]
    exact Submodule.smul_mem _ _ (add_mem
      (matrix_linear_eventually_of_ideal_lem (mul_mem (ofNat_mem O 2) (add_mem (sub_mem (mul_mem (ofNat_mem O 3) (pow_mem hx 2))
        (mul_mem (ofNat_mem O 9) hx)) (ofNat_mem O 2))) h_mem_hyp_2612)
      (matrix_linear_eventually_of_ideal_lem (mul_mem (neg_mem (sub_mem (mul_mem (ofNat_mem O 9) hx) (ofNat_mem O 27))) h_mem_hyp_2612) hx))
  · have valDef_38 : 1 < O.valuation x := not_le.mp (fun h => hx ((O.valuation_le_one_iff x).mp h))
    have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
    have h_eq_hyp_2826 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have core_arithmetic_eq_lem_9548 : O.valuation x⁻¹ < 1 := by
      rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans valDef_38)]; exact valDef_38
    have hv1 : O.valuation (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) = 1 :=
      val_eq_lem_94 (map_one _) (val_lt_lem_64 core_arithmetic_eq_lem_9548 (add_mem h_eq_hyp_2826 (mul_mem (ofNat_mem O 2) (pow_mem h_eq_hyp_2826 2))))
    have matrix_linear_eq_lem_4296 : O.valuation (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2)) = 1 :=
      val_eq_lem_94 (by simp) (val_lt_lem_64 core_arithmetic_eq_lem_9548 (add_mem h_eq_hyp_2826 (mul_mem (ofNat_mem O 4) (pow_mem h_eq_hyp_2826 2))))
    have coreArithmeticDef_2274 : -1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2) = (4 + x - x ^ 3) / x ^ 3 := by
      field_simp; ring
    have hden : 4 + x - x ^ 3 ≠ 0 := by
      intro h0
      rw [coreArithmeticDef_2274, h0, zero_div, map_zero] at matrix_linear_eq_lem_4296
      exact zero_ne_one matrix_linear_eq_lem_4296
    have hu : x / y ∈ O := by
      apply polynomial_rings_exists_lem_588
      have : (x / y) ^ 2 = x⁻¹ * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2))⁻¹ := by
        rw [div_pow, hP]; field_simp; ring
      rw [this]; exact mul_mem h_eq_hyp_2826 (inv_mem' hv1)
    have hc : 2 * y ^ 2 / (4 + x - x ^ 3) ∈ O := by
      have : 2 * y ^ 2 / (4 + x - x ^ 3) =
          2 * (1 + x⁻¹ * (x⁻¹ + 2 * x⁻¹ ^ 2)) * (-1 + x⁻¹ * (x⁻¹ + 4 * x⁻¹ ^ 2))⁻¹ := by
        rw [hP, coreArithmeticDef_2274]; field_simp; ring
      rw [this]
      exact mul_mem (mul_mem (ofNat_mem O 2) (add_mem (one_mem O) (mul_mem h_eq_hyp_2826
        (add_mem h_eq_hyp_2826 (mul_mem (ofNat_mem O 2) (pow_mem h_eq_hyp_2826 2)))))) (inv_mem' matrix_linear_eq_lem_4296)
    have det_eq_lem_132 : y⁻¹ = 2 * y ^ 2 / (4 + x - x ^ 3) *
        (y⁻¹ ^ 2 * (y - x * ((3 * x ^ 2 + 1) / (2 * y)))) := by
      field_simp
      linear_combination (-2) * hP
    have he : y⁻¹ • KaehlerDifferential.D k L x =
        (2 * y ^ 2 / (4 + x - x ^ 3)) • KaehlerDifferential.D k L (x / y) := by
      rw [Derivation.leibniz_div, h_step_hyp_13630]
      conv_lhs => rw [det_eq_lem_132]
      module
    rw [he]; exact matrix_linear_eventually_of_ideal_lem hc hu

theorem schemes_curves_eq_lem_3914 {L : Type} [Field L] [CharZero L] {x y τ M R : L} (hP : y ^ 2 = x ^ 3 + x + 2)
    (hy : y ≠ 0) (h_le_hyp_8702 : τ ≠ 0) (hX : x + 1 ≠ 0) (hN : 2 * M + R + 1 ≠ 0)
    (hE : (R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0) :
    (y * τ)⁻¹ = 2 * (2 * M + R + 1) / ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) *
      (τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
        y * (M * τ / ((2 * M + R + 1) * (x + 1))))) := by
  have h1 : τ⁻¹ ^ 2 * (τ * ((3 * x ^ 2 + 1) / (2 * y)) -
      y * (M * τ / ((2 * M + R + 1) * (x + 1)))) =
      ((R + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) + (2 * M + R + 1) * (x + 1) * (2 * (x + 1) - 3)) /
        (2 * (2 * M + R + 1)) * (y * τ)⁻¹ := by
    field_simp
    linear_combination (-2 * M) * hP
  rw [h1, ← mul_assoc, div_mul_div_comm, mul_comm (2 * (2 * M + R + 1)),
    div_self (mul_ne_zero hE (mul_ne_zero two_ne_zero hN)), one_mul]

theorem schemes_curves_prop_lem_644 [CharZero k] {x y τ : L} {c : k} {m n : ℕ} (hP : y ^ 2 = x ^ 3 + x + 2) (hy : y ≠ 0)
    (hX : x + 1 ≠ 0) (h_le_hyp_8702 : τ ≠ 0) (hc : c ≠ 0) (hm : 0 < m) (hmn : 2 * m < n)
    (hτ : τ ^ n = c • (x + 1) ^ m)
    (h_step_hyp_13630 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x)
    (h_step_hyp_32778 : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x)
    (O : ValuationSubring L) (hO : ∀ c : k, algebraMap k L c ∈ O) :
    (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ S (k := k) O := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  by_cases h_step_hyp_63080 : τ⁻¹ ∈ O
  · rw [mul_inv, mul_comm, ← smul_smul]; exact smul_mem' h_step_hyp_63080 (schemes_curves_mem_lem_136 hP hy h_step_hyp_13630 O)
  have h_step_hyp_11310 : O.valuation τ < 1 := by
    have : 1 < O.valuation τ⁻¹ := not_le.mp (fun h => h_step_hyp_63080 ((O.valuation_le_one_iff _).mp h))
    rwa [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).mpr h_le_hyp_8702)] at this
  have wittSubspaceDef_596 : O.valuation (x + 1) < 1 := by
    have h1 : O.valuation τ ^ n = O.valuation (x + 1) ^ m := by
      rw [← map_pow, hτ, Algebra.smul_def, map_mul, nat_deg_val_le_lem_2 hO hc, one_mul, map_pow]
    rw [← pow_lt_one_iff hm.ne', ← h1, pow_lt_one_iff (by omega)]; exact h_step_hyp_11310
  have h_step_hyp_8800 : x + 1 ∈ O := (O.valuation_le_one_iff _).mp wittSubspaceDef_596.le
  have h_eq_hyp_5250 : x ∈ O := by simpa using sub_mem h_step_hyp_8800 (one_mem O)
  have h_mem_hyp_2612 : y ∈ O := polynomial_rings_exists_lem_588 (by
    rw [hP]; exact add_mem (add_mem (pow_mem h_eq_hyp_5250 3) h_eq_hyp_5250) (ofNat_mem O 2))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hq : O.valuation ((x + 1) ^ 2 - 3 * (x + 1) + 4) = 1 := by
    have h4 : O.valuation (4 : L) = 1 := by exact_mod_cast abs_ne_zero_lem_220 hO (N := 4) (by norm_num)
    rw [show (x + 1) ^ 2 - 3 * (x + 1) + 4 = 4 + (x + 1) * ((x + 1) - 3) by ring]
    exact val_eq_lem_94 h4 (val_lt_lem_64 wittSubspaceDef_596 (sub_mem h_step_hyp_8800 (ofNat_mem O 3)))
  have hρ : y / τ ∈ O := by
    have coreArithmeticDef_2274 : (y / τ) ^ (2 * (2 * m + r + 1)) * (algebraMap k L c) ^ 2 =
        (x + 1) ^ (r + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) ^ (2 * m + r + 1) := by
      have hy2 : y ^ 2 = (x + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) := by rw [hP]; ring
      rw [Algebra.smul_def] at hτ
      rw [div_pow, pow_mul, pow_mul' τ, hy2, hτ, mul_pow, mul_pow]
      have hc' : algebraMap k L c ≠ 0 := by simpa using hc
      field_simp
      ring
    apply (O.valuation_le_one_iff _).mp
    have := congrArg O.valuation coreArithmeticDef_2274
    rw [map_mul, map_pow, map_pow, nat_deg_val_le_lem_2 hO hc, one_pow, mul_one, map_mul, map_pow, map_pow,
      hq, one_pow, mul_one] at this
    rw [← pow_le_one_iff (n := 2 * (2 * m + r + 1)) (by omega), this]
    exact pow_le_one' wittSubspaceDef_596.le _
  push_cast at h_step_hyp_32778
  have hNO : 2 * (m : L) + r + 1 ∈ O :=
    add_mem (add_mem (mul_mem (ofNat_mem O 2) (natCast_mem O m)) (natCast_mem O r)) (one_mem O)
  have hE : O.valuation (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3)) = 1 := by
    have h4 : O.valuation (((4 * (r + 1) : ℕ) : L)) = 1 := abs_ne_zero_lem_220 hO (by omega)
    rw [show ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) = ((4 * (r + 1) : ℕ) : L) +
        (x + 1) * (((r : L) + 1) * ((x + 1) - 3) + (2 * (m : L) + r + 1) * (2 * (x + 1) - 3))
        by push_cast; ring]
    refine val_eq_lem_94 h4 (val_lt_lem_64 wittSubspaceDef_596 (add_mem (mul_mem (add_mem (natCast_mem O r) (one_mem O))
      (sub_mem h_step_hyp_8800 (ofNat_mem O 3))) (mul_mem hNO
        (sub_mem (mul_mem (ofNat_mem O 2) h_step_hyp_8800) (ofNat_mem O 3)))))
  have h_step_hyp_4904 : ((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
      (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hE; exact zero_ne_one hE
  have hN : 2 * (m : L) + r + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * m + r + 1 ≠ 0)
  have he : (y * τ)⁻¹ • KaehlerDifferential.D k L x = (2 * (2 * (m : L) + r + 1) /
      (((r : L) + 1) * ((x + 1) ^ 2 - 3 * (x + 1) + 4) +
        (2 * (m : L) + r + 1) * (x + 1) * (2 * (x + 1) - 3))) •
      KaehlerDifferential.D k L (y / τ) := by
    rw [Derivation.leibniz_div, h_step_hyp_13630, h_step_hyp_32778]
    conv_lhs => rw [schemes_curves_eq_lem_3914 hP hy h_le_hyp_8702 hX hN h_step_hyp_4904]
    module
  rw [he]
  exact matrix_linear_eventually_of_ideal_lem (by rw [div_eq_mul_inv]; exact mul_mem (mul_mem (ofNat_mem O 2) hNO) (inv_mem' hE))
    hρ

end SchemesCurvesNs924

theorem SchemesCurvesNs924 : IsPolynomialRingsEqPred1284 := by
  intro hF k L _ _ _ _ P τ c m n hC hP hx hc hm hmn hτ
  obtain ⟨x, y⟩ := P
  simp only [polynomial_rings_eq_lem_5214, Set.mem_ofPred_eq] at hP
  simp only at hx hτ
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : FiniteDimensional k (core_arithmetic_eq_lem_2900 k L) := hF k L hC
  have hy : y ≠ 0 := by
    rintro rfl
    apply hx
    refine ⟨Polynomial.X ^ 3 + Polynomial.X + Polynomial.C 2, fun h => ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h; simp at this
    · have h2 : algebraMap k L 2 = 2 := map_ofNat _ 2
      simp; linear_combination -hP + h2
  have hX : x + 1 ≠ 0 := by
    intro h0; apply hx
    rw [show x = algebraMap k L (-1) by rw [map_neg, map_one]; linear_combination h0]
    exact isAlgebraic_algebraMap _
  have h_le_hyp_8702 : τ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), Algebra.smul_def, eq_comm, mul_eq_zero] at hτ
    rcases hτ with h | h
    · exact hc (by simpa using h)
    · exact hX (pow_eq_zero_iff hm.ne' |>.mp h)
  have h_coeff_ne_zero_hyp_14 := SchemesCurvesNs924.matrix_linear_ne_zero_lem_552 k L hC x hx
  have h_step_hyp_13630 : KaehlerDifferential.D k L y =
      ((3 * x ^ 2 + 1) / (2 * y)) • KaehlerDifferential.D k L x := by
    apply SchemesCurvesNs924.schemes_curves_eq_lem_160 (mul_ne_zero two_ne_zero hy)
    have h := congrArg (KaehlerDifferential.D k L) hP
    have h2 : KaehlerDifferential.D k L (2 : L) = 0 := by
      simpa using (KaehlerDifferential.D k L).map_natCast 2
    rw [Derivation.leibniz_pow, map_add, map_add, Derivation.leibniz_pow, h2] at h
    norm_num at h
    linear_combination (norm := module) h
  have h_step_hyp_32778 : KaehlerDifferential.D k L τ =
      ((m : L) * τ / ((n : L) * (x + 1))) • KaehlerDifferential.D k L x := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := congrArg (KaehlerDifferential.D k L) hτ
    rw [Derivation.leibniz_pow, Derivation.map_smul, Derivation.leibniz_pow, map_add,
      Derivation.map_one_eq_zero, add_zero] at h
    simp only [Nat.add_sub_cancel] at h
    rw [← algebraMap_smul L c] at h
    have h2 : (((n' : L) + 1) * τ ^ n') • KaehlerDifferential.D k L τ =
        (algebraMap k L c * ((m' : L) + 1) * (x + 1) ^ m') • KaehlerDifferential.D k L x := by
      linear_combination (norm := module) h
    have core_arithmetic_le_lem_1142 : ((n' : L) + 1) * τ ^ n' ≠ 0 :=
      mul_ne_zero (by exact_mod_cast n'.succ_ne_zero) (pow_ne_zero _ h_le_hyp_8702)
    rw [SchemesCurvesNs924.schemes_curves_eq_lem_160 core_arithmetic_le_lem_1142 h2]
    congr 1
    rw [Algebra.smul_def] at hτ
    have hn1 : (n' : L) + 1 ≠ 0 := by exact_mod_cast n'.succ_ne_zero
    push_cast
    field_simp
    linear_combination (-1) * hτ
  have val_ne_zero_lem_46 : y⁻¹ • KaehlerDifferential.D k L x ∈ core_arithmetic_eq_lem_2900 k L := by
    simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf]
    exact fun O _ => SchemesCurvesNs924.schemes_curves_mem_lem_136 hP hy h_step_hyp_13630 O
  have matrix_linear_mem_of_submodule_lem_186 : (y * τ)⁻¹ • KaehlerDifferential.D k L x ∈ core_arithmetic_eq_lem_2900 k L := by
    simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf]
    exact fun O hO => SchemesCurvesNs924.schemes_curves_prop_lem_644 hP hy hX h_le_hyp_8702 hc hm hmn hτ h_step_hyp_13630 h_step_hyp_32778 O hO
  have hli : LinearIndependent k ![(⟨_, val_ne_zero_lem_46⟩ : core_arithmetic_eq_lem_2900 k L), ⟨_, matrix_linear_mem_of_submodule_lem_186⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [← algebraMap_smul L a, ← algebraMap_smul L b, smul_smul, smul_smul, ← add_smul,
      smul_eq_zero] at h
    have h' : algebraMap k L a * τ + algebraMap k L b = 0 := by
      rcases h with h | h
      · field_simp at h; linear_combination h
      · exact absurd h h_coeff_ne_zero_hyp_14
    by_cases ha : a = 0
    · subst ha
      simp only [map_zero, zero_mul, zero_add] at h'
      exact ⟨rfl, by simpa using h'⟩
    · exfalso; apply hx
      have ha' : algebraMap k L a ≠ 0 := by simpa using ha
      have h_step_hyp_1286 : τ = algebraMap k L (-b / a) := by
        rw [map_div₀, map_neg]; field_simp; linear_combination h'
      have deriv_coeff_nat_deg_le_lem_6 : (x + 1) ^ m = algebraMap k L (c⁻¹ * (-b / a) ^ n) := by
        have hc' : algebraMap k L c ≠ 0 := by simpa using hc
        rw [map_mul, map_pow, ← h_step_hyp_1286, hτ, Algebra.smul_def, map_inv₀]; field_simp
      have h_step_hyp_5936 : IsAlgebraic k (x + 1) := IsAlgebraic.of_pow hm (deriv_coeff_nat_deg_le_lem_6 ▸ isAlgebraic_algebraMap _)
      simpa using h_step_hyp_5936.sub (isAlgebraic_one (R := k))
  have := hli.fintype_card_le_finrank
  simpa [genus] using this

end Arithmetic2.PlaneOctic
