import Proofs.CoreArithmetic.SmoothCurvePolynomialRingsStruct232

noncomputable section

namespace Arithmetic2.SmoothCurve



section h_step_hyp_57710

open MilnorWood NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_eq_zero_lem_588 (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    IsNormSumIntegralEqPred σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [IsNormSumIntegralEqPred, ENNReal.zero_rpow_of_pos h]

theorem artin_galois_eq_zero_lem_900 [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, coeff_ne_zero_of_val_lem⟩ := hT
  exact ⟨p, coeff_ne_zero_of_val_lem, by rw [aeval_def]; exact hp⟩

theorem artin_galois_iff_lem_340 (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem norm_eq_of_sum_integral_lem [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ regularOff j ↔ ∃ f, Field.IsArtinGaloisExistsPred56 j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.IsArtinGaloisExistsPred56 j c ∧ Field.IsArtinGaloisExistsPred56 j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : regularOff j)
    (h_step_hyp_4032 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : regularOff j →+* ℂ //
        x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = IsNormSumIntegralEqPred σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : regularOff j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : regularOff j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : regularOff j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ regularOff j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (regularOff j).comap j
  have h_step_hyp_38104 : ∀ f, Field.IsArtinGaloisExistsPred56 j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, norm_le_lem_26⟩ := hfr z
    exact ⟨⟨c * z, h_step_hyp_38104 _ norm_le_lem_26⟩, ⟨c, h_step_hyp_38104 _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] regularOff j := (j.comp B.val).codRestrict (regularOff j) fun f => f.2
  have h_step_hyp_28416 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have h_step_hyp_34598 : φ₀ ∈ B := show j φ₀ ∈ regularOff j by rw [h_step_hyp_4032]; exact φ.2
  have h_step_hyp_37002 : ι ⟨φ₀, h_step_hyp_34598⟩ = φ := Subtype.ext h_step_hyp_4032
  have h_step_hyp_31202 : r φ = φ₀ := by rw [← h_step_hyp_37002, h_step_hyp_28416]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have core_arithmetic_eq_lem_22782 : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : regularOff j →+* ℂ, x.comp (algebraMap F (regularOff j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x h_step_hyp_43982 hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra coeff_ne_zero_of_val_lem
    let R := Algebra.adjoin F {φ₀}
    have h_le_hyp_8554 : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_step_hyp_34598)
    letI : Algebra R B := (Subalgebra.inclusion h_le_hyp_8554).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have h_step_hyp_62988 : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem coeff_ne_zero_of_val_lem (RingHom.mem_ker.2 hb') hp0 h_step_hyp_62988
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have h_step_hyp_53436 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← h_step_hyp_4032, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← h_step_hyp_53436]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, h_step_hyp_43982] at h2
      exact h2
    have polynomial_rings_eq_lem_1442 := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, polynomial_rings_eq_lem_1442, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : regularOff j →+* ℂ // x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : AbelianHeightsNs2 K σ // χ.1 φ₀ = T} → {x : regularOff j →+* ℂ //
        x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (regularOff j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [h_step_hyp_31202]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, h_step_hyp_28416] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, h_step_hyp_43982, h_step_hyp_16180⟩
        have hi := hinj x h_step_hyp_43982 (h_step_hyp_16180 ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun h_step_hyp_43982 c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, h_step_hyp_34598⟩).trans ((congrArg x h_step_hyp_37002).trans h_step_hyp_16180)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ regularOff j by rw [hr]; exact y.2
          have h_step_hyp_282 : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x h_step_hyp_282)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : regularOff j →+* ℂ // x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, core_arithmetic_eq_lem_22782, map_div₀]
  unfold IsNormSumIntegralEqPred
  exact lintegral_congr_ae ((artin_galois_eq_zero_lem_900 σ).mono hsum)

end h_step_hyp_57710

theorem artin_galois_eq_lem_5762 : IsCoreArithmeticEqPred248 := by
  intro hG h_le_hyp_88 h_card_hyp_78 F K _ _ _ _ h_mem_hyp_2840 j t m hz ht hm σ s
  open MilnorWood KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.val_fld_3932 F K h_mem_hyp_2840.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → IsDerivCoeffExistsPred2 F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.val_fld_2050 F K).1 _).2 ⟨h_mem_hyp_2840, rfl⟩
    obtain ⟨hA, -⟩ := hG.prime_abs_eq_lem F K _ j hgen hz
    obtain ⟨y₀, hy₀, h_step_hyp_43788⟩ := hG.val_fld_2594 F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.card_le_of_prime_lem_16 F K _ j hgen hz
    obtain ⟨h_step_hyp_17044, hch⟩ := h_card_hyp_78 F K h_mem_hyp_2840 j t m hz ht hm
    have h_inj_hyp_82 : Function.Injective j := j.toRingHom.injective
    have h_deriv_hyp_6 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ h_step_hyp_17044
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, polynomial_rings_eq_lem_496, heq, hint⟩
      obtain ⟨φ₀, -, h_step_hyp_4032⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have diff_deriv_eq_lem_12 : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact polynomial_rings_eq_lem_496 (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← h_step_hyp_4032, diff_deriv_eq_lem_12, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := h_inj_hyp_82 (mul_right_cancel₀ h_deriv_hyp_6 h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := h_mem_hyp_2840.2 φ₀ hφa
        have core_arithmetic_exists_lem_828 : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, core_arithmetic_exists_lem_828, zero_pow hm.ne', mul_zero, artin_galois_eq_zero_lem_588 σ hm]
        exact zero_le_one
      · rw [hs, ← h_le_hyp_88 F K h_mem_hyp_2840 σ m t φ₀ _ d hm ht hd.symm,
          ← norm_eq_of_sum_integral_lem σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b h_step_hyp_4032 hae hbe]
        exact hint
    · intro h_val_hyp_138
      have h_step_hyp_60214 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := h_mem_hyp_2840.2 y₀ hy
        rw [j.commutes] at h_step_hyp_43788
        exact artin_galois_iff_lem_340 c h_step_hyp_43788
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have core_arithmetic_exists_lem_828 : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ h_step_hyp_60214)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ core_arithmetic_exists_lem_828
      obtain ⟨c, hc, hc1, norm_le_lem_26⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, norm_le_lem_26, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply h_inj_hyp_82
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [norm_eq_of_sum_integral_lem σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ h_step_hyp_60214) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, h_le_hyp_88 F K h_mem_hyp_2840 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact h_val_hyp_138

end Arithmetic2.SmoothCurve
