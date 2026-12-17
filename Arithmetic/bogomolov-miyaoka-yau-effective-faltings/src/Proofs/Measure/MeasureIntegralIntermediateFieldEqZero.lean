import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



section h_step_51079

open aux_sym_7962 NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem eq_zero_of_ring_hom_complex_lem_5 (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    integralRingHomComplexDef σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [integralRingHomComplexDef, ENNReal.zero_rpow_of_pos h]

theorem poly_complex_eq_zero_of_number_field_lem [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, aux_sym_8036⟩ := hT
  exact ⟨p, aux_sym_8036, by rw [aeval_def]; exact hp⟩

theorem laurent_alg_hom_lt_lem (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem integral_ring_hom_eq_of_number_field_lem [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ regularOff_2 j ↔ ∃ f, Field.laurentAlgHomDef_5 j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.laurentAlgHomDef_5 j c ∧ Field.laurentAlgHomDef_5 j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : regularOff_2 j)
    (h_step_3547 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : regularOff_2 j →+* ℂ //
        x.comp (algebraMap F (regularOff_2 j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = integralRingHomComplexDef σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : regularOff_2 j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : regularOff_2 j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : regularOff_2 j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ regularOff_2 j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (regularOff_2 j).comap j
  have h_step_33645 : ∀ f, Field.laurentAlgHomDef_5 j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, aux_sym_514⟩ := hfr z
    exact ⟨⟨c * z, h_step_33645 _ aux_sym_514⟩, ⟨c, h_step_33645 _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] regularOff_2 j := (j.comp B.val).codRestrict (regularOff_2 j) fun f => f.2
  have h_step_25125 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have h_step_30491 : φ₀ ∈ B := show j φ₀ ∈ regularOff_2 j by rw [h_step_3547]; exact φ.2
  have h_step_32689 : ι ⟨φ₀, h_step_30491⟩ = φ := Subtype.ext h_step_3547
  have h_step_27535 : r φ = φ₀ := by rw [← h_step_32689, h_step_25125]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have aux_sym_9763 : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : regularOff_2 j →+* ℂ, x.comp (algebraMap F (regularOff_2 j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x h_step_38859 hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra aux_sym_8036
    let R := Algebra.adjoin F {φ₀}
    have h_step_30675 : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_step_30491)
    letI : Algebra R B := (Subalgebra.inclusion h_step_30675).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have h_step_55771 : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem aux_sym_8036 (RingHom.mem_ker.2 hb') hp0 h_step_55771
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have h_step_47313 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← h_step_3547, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← h_step_47313]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, h_step_38859] at h2
      exact h2
    have aux_sym_2439 := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, aux_sym_2439, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : regularOff_2 j →+* ℂ // x.comp (algebraMap F (regularOff_2 j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : AuxNs43 K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : AuxNs43 K σ // χ.1 φ₀ = T} → {x : regularOff_2 j →+* ℂ //
        x.comp (algebraMap F (regularOff_2 j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (regularOff_2 j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [h_step_27535]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, h_step_25125] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, h_step_38859, h_step_14262⟩
        have hi := hinj x h_step_38859 (h_step_14262 ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun h_step_38859 c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, h_step_30491⟩).trans ((congrArg x h_step_32689).trans h_step_14262)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ regularOff_2 j by rw [hr]; exact y.2
          have h_step_221 : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x h_step_221)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : regularOff_2 j →+* ℂ // x.comp (algebraMap F (regularOff_2 j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, aux_sym_9763, map_div₀]
  unfold integralRingHomComplexDef
  exact lintegral_congr_ae ((poly_complex_eq_zero_of_number_field_lem σ).mono hsum)

end h_step_51079

theorem aux_lem_18440 : auxDef_1345 := by
  intro hG h_step_366 h_step_24630 F K _ _ _ _ h_step_36822 j t m hz ht hm σ s
  open aux_sym_7962 KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.aux_sym_6575 F K h_step_36822.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → auxDef_12956 F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.aux_sym_3531 F K).1 _).2 ⟨h_step_36822, rfl⟩
    obtain ⟨hA, -⟩ := hG.aux_sym_2113 F K _ j hgen hz
    obtain ⟨y₀, hy₀, h_step_38686⟩ := hG.aux_sym_4383 F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.aux_sym_7455 F K _ j hgen hz
    obtain ⟨h_step_15035, hch⟩ := h_step_24630 F K h_step_36822 j t m hz ht hm
    have h_step_14177 : Function.Injective j := j.toRingHom.injective
    have h_step_15962 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ h_step_15035
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, aux_sym_989, heq, hint⟩
      obtain ⟨φ₀, -, h_step_3547⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have aux_sym_2511 : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact aux_sym_989 (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← h_step_3547, aux_sym_2511, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := h_step_14177 (mul_right_cancel₀ h_step_15962 h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := h_step_36822.2 φ₀ hφa
        have aux_sym_6653 : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, aux_sym_6653, zero_pow hm.ne', mul_zero, eq_zero_of_ring_hom_complex_lem_5 σ hm]
        exact zero_le_one
      · rw [hs, ← h_step_366 F K h_step_36822 σ m t φ₀ _ d hm ht hd.symm,
          ← integral_ring_hom_eq_of_number_field_lem σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b h_step_3547 hae hbe]
        exact hint
    · intro h_step_22516
      have h_step_53295 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := h_step_36822.2 y₀ hy
        rw [j.commutes] at h_step_38686
        exact laurent_alg_hom_lt_lem c h_step_38686
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have aux_sym_6653 : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ h_step_53295)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ aux_sym_6653
      obtain ⟨c, hc, hc1, aux_sym_514⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, aux_sym_514, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply h_step_14177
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
      · rw [integral_ring_hom_eq_of_number_field_lem σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ h_step_53295) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, h_step_366 F K h_step_36822 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact h_step_22516

end aux_sym_5167.AuxNs2369
