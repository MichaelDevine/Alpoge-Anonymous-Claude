module
public import Proofs.NumberField.NumberFieldValuationMvpolyEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem aux_lem_24034 (hT : numberFieldDerivationRingHomDef_3) (hG : valuationDef_21) (hD : intermediateFieldNumberFieldMvpolyDef_2) : AuxNs816 := by
  intro hU L K _ _ _ _ g l E w R u D ev hl h_step_45958 hu h_step_43002 hfin hR aux_sym_398 h_step_32482 hstab
  obtain ⟨τ, h_step_30055, h_step_11749, h_step_3369⟩ := hT L K g l E w R u D ev hl h_step_45958 hR aux_sym_398 h_step_32482 hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 h_step_45958
  have h_step_17229 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_step_3645 : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ h_step_17229
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), aux_sym_398 _⟩
  let U : Fin g → R := fun i => u i - aux_sym_10811 R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have h_step_10913 : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have h_step_54640 : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) h_step_10913
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 h_step_3645
    simp only [U, T, h_step_10913]
    field_simp
    rfl
  have h_step_34917 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : aux_sym_10811 R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (aux_sym_398 _)⟩ := rfl
    simp only [U, map_sub, h_step_11749, this, h_step_30055 _ _ (aux_sym_398 _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (aux_sym_10811 R _ hR') U Q) =
      (aux_decl_337 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    mvpoly_eval_of_ring_hom_lem_5 R _ hR' U τ h_step_30055 _ h_step_34917
  have h_step_1064 : ∀ Q, (MvPolynomial.eval₂Hom (aux_sym_10811 R _ hR') U Q : K) =
      MvPolynomial.aeval T (aux_decl_337 ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    ne_zero_of_intermediate_field_mvpoly_lem w R hR' hD u e halg τ h_step_3645 hε hr
  let ν := valuationDef_13 τ hlv h_step_3369 hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((aux_lem_13752 hlv (h_step_3369 s)).aux_iff_lem_18.1 h0)
  let h_step_52912 := ν.extendToLocalization hS K
  have h_step_41590 : ∀ r : R, h_step_52912 (r : K) = aux_decl_535 (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have aux_sym_1515 := alg_hom_lem_98 w R τ h_step_52912 h_step_41590 hR' h_step_30055
  have aux_sym_3318 : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := mvpoly_eq_of_valuation_lem (w.valuation L) hlv h_step_3645 P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (aux_sym_10811 R _ hR') U Q, ?_, ?_⟩
    · rw [h_step_1064, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have h_step_38659 := mvpoly_aeval_of_alg_hom_lem w R τ h_step_52912 h_step_41590 T h_step_17229 aux_sym_1515 aux_sym_3318
  have hequiv := Valuation.isEquiv_valuation_valuationSubring h_step_52912
  have h_step_49196 : AlgebraicIndependent L T := by
    rw [h_step_54640]
    exact alg_hom_lem_176 hu _ h_step_3645
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [h_step_54640, intermediate_field_alg_hom_lem_3 _ _ h_step_3645]
    exact hfin
  have h_step_11989 : numberFieldMvpolyCoeffDef_3 w T h_step_52912.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((h_step_38659 P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (h_step_38659 P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have h_step_16246 : ∀ x : K, ∃ c : L, h_step_52912.valuationSubring.valuation x =
      h_step_52912.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := alg_hom_eq_lem_208 w R τ h_step_52912 h_step_41590 hlv h_step_3369 hinj aux_sym_1515 x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ h_step_52912.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ h_step_52912.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      h_step_52912.valuationSubring.valuation (q.eval x) < 1 ∧
        h_step_52912.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      aux_lem_9818 w R τ h_step_52912 h_step_41590 hlv h_step_3369 hinj aux_sym_1515 T h_step_38659 h_step_17229 aux_sym_3318 hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have h_step_44602 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : h_step_52912 β = 1 := by
      simp only [β, map_div₀, hB, aux_sym_1515]
      exact div_self hvb
    have hα' : h_step_52912 α' ≤ 1 := by
      simp only [α', map_div₀, aux_sym_1515]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (aeval_mem_lem_8 T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, aux_sym_1515]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, h_step_206⟩ := hU L K g w h_step_52912.valuationSubring T h_step_49196 hTfin h_step_11989 h_step_16246 hres
  exact ⟨O', h_step_206⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
