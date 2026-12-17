module
public import Proofs.Measure.MeasureIntermediateFieldMvpoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter MeasureIntermediateFieldNs3

private lemma mem_of_ideal_subalgebra_lem_2 {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, h_step_53203, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, aux_sym_1417⟩ := h 𝔪 h_step_53203
  exact ht (hle aux_sym_1417)

private lemma eq_of_complex_lem_651 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma complex_of_mvpoly_lem_4
    (hθ : ∀ c : aux_sym_10374 g M, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ)
    (P : MvPolynomial (aux_sym_10374 g M) L) : AnalyticOnNhd ℂ (auxDef_7016 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : auxDef_7016 i τ (MvPolynomial.C a : MvPolynomial (aux_sym_10374 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvpolyMatrixRingHomDef_3]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : auxDef_7016 i τ (p + q) = fun z => auxDef_7016 i τ p z + auxDef_7016 i τ q z :=
      funext fun z => eq_of_mvpoly_complex_lem_23 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : auxDef_7016 i τ (p * MvPolynomial.X c) =
        fun z => auxDef_7016 i τ p z * aux_sym_3667 M τ z c := by
      funext z
      rw [eq_of_mvpoly_complex_lem_47]
      simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
    rw [this]
    exact hp.mul (hθ c)

private lemma poly_eventually_eq_lem (hS : AuxNs1802 i τ ρ) (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (p : Polynomial L) :
    ∀ᶠ z in measureComplexFilterDef g,
      matrixRingHomComplexDef_15 i τ (Polynomial.aeval a p) z = (p.map i).eval (matrixRingHomComplexDef_15 i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_eq_lem_6 hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [eventually_eq_lem_32 hS (algebraMap L _ c) (a ^ n),
      alg_hom_eventually_eq_lem_4 (hM := hM) hS c, eventually_eq_lem_8 hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma complex_eq_lem_78 (hS : AuxNs1802 i τ ρ)
    (hθ : ∀ c : aux_sym_10374 g M, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ)
    (h_step_1423 : measureComplexDef_3) {k : intermediateFieldMvpolyAlgHomDef_5 hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, matrixRingHomComplexDef_15 i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := aux_lem_5079 k
  have aux_sym_5102 : ∀ᶠ z in measureComplexFilterDef g, matrixRingHomComplexDef_15 i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [poly_eventually_eq_lem hS k p, alg_hom_eventually_eq_lem_4 (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => auxDef_7016 i τ P z - w * auxDef_7016 i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (complex_of_mvpoly_lem_4 hθ P).sub (analyticOnNhd_const.mul (complex_of_mvpoly_lem_4 hθ Q))
  have aux_sym_2075 := eventually_ne_zero_of_mvpoly_lem hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, of_complex_eventually_lem_4 ?_⟩
    filter_upwards [aux_sym_2075] with z hz
    have e : matrixRingHomComplexDef_15 i τ k z = auxDef_7016 i τ P z / auxDef_7016 i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact h_step_1423 g (f w) (hf w) (hex w hw)
    have aux_sym_3246 := (eventually_all_finset _).2 hae
    obtain ⟨z, aux_sym_10234, hz2, hz3⟩ :=
      (aux_sym_3246.and ((of_complex_eventually_lem_4 aux_sym_5102).and (of_complex_eventually_lem_4 aux_sym_2075))).exists
    refine absurd ?_ (aux_sym_10234 _ hz2)
    have e : matrixRingHomComplexDef_15 i τ k z = auxDef_7016 i τ P z / auxDef_7016 i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma aux_lem_29790 (b : aux_sym_10374 g M) :
    Algebra.FiniteType (integralClosure L (aux_sym_9361 hM ρ b)) (aux_sym_9361 hM ρ b) := by
  classical
  let gen : aux_sym_10374 g M → aux_sym_9361 hM ρ b := fun c =>
    ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (hx : x ∈ aux_sym_9361 hM ρ b),
      (⟨x, hx⟩ : aux_sym_9361 hM ρ b) ∈
        Algebra.adjoin (integralClosure L (aux_sym_9361 hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (aux_sym_9361 hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (aux_sym_9361 hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (aux_sym_9361 hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (aux_sym_9361 hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma ring_hom_alg_hom_lem_2 {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (h_step_53203 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have h_step_25961 : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have h_step_49118 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply h_step_53203.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 h_step_49118
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 h_step_25961
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma ring_hom_alg_hom_iff_of_ideal_lem_2 (hS : AuxNs1802 i τ ρ)
    (hθ : ∀ c : aux_sym_10374 g M, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ)
    (h_step_1423 : measureComplexDef_3) (b : aux_sym_10374 g M) (𝔪 : Ideal (aux_sym_9361 hM ρ b))
    (h_step_53203 : 𝔪.IsMaximal) :
    ∃ φ : aux_sym_9361 hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) ∧
      (∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
        ∀ᵐ z, matrixRingHomComplexDef_15 i τ (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have h_step_13358 : ∀ c : integralClosure L (aux_sym_9361 hM ρ b),
      IsAlgebraic L ((c : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) := fun c =>
    (IsIntegral.map (aux_sym_9361 hM ρ b).val c.2).isAlgebraic
  have h_step_22649 : ∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (aux_sym_9361 hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (aux_sym_9361 hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (h_step_13358 c)
    let d₀ : aux_sym_9361 hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, h_step_22649 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (aux_sym_9361 hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, matrixRingHomComplexDef_15 i τ ((c : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) z = w :=
    fun c => complex_eq_lem_78 hS hθ h_step_1423 (h_step_13358 c)
  choose σf h_step_52730 using hconst
  have h_step_29290 : ∀ a : L, σf (algebraMap L (integralClosure L (aux_sym_9361 hM ρ b)) a) = i a :=
    fun a => eq_of_complex_lem_651 (h_step_52730 _) (of_complex_eventually_lem_4 (alg_hom_eventually_eq_lem_4 (hM := hM) hS a))
  let σ : integralClosure L (aux_sym_9361 hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using h_step_29290 1
      map_mul' := fun x y => eq_of_complex_lem_651 (h_step_52730 (x * y)) (by
        filter_upwards [h_step_52730 x, h_step_52730 y, of_complex_eventually_lem_4 (eventually_eq_lem_32 hS
          ((x : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
          ((y : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using h_step_29290 0
      map_add' := fun x y => eq_of_complex_lem_651 (h_step_52730 (x + y)) (by
        filter_upwards [h_step_52730 x, h_step_52730 y, of_complex_eventually_lem_4 (eventually_eq_lem_6 hS
          ((x : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
          ((y : aux_sym_9361 hM ρ b) : intermediateFieldMvpolyAlgHomDef_5 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (aux_sym_9361 hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (aux_sym_9361 hM ρ b)) (aux_sym_9361 hM ρ b) :=
    aux_lem_29790 b
  obtain ⟨φ, h_step_41970, aux_sym_5181⟩ := ring_hom_alg_hom_lem_2 hinv σ 𝔪 h_step_53203
  refine ⟨φ, fun a => ?_, fun k hk => ?_, aux_sym_5181⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (aux_sym_9361 hM ρ b))
      (aux_sym_9361 hM ρ b) a]
    exact (h_step_41970 _).trans (h_step_29290 a)
  · filter_upwards [h_step_52730 ⟨k, h_step_22649 k hk⟩] with z hz
    exact hz.trans (h_step_41970 ⟨k, h_step_22649 k hk⟩).symm

theorem aux_lem_25052 : auxDef_11464 := by
  intro hAn h_step_1423 h_step_6393 h_step_12801 h_step_46249 g
  obtain ⟨M₁, hM₁, hP⟩ := h_step_12801 g
  obtain ⟨M₂, hM₂, hL⟩ := h_step_46249 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, h_step_44700⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : aux_sym_10374 g M, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : AuxNs1802 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, h_step_6393 g M τ hτ L i⟩
  refine mem_of_ideal_subalgebra_lem_2 (aux_sym_9361 hM ρ b) (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) fun 𝔪 h_step_53203 => ?_
  obtain ⟨φ, h_step_18507, h_step_20836, aux_sym_5181⟩ := ring_hom_alg_hom_iff_of_ideal_lem_2 hS hθ h_step_1423 b 𝔪 h_step_53203
  obtain ⟨z₀, hz₀, h_step_39465⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ h_step_18507 h_step_20836
  have hU : IsOpen {z : Fin g → ℂ | aux_sym_3667 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, aux_sym_1417⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ h_step_18507 h_step_20836 hz₀ h_step_39465 r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae h_step_44700⟩
  refine ⟨t, fun ht => hφt ((aux_sym_5181 t).2 ht), ?_⟩
  rw [aux_sym_1417]
  exact s.2

end aux_sym_5167.aux_sym_6953
