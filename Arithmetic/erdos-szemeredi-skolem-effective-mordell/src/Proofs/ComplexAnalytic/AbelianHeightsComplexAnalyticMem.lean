module
public import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter CombinatoricsGraphAnalyticNs4

private lemma complex_analytic_mem_of_ideal_lem_2 {L K : Type*} [Field L] [Field K] [Algebra L K]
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
  obtain ⟨𝔪, h_step_hyp_60104, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := h 𝔪 h_step_hyp_60104
  exact ht (hle log_height_finrank_eq_zero_of_mvpoly_poly_lem)

private lemma complex_analytic_eq_lem_616 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma analytic_prop_of_mvpoly_poly_lem_4
    (hθ : ∀ c : CoreArithmeticNs3768 g M, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : AnalyticOnNhd ℂ (mvpolyPolyDef_760 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyPolyDef_760 i τ (MvPolynomial.C a : MvPolynomial (CoreArithmeticNs3768 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvpolyPolyDef_88]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : mvpolyPolyDef_760 i τ (p + q) = fun z => mvpolyPolyDef_760 i τ p z + mvpolyPolyDef_760 i τ q z :=
      funext fun z => combinatorics_graph_eq_of_mvpoly_poly_lem_46 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvpolyPolyDef_760 i τ (p * MvPolynomial.X c) =
        fun z => mvpolyPolyDef_760 i τ p z * matrixDef_362 M τ z c := by
      funext z
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_82]
      simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
    rw [this]
    exact hp.mul (hθ c)

private lemma poly_eventually_lem_2 (hS : MatrixLinearNs708 i τ ρ) (a : mvpolyPolyDef_804 hM ρ) (p : Polynomial L) :
    ∀ᶠ z in combinatoricsGraphDef_524 g,
      matrixDef_862 i τ (Polynomial.aeval a p) z = (p.map i).eval (matrixDef_862 i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, combinatorics_graph_eventually_lem_2 hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [combinatorics_graph_eventually_lem_18 hS (algebraMap L _ c) (a ^ n),
      combinatorics_graph_eventually_lem_32 (hM := hM) hS c, combinatorics_graph_eventually_lem_6 hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma complex_analytic_eq_of_analytic_lem (hS : MatrixLinearNs708 i τ ρ)
    (hθ : ∀ c : CoreArithmeticNs3768 g M, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ)
    (h_step_hyp_1640 : IsAnalyticAbsExistsPred2) {k : mvpolyPolyDef_804 hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, matrixDef_862 i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := mvpoly_poly_ne_zero_lem_52 k
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [poly_eventually_lem_2 hS k p, combinatorics_graph_eventually_lem_32 (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => mvpolyPolyDef_760 i τ P z - w * mvpolyPolyDef_760 i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (analytic_prop_of_mvpoly_poly_lem_4 hθ P).sub (analyticOnNhd_const.mul (analytic_prop_of_mvpoly_poly_lem_4 hθ Q))
  have log_height_le_lem_26 := combinatorics_graph_eventually_of_mvpoly_poly_lem hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, combinatorics_graph_prop_lem_462 ?_⟩
    filter_upwards [log_height_le_lem_26] with z hz
    have e : matrixDef_862 i τ k z = mvpolyPolyDef_760 i τ P z / mvpolyPolyDef_760 i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact h_step_hyp_1640 g (f w) (hf w) (hex w hw)
    have core_arithmetic_eq_lem_7230 := (eventually_all_finset _).2 hae
    obtain ⟨z, matrix_linear_eq_lem_13028, hz2, hz3⟩ :=
      (core_arithmetic_eq_lem_7230.and ((combinatorics_graph_prop_lem_462 witt_subspace_prop_of_mvpoly_poly_lem_138).and (combinatorics_graph_prop_lem_462 log_height_le_lem_26))).exists
    refine absurd ?_ (matrix_linear_eq_lem_13028 _ hz2)
    have e : matrixDef_862 i τ k z = mvpolyPolyDef_760 i τ P z / mvpolyPolyDef_760 i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma ComplexAnalyticStruct20 (b : CoreArithmeticNs3768 g M) :
    Algebra.FiniteType (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) (mvpolyPolyDef_1234 hM ρ b) := by
  classical
  let gen : CoreArithmeticNs3768 g M → mvpolyPolyDef_1234 hM ρ b := fun c =>
    ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : mvpolyPolyDef_804 hM ρ) (hx : x ∈ mvpolyPolyDef_1234 hM ρ b),
      (⟨x, hx⟩ : mvpolyPolyDef_1234 hM ρ b) ∈
        Algebra.adjoin (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (mvpolyPolyDef_1234 hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (mvpolyPolyDef_1234 hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma complex_analytic_iff_of_ideal_lem {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (h_step_hyp_60104 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have h_inj_hyp_160 : Function.Injective σ := by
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
  have h_inj_hyp_304 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply h_step_hyp_60104.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 h_inj_hyp_304
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 h_inj_hyp_160
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma complex_analytic_iff_of_ideal_analytic_lem (hS : MatrixLinearNs708 i τ ρ)
    (hθ : ∀ c : CoreArithmeticNs3768 g M, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ)
    (h_step_hyp_1640 : IsAnalyticAbsExistsPred2) (b : CoreArithmeticNs3768 g M) (𝔪 : Ideal (mvpolyPolyDef_1234 hM ρ b))
    (h_step_hyp_60104 : 𝔪.IsMaximal) :
    ∃ φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a) ∧
      (∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
        ∀ᵐ z, matrixDef_862 i τ (k : mvpolyPolyDef_804 hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have h_step_hyp_15130 : ∀ c : integralClosure L (mvpolyPolyDef_1234 hM ρ b),
      IsAlgebraic L ((c : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) := fun c =>
    (IsIntegral.map (mvpolyPolyDef_1234 hM ρ b).val c.2).isAlgebraic
  have h_step_hyp_25626 : ∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (mvpolyPolyDef_1234 hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (mvpolyPolyDef_1234 hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (h_step_hyp_15130 c)
    let d₀ : mvpolyPolyDef_1234 hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, h_step_hyp_25626 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (mvpolyPolyDef_1234 hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, matrixDef_862 i τ ((c : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ) z = w :=
    fun c => complex_analytic_eq_of_analytic_lem hS hθ h_step_hyp_1640 (h_step_hyp_15130 c)
  choose σf h_step_hyp_59584 using hconst
  have h_step_hyp_33240 : ∀ a : L, σf (algebraMap L (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) a) = i a :=
    fun a => complex_analytic_eq_lem_616 (h_step_hyp_59584 _) (combinatorics_graph_prop_lem_462 (combinatorics_graph_eventually_lem_32 (hM := hM) hS a))
  let σ : integralClosure L (mvpolyPolyDef_1234 hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using h_step_hyp_33240 1
      map_mul' := fun x y => complex_analytic_eq_lem_616 (h_step_hyp_59584 (x * y)) (by
        filter_upwards [h_step_hyp_59584 x, h_step_hyp_59584 y, combinatorics_graph_prop_lem_462 (combinatorics_graph_eventually_lem_18 hS
          ((x : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ)
          ((y : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using h_step_hyp_33240 0
      map_add' := fun x y => complex_analytic_eq_lem_616 (h_step_hyp_59584 (x + y)) (by
        filter_upwards [h_step_hyp_59584 x, h_step_hyp_59584 y, combinatorics_graph_prop_lem_462 (combinatorics_graph_eventually_lem_2 hS
          ((x : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ)
          ((y : mvpolyPolyDef_1234 hM ρ b) : mvpolyPolyDef_804 hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (mvpolyPolyDef_1234 hM ρ b)) (mvpolyPolyDef_1234 hM ρ b) :=
    ComplexAnalyticStruct20 b
  obtain ⟨φ, h_step_hyp_47476, det_exists_lem_30⟩ := complex_analytic_iff_of_ideal_lem hinv σ 𝔪 h_step_hyp_60104
  refine ⟨φ, fun a => ?_, fun k hk => ?_, det_exists_lem_30⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (mvpolyPolyDef_1234 hM ρ b))
      (mvpolyPolyDef_1234 hM ρ b) a]
    exact (h_step_hyp_47476 _).trans (h_step_hyp_33240 a)
  · filter_upwards [h_step_hyp_59584 ⟨k, h_step_hyp_25626 k hk⟩] with z hz
    exact hz.trans (h_step_hyp_47476 ⟨k, h_step_hyp_25626 k hk⟩).symm

theorem complex_analytic_eq_lem_768 : IsSchemesCurvesEqPred332 := by
  intro hAn h_step_hyp_1640 h_eq_hyp_1110 h_step_hyp_14516 h_step_hyp_52250 g
  obtain ⟨M₁, hM₁, hP⟩ := h_step_hyp_14516 g
  obtain ⟨M₂, hM₂, hL⟩ := h_step_hyp_52250 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, h_step_hyp_50510⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : CoreArithmeticNs3768 g M, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : MatrixLinearNs708 i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, h_eq_hyp_1110 g M τ hτ L i⟩
  refine complex_analytic_mem_of_ideal_lem_2 (mvpolyPolyDef_1234 hM ρ b) (r : mvpolyPolyDef_804 hM ρ) fun 𝔪 h_step_hyp_60104 => ?_
  obtain ⟨φ, h_mvpoly_poly_hyp_50, h_step_hyp_23520, det_exists_lem_30⟩ := complex_analytic_iff_of_ideal_analytic_lem hS hθ h_step_hyp_1640 b 𝔪 h_step_hyp_60104
  obtain ⟨z₀, hz₀, h_step_hyp_44694⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ h_mvpoly_poly_hyp_50 h_step_hyp_23520
  have hU : IsOpen {z : Fin g → ℂ | matrixDef_362 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ h_mvpoly_poly_hyp_50 h_step_hyp_23520 hz₀ h_step_hyp_44694 r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae h_step_hyp_50510⟩
  refine ⟨t, fun ht => hφt ((det_exists_lem_30 t).2 ht), ?_⟩
  rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem]
  exact s.2

end Arithmetic2.AbelianHeights
