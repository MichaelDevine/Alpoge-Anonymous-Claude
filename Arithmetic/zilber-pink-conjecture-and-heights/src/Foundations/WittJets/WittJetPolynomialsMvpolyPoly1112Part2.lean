module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEqPart3

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialRingsNs1368
variable {σ k : Type*} [Field k]

def mvpolyPolyDef_1112 (u : σ → ℤ) (e : ℤ) : FilteredRingGrading (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1 : (MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c + e * a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G * H).coeff a).support, Finsupp.weight u c + e * a ≤ x + y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : Finsupp.weight u d + e * p.1 ≤ x := hG p.1 d hd
    have h2 : Finsupp.weight u f + e * p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith

theorem supp_coeff_iff_of_mvpoly_poly_lem_4 {u : σ → ℤ} {e x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvpolyPolyDef_1112 u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x := Iff.rfl
theorem mvpoly_poly_mono_mem_lem (u : σ → ℤ) (e : ℤ) : Monotone (mvpolyPolyDef_1112 (k := k) u e).F := by
  intro x y hxy G hG
  exact supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun a c hc => (supp_coeff_iff_of_mvpoly_poly_lem_4.1 hG a c hc).trans hxy
theorem mvpoly_poly_mem_lem_202 (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (mvpolyPolyDef_1112 u e).F 0 := by
  refine supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun n d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · rw [MvPolynomial.algebraMap_eq] at hd
    rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hd, h]
    simp
  · simp at hd
theorem core_arithmetic_mem_lem_746 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (mvpolyPolyDef_1112 u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (mvpolyPolyDef_1112 u e).F x := by
  rw [DFunLike.congr_fun (MvPolynomial.aeval_unique T) P]
  exact FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (mvpoly_poly_mono_mem_lem u e) (mvpoly_poly_mem_lem_202 u e) u _ x P hg hP
theorem witt_subspace_eq_lem_404 {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem supp_coeff_mem_of_mvpoly_poly_lem_80 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (h_step_hyp_57022 : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ PolynomialRingsNs1934 u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  rw [h_step_hyp_57022]
  intro c hc
  have := supp_coeff_iff_of_mvpoly_poly_lem_4.1 (core_arithmetic_mem_lem_746 T (fun v => (u v : ℤ)) 0 0 P (fun v core_arithmetic_eq_lem_15176 => supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => by
      have hvt : v ∈ t := mem_supported.1 hP (Finset.mem_coe.2 core_arithmetic_eq_lem_15176)
      have := (h_step_hyp_57022 _).1 (hT v hvt b) c hc
      simp only [supp_sum_mem_lem_52, hu v hvt]
      omega) fun b hb => by simpa [supp_sum_mem_lem_52] using (h_step_hyp_57022 P).1 hP b hb) a c hc
  simp only [supp_sum_mem_lem_52] at this
  omega
end PolynomialRingsNs1368

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem HasHasseSchmidtDerivationKernel.polynomial_rings_le_lem_1686 (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : PolynomialRingsNs1934 w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  intro c hc
  have := PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.1 (PolynomialRingsNs1368.core_arithmetic_mem_lem_746 (T i) (fun v => (w v : ℤ)) 1 N P
    (fun v _ => PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [supp_sum_mem_lem_52]; omega)
    fun b hb => by simpa [supp_sum_mem_lem_52] using h b hb) a c hc
  simp only [supp_sum_mem_lem_52] at this
  omega
theorem HasHasseSchmidtDerivationKernel.coeff_prop_of_mvpoly_poly_lem_56 (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : PolynomialRingsNs1090 w s P) (i : α)
    (a : ℕ) : PolynomialRingsNs1090 w (s - a) ((T i P).coeff a) := by
  intro c hc
  have := PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.1 (PolynomialRingsNs1368.core_arithmetic_mem_lem_746 (T i) (fun v => -(w v : ℤ)) (-1) (-s) P
    (fun v _ => PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [PolynomialRingsNs1368.witt_subspace_eq_lem_404]; omega)
    fun b hb => by simpa [PolynomialRingsNs1368.witt_subspace_eq_lem_404] using h b hb) a c hc
  simp only [PolynomialRingsNs1368.witt_subspace_eq_lem_404] at this
  omega
theorem HasHasseSchmidtDerivationKernel.supp_coeff_lt_of_mvpoly_poly_lem (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} := by
  classical
  exact PolynomialRingsNs1368.supp_coeff_mem_of_mvpoly_poly_lem_80 (T i) _ {v | rk v < l} (fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176])
    (PolynomialRingsNs590.supp_iff_of_mvpoly_poly_lem_12 _) (fun v core_arithmetic_eq_lem_15176 a => supported_mono
      (fun u (hu : rk u ≤ rk v) => show rk u < l from hu.trans_lt core_arithmetic_eq_lem_15176) (hT.supp i v a)) h a
namespace PolynomialRingsNs1368
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 (hT : HasHasseSchmidtDerivationKernel w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (h_step_hyp_12104 : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨m, R, hR, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  obtain ⟨i, hi⟩ := hT.ker F hF
  have val_fld_1424 : ¬ F ∣ (T i F).coeff 1 := fun hd => by
    obtain ⟨c, hc⟩ := support_nonempty.2 hi
    have h1 := hT.polynomial_rings_le_lem_1686 ((mvpoly_poly_iff_lem_134 _ F).2 le_rfl) i 1
    have := (mvpoly_poly_iff_lem_134 _ _).1 (PolynomialRingsNs1934.polynomial_rings_eq_lem_88 (w := w) (N := weightedTotalDegree w F - 1)
      (fun d hd' => by have := h1 d hd'; omega) hi hd)
    have := h1 c hc
    omega
  refine ⟨i, m, ht F m hF (dvd_mul_right _ _), fun hd => ?_⟩
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hF.ne_zero).2
    (_root_.irreducible_iff_prime.1 hF)
  set π := Ideal.Quotient.mk (Ideal.span {F})
  have hπ : ∀ x, π x = 0 ↔ F ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have h0 : ((T i F).map π).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, hT.zero, hπ]
  obtain ⟨A, hA⟩ := Polynomial.X_dvd_iff.2 h0
  have h_ne_zero_hyp_1368 : A.coeff 0 = π ((T i F).coeff 1) := by
    rw [← Polynomial.coeff_map π, hA, Polynomial.coeff_X_mul]
  have h2 : ((T i (F ^ m * R)).map π).coeff m = A.coeff 0 ^ m * π R := by
    rw [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, hA,
      show (Polynomial.X * A) ^ m = Polynomial.X ^ m * A ^ m by ring, mul_assoc,
      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.mul_coeff_zero,
      Polynomial.coeff_map, hT.zero, Polynomial.coeff_zero_eq_eval_zero (A ^ m),
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.coeff_map, (hπ _).2 hd, h_ne_zero_hyp_1368] at h2
  exact mul_ne_zero (pow_ne_zero _ (mt (hπ _).1 val_fld_1424)) (mt (hπ _).1 hR) h2.symm
end PolynomialRingsNs1368

theorem coreArithmeticDef_1870 [Infinite k] (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : PolynomialRingsNs1934 w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ PolynomialRingsNs1934 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, ConvexMeasureNs1104 T τ → ∀ s, PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w (s - t) (τ Q) := by
  classical
  let CoreArithmeticNs3170 : MvPolynomial σ k → Prop := fun Q => PolynomialRingsNs1934 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
    ∀ τ, ConvexMeasureNs1104 T τ → ∀ s, PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w (s - t) (τ Q)
  have h_step_hyp_1428 : ∀ (c : k) Q Q', CoreArithmeticNs3170 Q → CoreArithmeticNs3170 Q' → CoreArithmeticNs3170 (Q + c • Q') := fun c Q Q' h h' =>
    ⟨h.1.add (h'.1.smul c), add_mem h.2.1 (SMulMemClass.smul_mem c h'.2.1), fun τ hτ s hs => by
      rw [map_add, map_smul]
      exact (h.2.2 τ hτ s hs).add ((h'.2.2 τ hτ s hs).smul c)⟩
  have coreArithmeticDef_2922 : ∀ i, ∀ a ≤ t, CoreArithmeticNs3170 ((T i P).coeff a) := fun i a ha =>
    ⟨fun c hc => by
      have := hT.polynomial_rings_le_lem_1686 hN i a c hc
      omega, hT.supp_coeff_lt_of_mvpoly_poly_lem hl i a, fun τ hτ s hs => by
      rw [hτ i P a]
      exact (hT.coeff_prop_of_mvpoly_poly_lem_56 hs i a).mono (by omega)⟩
  have cancel : ∀ (F D : MvPolynomial σ k) (c : k), c ≠ 0 → F ∣ c • D → F ∣ D :=
    fun F D c hc h => by
      rw [← inv_smul_smul₀ hc D, smul_eq_C_mul]
      exact dvd_mul_of_dvd_right h _
  have key : ∀ S : Finset (MvPolynomial σ k), (∀ F ∈ S, Irreducible F ∧ F ∣ P) →
      ∃ Q, CoreArithmeticNs3170 Q ∧ ∀ F ∈ S, ¬ F ∣ Q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨0, ⟨PolynomialRingsNs1934.mvpoly_poly_eq_lem_20 N, zero_mem _, fun τ _ s _ => by
        rw [map_zero]; exact PolynomialRingsNs1090.mvpoly_poly_eq_lem_20 _⟩, by simp⟩
    | insert G S hG ih =>
      intro hS
      obtain ⟨Q₀, h_step_hyp_43780, h_step_hyp_33980⟩ := ih fun F hF => hS F (Finset.mem_insert_of_mem hF)
      obtain ⟨i, a, ha, hD⟩ := PolynomialRingsNs1368.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 hT hP (hS G (by simp)).1 (hS G (by simp)).2 ht
      set D := (T i P).coeff a
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert G S).image fun F =>
        if h : ∃ c : k, F ∣ Q₀ + c • D then h.choose else 0)
      refine ⟨Q₀ + c • D, h_step_hyp_1428 c _ _ h_step_hyp_43780 (coreArithmeticDef_2922 i a ha), fun F hF h_diff_hyp_104 => ?_⟩
      have hex : ∃ c' : k, F ∣ Q₀ + c' • D := ⟨c, h_diff_hyp_104⟩
      have h2 := dvd_sub h_diff_hyp_104 hex.choose_spec
      rw [add_sub_add_left_eq_sub, ← sub_smul] at h2
      have h_finite_hyp_38 := cancel _ _ _ (sub_ne_zero.2 fun h =>
        hc (Finset.mem_image.2 ⟨F, hF, by rw [dif_pos hex, h]⟩)) h2
      obtain rfl | hF := Finset.mem_insert.1 hF
      · exact hD h_finite_hyp_38
      · refine h_step_hyp_33980 F hF ((dvd_add_left ?_).1 h_diff_hyp_104)
        rw [smul_eq_C_mul]
        exact dvd_mul_of_dvd_right h_finite_hyp_38 _
  obtain ⟨Q, hQ, h_lt_hyp_898⟩ := key (UniqueFactorizationMonoid.factors P).toFinset fun F hF =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor F (Multiset.mem_toFinset.1 hF),
      UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 hF)⟩
  refine ⟨Q, ?_, hQ.1, hQ.2.1, hQ.2.2⟩
  refine WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1) fun z hz h_step_hyp_8818 h_step_hyp_31988 => ?_
  obtain ⟨q, hq, h_step_hyp_57614⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz h_step_hyp_8818
  exact h_lt_hyp_898 q (Multiset.mem_toFinset.2 hq) (h_step_hyp_57614.symm.dvd.trans h_step_hyp_31988)
end WittJetPolynomials
