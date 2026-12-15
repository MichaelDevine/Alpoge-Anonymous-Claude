module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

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

theorem mvpoly_poly_mono_mem_lem (u : σ → ℤ) (e : ℤ) : Monotone (mvpolyPolyDef_1112 (k := k) u e).F := fun x y hxy G hG =>
  supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun a c hc => (supp_coeff_iff_of_mvpoly_poly_lem_4.1 hG a c hc).trans hxy

theorem mvpoly_poly_mem_lem_202 (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (mvpolyPolyDef_1112 u e).F 0 := by
  refine supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun a d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; rw [algebraMap_eq] at hd; rw [PolynomialRingsNs590.mvpoly_poly_supp_eq_zero_lem_12 hd]; simp
  · simp at hd

theorem core_arithmetic_mem_lem_746 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (mvpolyPolyDef_1112 u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (mvpolyPolyDef_1112 u e).F x := by
  have h := congrArg (fun φ => φ P) (aeval_unique T)
  rw [h]
  exact FilteredRingGrading.mvpoly_poly_supp_le_lem_80 (mvpolyPolyDef_1112 u e) (mvpoly_poly_mono_mem_lem u e) (mvpoly_poly_mem_lem_202 u e) u _ x P hg hP

theorem witt_subspace_eq_lem_404 {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem supp_coeff_mem_of_mvpoly_poly_lem_80 (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (h_step_hyp_57022 : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ PolynomialRingsNs1934 u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  have h := core_arithmetic_mem_lem_746 T (fun v => (u v : ℤ)) 0 0 P ?_ ?_
  · refine (h_step_hyp_57022 _).2 fun c hc => ?_
    have := supp_coeff_iff_of_mvpoly_poly_lem_4.1 h a c hc
    rw [supp_sum_mem_lem_52] at this
    simpa using this
  · intro v core_arithmetic_eq_lem_15176
    have hvt : v ∈ t := (mem_supported.1 hP) (Finset.mem_coe.2 core_arithmetic_eq_lem_15176)
    refine supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => ?_
    have := (h_step_hyp_57022 _).1 (hT v hvt b) c hc
    rw [supp_sum_mem_lem_52, hu v hvt]
    simp only [zero_mul, add_zero, Nat.cast_zero]
    exact_mod_cast this
  · intro c hc
    rw [supp_sum_mem_lem_52]
    exact_mod_cast (h_step_hyp_57022 P).1 hP c hc
end PolynomialRingsNs1368

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem HasHasseSchmidtDerivationKernel.polynomial_rings_le_lem_1686 (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : PolynomialRingsNs1934 w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  have H := PolynomialRingsNs1368.core_arithmetic_mem_lem_746 (T i) (fun v => (w v : ℤ)) 1 N P ?_ ?_
  · intro c hc
    have := PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.1 H a c hc
    rw [supp_sum_mem_lem_52] at this
    omega
  · intro v _
    refine PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [supp_sum_mem_lem_52]
    omega
  · intro c hc
    rw [supp_sum_mem_lem_52]
    exact_mod_cast h c hc

theorem HasHasseSchmidtDerivationKernel.coeff_prop_of_mvpoly_poly_lem_56 (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : PolynomialRingsNs1090 w s P) (i : α)
    (a : ℕ) : PolynomialRingsNs1090 w (s - a) ((T i P).coeff a) := by
  have H := PolynomialRingsNs1368.core_arithmetic_mem_lem_746 (T i) (fun v => -(w v : ℤ)) (-1) (-(s : ℤ)) P ?_ ?_
  · intro c hc
    have := PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.1 H a c hc
    rw [PolynomialRingsNs1368.witt_subspace_eq_lem_404] at this
    omega
  · intro v _
    refine PolynomialRingsNs1368.supp_coeff_iff_of_mvpoly_poly_lem_4.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [PolynomialRingsNs1368.witt_subspace_eq_lem_404]
    omega
  · intro c hc
    rw [PolynomialRingsNs1368.witt_subspace_eq_lem_404]
    have := h c hc
    omega

theorem HasHasseSchmidtDerivationKernel.supp_coeff_lt_of_mvpoly_poly_lem (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} :=
  PolynomialRingsNs1368.supp_coeff_mem_of_mvpoly_poly_lem_80 (T i) _ _ (fun v core_arithmetic_eq_lem_15176 => if_pos core_arithmetic_eq_lem_15176) (PolynomialRingsNs590.supp_iff_of_mvpoly_poly_lem_12 _)
    (fun v core_arithmetic_eq_lem_15176 b => supported_mono (fun u (hu : rk u ≤ rk v) => lt_of_le_of_lt hu core_arithmetic_eq_lem_15176) (hT.supp i v b))
    h a

namespace PolynomialRingsNs1368
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 (hT : HasHasseSchmidtDerivationKernel w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (h_step_hyp_12104 : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨a, G, hG, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  have hat : a ≤ t := ht F a hF (dvd_mul_right _ _)
  obtain ⟨i, hD⟩ := hT.ker F hF
  set D := (T i F).coeff 1 with h_step_hyp_8568
  have h_step_hyp_50136 : Prime F := hF.prime
  have h_finite_hyp_38 : ¬ F ∣ D := by
    intro hdvd
    have hF0 : F ≠ 0 := hF.ne_zero
    have hW : PolynomialRingsNs1934 w (weightedTotalDegree w F) F := (mvpoly_poly_iff_lem_134 _ _).2 le_rfl
    have h1 := hT.polynomial_rings_le_lem_1686 hW i 1
    obtain ⟨c, hc⟩ := (ne_zero_iff).1 hD
    have hc' : c ∈ D.support := mem_support_iff.2 hc
    have hpos := h1 c hc'
    have h_prod_le_hyp_10 : PolynomialRingsNs1934 w (weightedTotalDegree w F - 1) D := fun d hd => by
      have := h1 d hd; omega
    have h2 := h_prod_le_hyp_10.polynomial_rings_eq_lem_88 hD hdvd
    rw [mvpoly_poly_iff_lem_134] at h2
    omega
  obtain ⟨U, hU⟩ : Polynomial.X ∣ T i F - Polynomial.C F := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hT.zero, sub_self]
  have h_le_hyp_6554 : U.coeff 0 = D := by
    have := congrArg (fun q => q.coeff 1) hU
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, one_ne_zero, if_false, sub_zero] at this
    rw [h_step_hyp_8568, this, mul_comm, Polynomial.coeff_mul_X]
  have h_mem_hyp_3206 : T i F = Polynomial.X * U + Polynomial.C F := by rw [← hU]; ring
  obtain ⟨E, hE⟩ : Polynomial.X * U + Polynomial.C F - Polynomial.X * U ∣
      (Polynomial.X * U + Polynomial.C F) ^ a - (Polynomial.X * U) ^ a := sub_dvd_pow_sub_pow _ _ _
  rw [add_sub_cancel_left] at hE
  have h_step_hyp_15638 : T i (F ^ a * G) = Polynomial.X ^ a * (U ^ a * T i G) + Polynomial.C F * (E * T i G) := by
    rw [map_mul, map_pow, h_mem_hyp_3206, ← sub_add_cancel ((Polynomial.X * U + Polynomial.C F) ^ a)
      ((Polynomial.X * U) ^ a), hE]
    ring
  have h_step_hyp_40776 : (T i (F ^ a * G)).coeff a = D ^ a * G + F * (E * T i G).coeff a := by
    rw [h_step_hyp_15638, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have := Polynomial.coeff_X_pow_mul (U ^ a * T i G) a 0
    rw [zero_add] at this
    rw [this, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, h_le_hyp_6554, hT.zero]
  refine ⟨i, a, hat, fun hdvd => ?_⟩
  rw [h_step_hyp_40776] at hdvd
  have h3 : F ∣ D ^ a * G := (dvd_add_left (dvd_mul_right F _)).1 hdvd
  rcases h_step_hyp_50136.dvd_or_dvd h3 with h4 | h4
  · exact h_finite_hyp_38 (h_step_hyp_50136.dvd_of_dvd_pow h4)
  · exact hG h4
end PolynomialRingsNs1368

theorem coreArithmeticDef_1870 [Infinite k] (hT : HasHasseSchmidtDerivationKernel w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : PolynomialRingsNs1934 w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ PolynomialRingsNs1934 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, ConvexMeasureNs1104 T τ → ∀ s, PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w (s - t) (τ Q) := by
  classical
  set S : Set (MvPolynomial σ k) := {Q | ∃ i, ∃ a ≤ t, Q = (T i P).coeff a} with hS
  set W : Submodule k (MvPolynomial σ k) := Submodule.span k S with hW
  have good : ∀ Q ∈ W, PolynomialRingsNs1934 w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, ConvexMeasureNs1104 T τ → ∀ s, PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w (s - t) (τ Q) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, hat, rfl⟩ := hx
      refine ⟨fun c hc => ?_, hT.supp_coeff_lt_of_mvpoly_poly_lem hl i a, fun τ hτ s hs => ?_⟩
      · have := hT.polynomial_rings_le_lem_1686 hN i a c hc; omega
      · rw [hτ]
        exact (hT.coeff_prop_of_mvpoly_poly_lem_56 hs i a).mono (by omega)
    | zero =>
      exact ⟨PolynomialRingsNs1934.mvpoly_poly_eq_lem_20 _, zero_mem _, fun τ _ s _ => by rw [map_zero]; exact PolynomialRingsNs1090.mvpoly_poly_eq_lem_20 _⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, add_mem hx.2.1 hy.2.1, fun τ hτ s hs => by
        rw [map_add]; exact (hx.2.2 τ hτ s hs).add (hy.2.2 τ hτ s hs)⟩
    | smul c x _ hx =>
      exact ⟨hx.1.smul c, Subalgebra.smul_mem _ hx.2.1 c, fun τ hτ s hs => by
        rw [map_smul]; exact (hx.2.2 τ hτ s hs).smul c⟩
  let ι := {q // q ∈ (UniqueFactorizationMonoid.factors P).toFinset}
  let p : ι → Submodule k W := fun q =>
    Submodule.comap W.subtype ((Ideal.span {q.1}).restrictScalars k)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q htop
    have hq := Multiset.mem_toFinset.1 q.2
    obtain ⟨i, a, hat, hnd⟩ := PolynomialRingsNs1368.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 hT hP
      (UniqueFactorizationMonoid.irreducible_of_factor _ hq)
      (UniqueFactorizationMonoid.dvd_of_mem_factors hq) ht
    have hmem : (T i P).coeff a ∈ W := Submodule.subset_span ⟨i, a, hat, rfl⟩
    have h2 : (⟨_, hmem⟩ : W) ∈ p q := htop ▸ Submodule.mem_top
    simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton] at h2
    exact hnd h2
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨h1, h2, h3⟩ := good x.1 x.2
  refine ⟨x.1, WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1)
    fun z hz h_step_hyp_8818 h_step_hyp_31988 => ?_, h1, h2, h3⟩
  obtain ⟨q, hq, h_step_hyp_57614⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz h_step_hyp_8818
  apply hx ⟨q, Multiset.mem_toFinset.2 hq⟩
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  exact h_step_hyp_57614.symm.dvd.trans h_step_hyp_31988

end WittJetPolynomials
