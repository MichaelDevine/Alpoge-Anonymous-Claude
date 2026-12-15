import Proofs.MatrixLinear.PolynomialRingsNs856PolynomialRingsNs1660
import Proofs.MatrixLinear.ZMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs856
open Matrix MvPolynomial Function Filter Topology
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} [Fintype L]
  {w x x' : Fin s → K} {β : LinearRecurrenceNs138 s → L → ℂ} {p : LinearRecurrenceNs138 s} {q : K} {n : ℕ}

lemma deriv_coeff_nat_deg_mem_lem_4 {σ : Type} [Fintype σ] {u : LinearRecurrenceNs138 s → σ → ℂ} {u' : σ → LinearRecurrenceNs138 s →L[ℂ] ℂ} (h : ∀ o, HasFDerivAt (u · o) (u' o) p)
    (Q : MvPolynomial σ ℚ) : HasFDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u p) (pderiv o Q) • u' o) p := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (a : ℂ) p
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, Finset.smul_sum, mul_smul, apply_ite (aeval (u p))]
lemma mvpoly_poly_cont_eq_lem_6 (a : AnalyticAt ℂ β p) (q : K) : AnalyticAt ℂ (fun z => ev (β z) q) p :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _
lemma polynomial_rings_mem_of_mvpoly_poly_lem_210 {σ : Type} {u : σ → K} (m : ∀ i, u i ∈ PolynomialRingsNs1660 L) (G : MvPolynomial σ ℚ) : aeval u G ∈ PolynomialRingsNs1660 L := by
  have := OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_supp_le_lem_98 (PolynomialRingsNs1660 L).val (fun i => ⟨u i, m i⟩) G
  exact (show aeval u G = _ from this) ▸ Subtype.prop _
abbrev polynomial_rings_eq_lem_2610 (y : L → ℂ) (a : K) : ℝ := NormedField.toAbsoluteValue ℂ (ev y a)
variable (δ L₀ n β p) in
def ArtinGaloisNs636 : Prop := ∀ᶠ z in 𝓝 p, AnalyticAt ℂ β z ∧ ArtinGaloisNs1088 (β z) ∧ ∀ q ∈ CoreArithmeticNs428 δ L₀ n, ∀ a,
  fderiv ℂ (fun z => ev (β z) q) z (Pi.single a 1) = ev (β z) (δ a q)

variable (S : AbelianHeightsNs16 δ L₀ w) (hL : CoreArithmeticNs428 δ L₀ (n + 1) ⊆ L)
include S hL
lemma AbelianHeightsNs16.deriv_sum_eq_of_coeff_lem (matrix_linear_eq_lem_6810 : AnalyticAt ℂ β p) (h : ∀ᶠ z in 𝓝 p, ArtinGaloisNs1088 (β z) ∧ ∀ a, ev (β z) (w a) = z a) (m : q ∈ CoreArithmeticNs428 δ L₀ n)
    {Q : MvPolynomial (Option (Fin s)) ℚ} (e : aeval (fun o : Option _ => o.elim q w) Q = 0)
    (ne : ev (β p) (aeval (fun o : Option _ => o.elim q w) (pderiv none Q)) ≠ 0) (a : Fin s) :
    fderiv ℂ (fun z => ev (β z) q) p (Pi.single a 1) = ev (β p) (δ a q) := by
  have IsMatrixLinearLePred76 : ∀ o : Option (Fin s), o.elim q w ∈ CoreArithmeticNs428 δ L₀ n := Option.rec m (S.mem' n)
  have artin_galois_iff_lem_86 := fun o => mvpoly_poly_eq_lem_1820 (hL (.inl (IsMatrixLinearLePred76 o)))
  have t := h.self_of_nhds.1
  have z0 : ∀ y : L → ℂ, ArtinGaloisNs1088 y → ev y 0 = 0 := fun y t => by simpa using t.matrix_linear_eq_of_mvpoly_poly_lem_274 0
  have d := (deriv_coeff_nat_deg_mem_lem_4 (fun o : Option _ => (mvpoly_poly_cont_eq_lem_6 matrix_linear_eq_lem_6810 (o.elim q w)).differentiableAt.hasFDerivAt) Q).unique
    ((hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq (h.mono fun z c => (c.1.comp artin_galois_iff_lem_86 Q).symm.trans (by rw [e, z0 _ c.1])))
  have d1 := congrArg (fun T : LinearRecurrenceNs138 s →L[ℂ] ℂ => T (Pi.single a 1)) d
  have d2 := congrArg (ev (β p)) (OptimalSubvarieties.K.deriv_sum_eq_of_mvpoly_poly_lem_146 (δ a) (fun o : Option _ => o.elim q w) Q)
  rw [e, map_zero, z0 _ t, t.sum_eq_lem_42 (fun _ => polynomial_rings_mem_of_mvpoly_poly_lem_210 artin_galois_iff_lem_86 _) fun o => mvpoly_poly_eq_lem_1820 (hL (S.artin_galois_mem_lem_792 (IsMatrixLinearLePred76 o) a))] at d2
  have d3 : ∀ b, fderiv ℂ (fun z => ev (β z) (w b)) p (Pi.single a 1) = ev (β p) (δ a (w b)) := fun b => by
    rw [EventuallyEq.fderiv_eq (h.mono fun z c => c.2 b), (hasFDerivAt_apply b p).fderiv,
      show δ a (w b) = (1 : Matrix _ _ K) a b from congrFun (congrFun S.dual a) b, one_apply]
    split_ifs with c
    · simpa [c] using (t.matrix_linear_eq_of_mvpoly_poly_lem_274 1).symm
    · simp [c, z0 _ t]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Fintype.sum_option, Option.elim_none,
    Option.elim_some, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, d3, ← t.comp artin_galois_iff_lem_86] at d1 d2
  exact mul_left_cancel₀ ne (add_right_cancel (d1.trans d2))
lemma AbelianHeightsNs16.polynomial_rings_le_of_abs_lem_12 (G : ArtinGaloisNs636 δ L₀ β p n) {j : ℕ} (hx : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ j) (x0 : derivCoeffNatDegDef δ x ≠ 0) (hq : q ∈ CoreArithmeticNs428 δ L₀ j) :
    ∀ l : List (Fin s), j + l.length ≤ n → abs_lt_lem_58 (fun z b a => ev (β z) (matrix_eq_lem_36 δ x b (w a))) l (fun z => ev (β z) q) =ᶠ[𝓝 p]
      fun z => ev (β z) (tensorPower δ x l q)
  | [], _ => .rfl
  | b :: l, hl => by
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have m := mono hl' (submodule_lt_lem_10 hx hq l)
    filter_upwards [(AbelianHeightsNs16.polynomial_rings_le_of_abs_lem_12 G hx x0 hq l hl').fderiv (𝕜 := ℂ), G] with z c d
    refine (congrArg (fun T : LinearRecurrenceNs138 s →L[ℂ] ℂ => T fun a => ev (β z) (matrix_eq_lem_36 δ x b (w a))) c).trans ?_
    rw [tensorPower, S.tot_deg_sum_prod_mem_lem x0, d.2.1.sum_eq_lem_42 (fun a => mvpoly_poly_eq_lem_1820 (hL (deriv_supp_mem_of_mvpoly_poly_lem (fun a => mono ((Nat.le_add_right _ _).trans hl) (hx a))
      (S.mem' n a) b))) fun a => mvpoly_poly_eq_lem_1820 (hL (S.artin_galois_mem_lem_792 m a)), pi_eq_sum_univ' fun a => ev (β z) (matrix_eq_lem_36 δ x b (w a))]
    simp only [map_sum, map_smul, smul_eq_mul, d.2.2 _ m]
lemma AbelianHeightsNs16.bound (G : ArtinGaloisNs636 δ L₀ β p n) {T C : ℝ} {m i e : ℕ} (MatrixLinearNs2180 : 0 ≤ T) (C0 : 0 ≤ C)
    (H : ∀ A (x : ℝ), AnalyticAt ℂ A p → 1 ≤ x → (∀ q ∈ L₀, polynomial_rings_eq_lem_2610 (β p) q ≤ 1 → MatrixLinearNs84 A i (fun z => ev (β z) q) p x) →
      ‖(of (A p)).det‖ ^ m * T ≤ C * x ^ e) {x₀ : Fin s → K} (t₀ : Top δ L₀ (polynomial_rings_eq_lem_2610 (β p)) 0 x₀) (t' : Top δ L₀ (polynomial_rings_eq_lem_2610 (β p)) n x') :
    ∀ k, k * i ≤ n → ∀ x, Top δ L₀ (polynomial_rings_eq_lem_2610 (β p)) (k * i) x → T ^ k * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x₀) ^ (3 ^ i * e) ≤
      (C * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x') ^ m) ^ k * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x) ^ (3 ^ i * e) := by
  obtain ⟨matrix_linear_eq_lem_6810, pt, -⟩ := G.self_of_nhds
  have V := pt.polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
  have r : ∀ j ≤ n, ∀ a ∈ CoreArithmeticNs428 δ L₀ (j + 1), a ∈ PolynomialRingsNs1660 L := fun j h a c => mvpoly_poly_eq_lem_1820 (hL (mono (Nat.succ_le_succ h) c))
  intro k
  induction k with
  | zero => exact fun _ x t => by simpa using pow_le_pow_left₀ (V.nn _) (t.le fun a => ⟨mono (by simp) (t₀.1 a).1, (t₀.1 a).2⟩) _
  | succ k ih =>
    intro hk x₂ t₂
    rw [Nat.succ_mul] at hk t₂
    have hk' : k * i ≤ n := (Nat.le_add_right _ _).trans hk
    obtain ⟨x, t⟩ := S.top V (r _ hk')
    have p0 := S.nat_deg_exists_lem_2 V t
    have x0 : derivCoeffNatDegDef δ x ≠ 0 := fun c => by rw [c, V.zero] at p0; exact p0.false
    have IsMatrixLinearLePred76 := fun a => (t.1 a).1
    have o : 1 ≤ polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x₂) / polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x) :=
      (one_le_div p0).2 (t₂.le fun a => ⟨mono (Nat.le_add_right _ _) (IsMatrixLinearLePred76 a), (t.1 a).2⟩)
    have b := H (fun z b a => ev (β z) (matrix_eq_lem_36 δ x b (w a))) _ (analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => mvpoly_poly_cont_eq_lem_6 matrix_linear_eq_lem_6810 _)
      (one_le_pow₀ (n := 3 ^ i) o) fun q hq witt_subspace_eq_lem_336 l hl => by
        rw [(S.polynomial_rings_le_of_abs_lem_12 hL G IsMatrixLinearLePred76 x0 (mono (Nat.zero_le _) hq) l (by omega)).self_of_nhds]
        exact (S.mvpoly_poly_ideal_eq_zero_lem_10 V (r _ hk) t t₂ (mono (Nat.zero_le _) hq) witt_subspace_eq_lem_336 l (by omega)).trans
          (pow_le_pow_right₀ o (Nat.pow_le_pow_right three_pos hl))
    have d : _ = (of fun b a => ev (β p) (matrix_eq_lem_36 δ x b (w a))).det := pt.det (M := of fun b a => matrix_eq_lem_36 δ x b (w a)) fun b a => r _ hk' _ (deriv_supp_mem_of_mvpoly_poly_lem IsMatrixLinearLePred76 (S.mem' _ a) b)
    rw [S.sum_ne_zero_lem_18 x0, det_nonsing_inv, Ring.inverse_eq_inv] at d
    have d' : ‖(of fun b a => ev (β p) (matrix_eq_lem_36 δ x b (w a))).det‖ = (polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x))⁻¹ :=
      (congrArg norm d.symm).trans (V.core_arithmetic_eq_lem_90 (r _ hk' _ (S.ideal_prime_eq_zero_lem_2 IsMatrixLinearLePred76)) (r _ hk' _ (S.inv' _ _ (S.ideal_prime_eq_zero_lem_2 IsMatrixLinearLePred76))))
    rw [d', ← pow_mul, div_pow, inv_pow, inv_mul_le_iff₀ (pow_pos p0 m), ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ (pow_pos p0 _)] at b
    have c := pow_le_pow_left₀ (V.nn _) (t'.le fun a => ⟨mono hk' (IsMatrixLinearLePred76 a), (t.1 a).2⟩) m
    have n1 := V.nn (derivCoeffNatDegDef δ x')
    have polynomial_rings_not_lem_24 := V.nn (derivCoeffNatDegDef δ x₂)
    calc _ = T * (T ^ k * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x₀) ^ (3 ^ i * e)) := by ring
      _ ≤ T * _ := mul_le_mul_of_nonneg_left (ih hk' x t) MatrixLinearNs2180
      _ = (C * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x') ^ m) ^ k * (T * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x) ^ (3 ^ i * e)) := by ring
      _ ≤ _ * (polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x') ^ m * C * polynomial_rings_eq_lem_2610 (β p) (derivCoeffNatDegDef δ x₂) ^ (3 ^ i * e)) :=
        mul_le_mul_of_nonneg_left (b.trans (by gcongr)) (by positivity)
      _ = _ := by ring

end PureShimura.Z.PolynomialRingsNs856
