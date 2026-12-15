module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart2
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.CoreArithmeticStepNs2 → k[X][Y]}

section Helpers

variable {x y : K} {H : k[X][Y]} {n : ℕ}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_7390 (hH : aevalAeval x y H = 0) {w : ℕ} {u v : k[X][Y]} (h : H ∣ u - v) :
    derivDef_126 x y H n w u = derivDef_126 x y H n w v := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg (aevalAeval x y) hc
  rw [map_sub, map_mul, hH, zero_mul, sub_eq_zero] at e
  rw [derivDef_126, derivDef_126, e]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_10476 (u : k[X][Y]) : derivDef_126 x y H n 0 u = aevalAeval x y u := by
  simp [derivDef_126]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_6126 (w : ℕ) (u v : k[X][Y]) :
    derivDef_126 x y H n w (u + v) = derivDef_126 x y H n w u + derivDef_126 x y H n w v := by
  simp [derivDef_126, add_div]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem sum_mem_lem_894 {α : Type} (s : Finset α) (w : ℕ) (u : α → k[X][Y]) :
    derivDef_126 x y H n w (∑ a ∈ s, u a) = ∑ a ∈ s, derivDef_126 x y H n w (u a) := by
  simp [derivDef_126, map_sum, Finset.sum_div]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_18 (P : CoreArithmeticNs226 k K) (f : K) (m : ℕ) : P.nat_deg_exists_lem (f ^ m) = m * P.nat_deg_exists_lem f := by
  rw [← zpow_natCast, P.artin_galois_eq_zero_lem_668]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_le_lem_138 {P : CoreArithmeticNs226 k K} {D : CoreArithmeticNs1746 k K} {f : K} (hf : f ≠ 0) (h : f ∈ matrixDef_200 D) :
    -D P ≤ P.nat_deg_exists_lem f := by
  have h' : P.1 f ≤ WithZero.exp (D P) := h P
  rw [P.sum_eq_zero_lem_206 hf, WithZero.exp_le_exp] at h'
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_iff_lem_226 {P : CoreArithmeticNs226 k K} {D : CoreArithmeticNs1746 k K} {f : K} (hf : f ≠ 0) :
    ArtinGaloisNs998 D f P ↔ P.nat_deg_exists_lem f = -D P := by
  rw [ArtinGaloisNs998, P.sum_eq_zero_lem_206 hf]
  constructor
  · intro h
    have := WithZero.exp_injective h
    omega
  · intro h
    rw [h, neg_neg]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_ne_zero_lem_78 {P : CoreArithmeticNs226 k K} {D : CoreArithmeticNs1746 k K} {f : K} (h : ArtinGaloisNs998 D f P) : f ≠ 0 := by
  rintro rfl
  rw [ArtinGaloisNs998, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem abs_lt_lem_12 {P : CoreArithmeticNs226 k K} {a b : K} (hb : b ≠ 0) (h : a ≠ 0 → P.nat_deg_exists_lem b < P.nat_deg_exists_lem a) : P.1 a < P.1 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 hb)
  · rw [P.sum_eq_zero_lem_206 ha, P.sum_eq_zero_lem_206 hb, WithZero.exp_lt_exp]
    have := h ha
    omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem val_le_of_mvpoly_poly_lem_2 (P : CoreArithmeticNs226 k K) {x : K} (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial j a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, map_mul]
    exact mul_le_one' h hx

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem inj_nat_deg_le_lem (P : CoreArithmeticNs226 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 :=
  (P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])

end Helpers

theorem CoreArithmeticNs2576.ArtinGaloisHelpersNs.core_arithmetic_prop_lem_1658 {β : CoreArithmeticNs2576 σ} {π : k[X]} {a : Fin β.r → k}
    (h : β.ArtinGaloisHelpersNs (G σ.polynomial_rings_eq_lem_6236) N π a) (hA : σ.MatrixLinearNs52 ξ υ G N) (hd : π.natDegree = β.d)
    (ha : Function.Injective a) : β.ArtinGaloisNs1884 ξ (σ.artinGaloisDef_68 ξ υ G N) π a := by
  obtain ⟨h_step_hyp_52800, hsep, hΔ⟩ := hA.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have h_ne_zero_hyp_1506 : aevalAeval ξ υ (G σ.polynomial_rings_eq_lem_6236) = 0 := h_step_hyp_52800.aeval_eq_zero
  have nat_deg_lt_fld_2 : 0 < π.natDegree := hd ▸ β.d_pos
  set n := σ.coreArithmeticDef_362
  set t := aeval ξ π with ht
  set f := σ.artinGaloisDef_68 ξ υ G N
  set s0 := σ.s σ.polynomial_rings_eq_lem_6236 0
  set τ : Fin β.r → K := fun i => t - algebraMap k K (a i) with hτ
  have h_step_hyp_56356 : Transcendental k t := (finrank_nat_deg_eq_lem hsep.1 nat_deg_lt_fld_2).1
  have h_le_hyp_8702 : ∀ i, τ i ≠ 0 := fun i e => h_step_hyp_56356 (by
    rw [hτ, sub_eq_zero] at e
    rw [e]
    exact isAlgebraic_algebraMap _)
  have h_step_hyp_7254 : ∀ s, f s = derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (σ.wt s) (N s) := fun s => rfl
  have h_le_hyp_2570 : σ.wt s0 = 4 := σ.prop_fld_1860 _ _
  have h_le_hyp_9928 : σ.artinGaloisDef_798 ξ υ G N σ.polynomial_rings_eq_lem_6236 0 = f s0 := by
    rw [h_step_hyp_7254, h_le_hyp_2570]
    rfl
  have h_ne_zero_hyp_946 : f s0 ≠ 0 := h_le_hyp_9928 ▸ hA.nat_deg_eq_lem_198.ne_zero σ.polynomial_rings_eq_lem_6236
  have e1 : (∏ i, τ i) * f s0 ^ β.m = f β.eta * aeval ξ (derivative π) := by
    have e := artin_galois_eq_lem_7390 (n := n) (w := 4 * β.m) h_ne_zero_hyp_1506 h.eta
    have L : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (4 * β.m)
        ((∏ i, C (π - C (a i))) * N s0 ^ β.m) = (∏ i, τ i) * f s0 ^ β.m := by
      rw [show 4 * β.m = 0 + β.m * 4 by ring, artin_galois_eq_lem_6374, artin_galois_eq_lem_4288, artin_galois_eq_lem_10476, map_prod, h_step_hyp_7254,
        h_le_hyp_2570]
      simp [hτ, ht]
    have R : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (4 * β.m)
        (N β.eta * (C (derivative π) * derivative (G σ.polynomial_rings_eq_lem_6236) ^ σ.coreArithmeticDef_362)) =
        f β.eta * aeval ξ (derivative π) := by
      rw [← β.prop_fld_1804, artin_galois_eq_lem_6374, h_step_hyp_7254]
      congr 1
      rw [derivDef_126, map_mul, map_pow, aevalAeval_C, one_mul, mul_div_assoc, div_self (pow_ne_zero _ hΔ),
        mul_one]
    rw [← L, ← R]
    exact e
  have e2 : ∀ i e, τ i * f (β.bot i e) = f (β.top i e) * f β.eta ^ (e.val + 1) := by
    intro i e
    have e' := artin_galois_eq_lem_7390 (n := n) (w := σ.wt (β.bot i e)) h_ne_zero_hyp_1506 (h.factor i e)
    have L : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (σ.wt (β.bot i e)) (C (π - C (a i)) * N (β.bot i e)) =
        τ i * f (β.bot i e) := by
      rw [← zero_add (σ.wt (β.bot i e)), artin_galois_eq_lem_6374, artin_galois_eq_lem_10476]
      simp [hτ, ht, h_step_hyp_7254]
    have R : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (σ.wt (β.bot i e)) (N (β.top i e) * N β.eta ^ (e.val + 1)) =
        f (β.top i e) * f β.eta ^ (e.val + 1) := by
      rw [β.submodule_eq_zero_of_abs_lem, artin_galois_eq_lem_6374, artin_galois_eq_lem_4288]
    rw [← L, ← R]
    exact e'
  have matrix_linear_eq_lem_9940 : ∀ i, f s0 ^ β.M = τ i * f (β.val_fld_4172 i) +
      ∑ e, f (β.val_fld_888 i e) * (f (β.top i e) * f (β.bot i e)) := by
    intro i
    have e' := artin_galois_eq_lem_7390 (n := n) (w := 4 * β.M) h_ne_zero_hyp_1506 (h.artin_galois_eq_lem_1140 i)
    have L : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (4 * β.M) (N s0 ^ β.M) = f s0 ^ β.M := by
      rw [show 4 * β.M = β.M * 4 by ring, artin_galois_eq_lem_4288, h_step_hyp_7254, h_le_hyp_2570]
    have R : derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) n (4 * β.M) (C (π - C (a i)) * N (β.val_fld_4172 i) +
        ∑ e, N (β.val_fld_888 i e) * (N (β.top i e) * N (β.bot i e))) =
        τ i * f (β.val_fld_4172 i) + ∑ e, f (β.val_fld_888 i e) * (f (β.top i e) * f (β.bot i e)) := by
      rw [artin_galois_eq_lem_6126, sum_mem_lem_894]
      congr 1
      · rw [← β.prop_fld_124 i, ← zero_add (σ.wt (β.val_fld_4172 i)), artin_galois_eq_lem_6374, artin_galois_eq_lem_10476]
        simp [hτ, ht, h_step_hyp_7254]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← β.prop_fld_14 i e, ← mul_assoc, artin_galois_eq_lem_6374, artin_galois_eq_lem_6374, mul_assoc]
    rw [← L, ← R]
    exact e'
  have h_prod_ne_zero_hyp : (∏ i, τ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h_le_hyp_8702 i
  have h_prod_ne_zero_hyp_2 : (∏ i, τ i) * f s0 ^ β.m ≠ 0 := mul_ne_zero h_prod_ne_zero_hyp (pow_ne_zero _ h_ne_zero_hyp_946)
  rw [e1] at h_prod_ne_zero_hyp_2
  have h_le_hyp_11142 : f β.eta ≠ 0 := left_ne_zero_of_mul h_prod_ne_zero_hyp_2
  have h_ne_zero_hyp_512 : aeval ξ (derivative π) ≠ 0 := right_ne_zero_of_mul h_prod_ne_zero_hyp_2
  have hdt : matrixLinearDef_196 k ξ t = aeval ξ (derivative π) := by
    rw [ht, Derivation.map_aeval, artin_galois_eq_lem_9070 hsep, smul_eq_mul, mul_one]
  have primeSpectrumIdealPrimeDef : IsDerivCoeffExistsPred2 k t := (artin_galois_iff_lem_552 hsep).2 (hdt ▸ h_ne_zero_hyp_512)
  have h_step_hyp_40606 : ∀ P, artinGaloisDef_216 k t P = submoduleSuppDef k ξ P + P.nat_deg_exists_lem (aeval ξ (derivative π)) := by
    intro P
    rw [← artin_galois_ne_zero_lem_34 primeSpectrumIdealPrimeDef, artin_galois_eq_lem_1198 hsep primeSpectrumIdealPrimeDef, Finsupp.add_apply, supp_eq_lem_4, hdt]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (P : CoreArithmeticNs226 k K) s, f s ≠ 0 → -(σ.wt s * submoduleSuppDef k ξ P) ≤ P.nat_deg_exists_lem (f s) := by
    intro P s hs
    have := artin_galois_le_lem_138 (P := P) hs (hA.mem s)
    simpa [Finsupp.smul_apply, smul_eq_mul] using this
  have h_step_hyp_4112 : ∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem (∏ i, τ i) + β.m * P.nat_deg_exists_lem (f s0) =
      P.nat_deg_exists_lem (f β.eta) + P.nat_deg_exists_lem (aeval ξ (derivative π)) := by
    intro P
    have := congrArg P.nat_deg_exists_lem e1
    rwa [P.artin_galois_ne_zero_lem_4 h_prod_ne_zero_hyp (pow_ne_zero _ h_ne_zero_hyp_946), P.artin_galois_ne_zero_lem_4 h_le_hyp_11142 h_ne_zero_hyp_512, artin_galois_eq_lem_18] at this
  have h_step_hyp_5474 : ∀ P : CoreArithmeticNs226 k K, P.1 ξ ≤ 1 → P.nat_deg_exists_lem (f s0) = -(4 * submoduleSuppDef k ξ P) := by
    intro P hP
    have hc := ((hA.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).toIsChart.artin_galois_iff_lem_610 P).1
      (by rw [← WittSubspaceNs8.artinGaloisDef_1550, hA.prop_fld_1428]; exact hP)
    rw [h_le_hyp_9928] at hc
    rw [(artin_galois_iff_lem_226 h_ne_zero_hyp_946).1 hc]
    simp [Finsupp.smul_apply]
  have hinf : ∀ P : CoreArithmeticNs226 k K, ¬P.1 ξ ≤ 1 → P.nat_deg_exists_lem ξ = -1 ∧ P.nat_deg_exists_lem t = -β.d := by
    intro P hP
    have h1 := hA.discr_log_prime_le_lem P
    have h2 : P.nat_deg_exists_lem ξ < 0 := lt_of_not_ge fun c => hP ((P.val_eq_zero_lem_16 _).1 c)
    have hξ : P.nat_deg_exists_lem ξ = -1 := by omega
    refine ⟨hξ, ?_⟩
    have e := congrArg (· P) (nat_deg_eq_lem_130 ξ nat_deg_lt_fld_2)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, supp_eq_lem_4, hξ] at e
    rw [hd] at e
    have core_arithmetic_exists_lem_828 : (0 : ℤ) < β.d := by exact_mod_cast β.d_pos
    rw [← ht, show max (- -1 : ℤ) 0 = 1 by norm_num, mul_one] at e
    omega
  have hreg : ∀ P : CoreArithmeticNs226 k K, P.1 ξ ≤ 1 → P.1 t ≤ 1 := fun P hP => val_le_of_mvpoly_poly_lem_2 P hP π
  have h_step_hyp_2876 : ∀ (P : CoreArithmeticNs226 k K) i, P.1 ξ ≤ 1 → P.1 (τ i) ≤ 1 := fun P i hP =>
    P.1.map_sub_le (hreg P hP) (inj_nat_deg_le_lem P _)
  have h_step_hyp_36684 : ∀ P : CoreArithmeticNs226 k K, P.1 ξ ≤ 1 → 0 ≤ artinGaloisDef_216 k t P := fun P hP =>
    (P.val_eq_zero_lem_16 _).2 (artin_galois_le_lem_686 P (hreg P hP))
  refine ⟨ha, primeSpectrumIdealPrimeDef, ?_, ?_, hinf⟩
  ·
    intro P hP h_step_hyp_31498
    have hu : ∀ i, P.1 (τ i) = 1 := fun i => le_antisymm (h_step_hyp_2876 P i hP) (not_lt.1 (h_step_hyp_31498 i))
    have hpr : P.nat_deg_exists_lem (∏ i, τ i) = 0 := by
      rw [CoreArithmeticNs226.nat_deg_exists_lem, map_prod, Finset.prod_eq_one fun i _ => hu i]
      simp
    have h1 := h_step_hyp_4112 P
    have h2 := h_step_hyp_5474 P hP
    have h3 := polynomial_rings_le_of_mvpoly_poly_lem_152 P β.eta h_le_hyp_11142
    have h4 := h_step_hyp_40606 P
    have h5 := h_step_hyp_36684 P hP
    have hw := β.prop_fld_1804
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast hw
    rw [hpr, h2] at h1
    show artinGaloisDef_216 k t P = 0
    have key : artinGaloisDef_216 k t P = -(P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P) := by
      linear_combination h4 - h1 + (submoduleSuppDef k ξ P) * hw'
    linarith
  ·
    intro P i hPi
    have h_step_hyp_45554 : P.1 (τ i) < 1 := hPi
    have hP : P.1 ξ ≤ 1 := by
      by_contra hP
      have h1 := (hinf P hP).2
      have hti : t = τ i + algebraMap k K (a i) := by simp [hτ]
      have h2 : P.1 t ≤ 1 := by
        rw [hti]
        exact P.1.map_add_le h_step_hyp_45554.le (inj_nat_deg_le_lem P _)
      have := (P.val_eq_zero_lem_16 t).2 h2
      have := β.d_pos
      omega
    have hu : ∀ j, j ≠ i → P.1 (τ j) = 1 := by
      intro j hj
      have hij : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hj (ha e).symm
      have hji : τ j = algebraMap k K (a i - a j) + τ i := by
        simp only [hτ, map_sub]
        ring
      rw [hji, Valuation.map_add_eq_of_lt_left, P.2.2 _ hij]
      rw [P.2.2 _ hij]
      exact h_step_hyp_45554
    have hpr : P.nat_deg_exists_lem (∏ j, τ j) = P.nat_deg_exists_lem (τ i) := by
      unfold CoreArithmeticNs226.nat_deg_exists_lem
      rw [map_prod, Finset.prod_eq_single i (fun j _ hj => hu j hj) (fun h => absurd (Finset.mem_univ i) h)]
    have h_le_hyp_3212 : 1 ≤ P.nat_deg_exists_lem (τ i) := by
      have := (P.val_lt_lem_2 (h_le_hyp_8702 i)).2 h_step_hyp_45554
      omega
    have h0 := h_step_hyp_5474 P hP
    have hg0 : f s0 ^ β.M ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_946
    have h_step_hyp_3640 : P.nat_deg_exists_lem (f s0 ^ β.M) = -(4 * β.M * submoduleSuppDef k ξ P) := by
      rw [artin_galois_eq_lem_18, h0]
      ring
    obtain ⟨e, he0, he⟩ : ∃ e, f (β.val_fld_888 i e) * (f (β.top i e) * f (β.bot i e)) ≠ 0 ∧
        P.nat_deg_exists_lem (f (β.val_fld_888 i e) * (f (β.top i e) * f (β.bot i e))) ≤ P.nat_deg_exists_lem (f s0 ^ β.M) := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      have hlt : P.1 (τ i * f (β.val_fld_4172 i) + ∑ e, f (β.val_fld_888 i e) * (f (β.top i e) * f (β.bot i e))) <
          P.1 (f s0 ^ β.M) := by
        refine Valuation.map_add_lt _ (abs_lt_lem_12 hg0 fun hc => ?_)
          (Valuation.map_sum_lt _ ((_root_.map_ne_zero _).2 hg0) fun e _ => abs_lt_lem_12 hg0 (coeff_ne_zero_of_val_lem e))
        have hc' := right_ne_zero_of_mul hc
        rw [P.artin_galois_ne_zero_lem_4 (h_le_hyp_8702 i) hc', h_step_hyp_3640]
        have hl := polynomial_rings_le_of_mvpoly_poly_lem_152 P (β.val_fld_4172 i) hc'
        have hw : ((σ.wt (β.val_fld_4172 i) : ℕ) : ℤ) = 4 * β.M := by exact_mod_cast β.prop_fld_124 i
        rw [hw] at hl
        linarith
      rw [← matrix_linear_eq_lem_9940 i] at hlt
      exact lt_irrefl _ hlt
    have hc0 := left_ne_zero_of_mul he0
    have val_prod_le_lem_4 := right_ne_zero_of_mul he0
    have matrix_linear_exists_lem_1318 := left_ne_zero_of_mul val_prod_le_lem_4
    have polynomial_rings_eq_lem_496 := right_ne_zero_of_mul val_prod_le_lem_4
    rw [P.artin_galois_ne_zero_lem_4 hc0 val_prod_le_lem_4, P.artin_galois_ne_zero_lem_4 matrix_linear_exists_lem_1318 polynomial_rings_eq_lem_496, h_step_hyp_3640] at he
    have lc := polynomial_rings_le_of_mvpoly_poly_lem_152 P _ hc0
    have lt := polynomial_rings_le_of_mvpoly_poly_lem_152 P _ matrix_linear_exists_lem_1318
    have lb := polynomial_rings_le_of_mvpoly_poly_lem_152 P _ polynomial_rings_eq_lem_496
    have hW : ((σ.wt (β.val_fld_888 i e) : ℕ) : ℤ) + σ.wt (β.top i e) + σ.wt (β.bot i e) = 4 * β.M := by
      exact_mod_cast β.prop_fld_14 i e
    have h_le_hyp_4372 : (σ.wt (β.val_fld_888 i e) : ℤ) * submoduleSuppDef k ξ P + σ.wt (β.top i e) * submoduleSuppDef k ξ P +
        σ.wt (β.bot i e) * submoduleSuppDef k ξ P = 4 * β.M * submoduleSuppDef k ξ P := by
      rw [← hW]
      ring
    have h_step_hyp_4814 : P.nat_deg_exists_lem (f (β.top i e)) = -(σ.wt (β.top i e) * submoduleSuppDef k ξ P) := by linarith
    have h_step_hyp_30366 : P.nat_deg_exists_lem (f (β.bot i e)) = -(σ.wt (β.bot i e) * submoduleSuppDef k ξ P) := by linarith
    have hf2 := congrArg P.nat_deg_exists_lem (e2 i e)
    rw [P.artin_galois_ne_zero_lem_4 (h_le_hyp_8702 i) polynomial_rings_eq_lem_496, P.artin_galois_ne_zero_lem_4 matrix_linear_exists_lem_1318 (pow_ne_zero _ h_le_hyp_11142), artin_galois_eq_lem_18, h_step_hyp_4814, h_step_hyp_30366] at hf2
    push_cast at hf2
    have hwb : ((σ.wt (β.bot i e) : ℕ) : ℤ) = σ.wt (β.top i e) + (e.val + 1) * σ.wt β.eta := by
      exact_mod_cast β.submodule_eq_zero_of_abs_lem i e
    have hfac : P.nat_deg_exists_lem (τ i) = (e.val + 1) * (P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P) := by
      linear_combination hf2 + submoduleSuppDef k ξ P * hwb
    have h1 := h_step_hyp_4112 P
    rw [hpr, h0] at h1
    have h4 := h_step_hyp_40606 P
    have hw' : ((σ.wt β.eta : ℕ) : ℤ) + 1 = 4 * β.m := by exact_mod_cast β.prop_fld_1804
    have key : artinGaloisDef_216 k t P = P.nat_deg_exists_lem (τ i) - (P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P) := by
      linear_combination h4 - h1 + submoduleSuppDef k ξ P * hw'
    have diff_deriv_eq_lem_12 : matrixLinearDef_196 k P.u (τ i) = matrixLinearDef_196 k P.u t := by simp [hτ]
    have h_step_hyp_31706 : matrixLinearDef_196 k P.u t ≠ 0 := (artin_galois_iff_lem_552 (artin_galois_exists_lem_894 P)).1 primeSpectrumIdealPrimeDef
    have hb := artin_galois_le_lem_3214 P (h_le_hyp_8702 i)
    rw [diff_deriv_eq_lem_12, P.sum_eq_zero_lem_206 h_step_hyp_31706, WithZero.exp_le_exp] at hb
    have hq : P.nat_deg_exists_lem (τ i) - 1 ≤ artinGaloisDef_216 k t P := by
      show _ ≤ P.nat_deg_exists_lem (matrixLinearDef_196 k P.u t)
      linarith
    have h_le_hyp_1830 : P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P = 1 := by
      have hle : P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P ≤ 1 := by linarith
      rcases le_or_gt (P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P) 0 with hn | hn
      · have : ((e.val : ℤ) + 1) * (P.nat_deg_exists_lem (f β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
        linarith
      · omega
    refine ⟨e, ?_, ?_, h_le_hyp_11142, h_le_hyp_1830, ?_, ?_⟩
    · show P.nat_deg_exists_lem (τ i) = _
      rw [hfac, h_le_hyp_1830, mul_one]
    · show artinGaloisDef_216 k t P = _
      rw [key, hfac, h_le_hyp_1830]
      ring
    · rw [artin_galois_iff_lem_226 matrix_linear_exists_lem_1318, h_step_hyp_4814]
      simp [Finsupp.smul_apply]
    · rw [artin_galois_iff_lem_226 polynomial_rings_eq_lem_496, h_step_hyp_30366]
      simp [Finsupp.smul_apply]

theorem CoreArithmeticNs2576.MatrixLinearNs118.core_arithmetic_prop_lem_1658 {β : CoreArithmeticNs2576 σ} {x : σ.AbsVariant6 → k} {y : β.CoeffAbsVariant → k}
    (h : CoreArithmeticNs2576.MatrixLinearNs118 y x) (hA : WittSubspaceNs8.MatrixLinearNs2520 x ξ υ) :
    β.ArtinGaloisNs1884 ξ (σ.artinGaloisDef_68 ξ υ (WittSubspaceNs8.mvpolyPolyDef_636 x) (WittSubspaceNs8.coreArithmeticDef_2572 x)) (CoreArithmeticNs2576.coeffSumDef_10 y)
      (CoreArithmeticNs2576.coreArithmeticDef_1636 y) := by
  have IsPolyCoeffNatDegLePred6 : (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
    simpa only [← C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j : Fin β.d => y (.coeff j)
  refine h.identities.core_arithmetic_prop_lem_1658 hA.toMatrixLinearNs52 ?_ fun i j hij => ?_
  · rw [CoreArithmeticNs2576.coeffSumDef_10, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · by_contra coeff_ne_zero_of_val_lem
    have := h.inverse i j coeff_ne_zero_of_val_lem
    rw [hij, sub_self, zero_mul] at this
    exact zero_ne_one this

end Arithmetic2.CurveReduction
