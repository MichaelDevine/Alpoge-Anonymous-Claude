import Mathlib
import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section h_step_hyp_4334
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]
theorem deriv_eq_lem_694 (i : σ) (l : List σ) (r : R) : CombinatoricsGraphNs300 x δ 𝔇 (i :: l) r =
    δ i (CombinatoricsGraphNs300 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) * CombinatoricsGraphNs300 x δ 𝔇 l r := by
  simp only [CombinatoricsGraphNs300, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem combinatorics_graph_mem_lem_210 (r : R) : CombinatoricsGraphNs300 x δ 𝔇 [] r = r := rfl

theorem abs_sum_prod_mem_lem_18 (h : PolynomialRingsNs748 V x δ 𝔇 d) (i : σ) (n : ℕ) : x i ^ n ∈ V n := by
  induction n with
  | zero => simpa using h.matrixLinearDef_1292.1
  | succ n ih => rw [pow_succ]; exact h.matrixLinearDef_1292.2.2 n 1 _ ih _ (h.matrixLinearDef_1292.2.1 i)

theorem deg_abs_sum_mem_lem_2 (h : PolynomialRingsNs748 V x δ 𝔇 d) (μ : σ →₀ ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.matrixLinearDef_1292.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.matrixLinearDef_1292.2.2 _ _ _ (abs_sum_prod_mem_lem_18 h a _) _ ih

theorem submodule_deg_mem_lem (h : PolynomialRingsNs748 V x δ 𝔇 d) (μ : σ →₀ ℕ) (c : ℂ) : aeval x (monomial μ c) ∈ V μ.degree := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have := deg_abs_sum_mem_lem_2 h μ μ.support
  rw [Finsupp.degree_apply]
  simpa [Finsupp.prod] using this

theorem submodule_deriv_deg_eq_zero_lem_2 (h : PolynomialRingsNs748 V x δ 𝔇 d) (i : σ) : aeval x (pderiv i 𝔇) ∈ V d := by
  classical
  rw [as_sum 𝔇, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v core_arithmetic_eq_lem_15176 => ?_
  rw [pderiv_monomial]
  by_cases h_eq_hyp_7176 : v i = 0
  · simp [h_eq_hyp_7176]
  · have IsPolyCoeffNatDegLePred6 : v.degree = d + 1 := by
      have := h.mvpoly_poly_det_exists_lem_2.1 (mem_support_iff.mp core_arithmetic_eq_lem_15176)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have : (v - Finsupp.single i 1).degree = d := by
      have h2 : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, IsPolyCoeffNatDegLePred6] at h3
      omega
    rw [← this]
    exact submodule_deg_mem_lem h _ _

theorem abs_mem_lem_254 (h : PolynomialRingsNs748 V x δ 𝔇 d) (l : List σ) : ∀ k, ∀ r ∈ V k, CombinatoricsGraphNs300 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => intro k r hr; simpa [combinatorics_graph_mem_lem_210] using hr
  | cons i l ih =>
    intro k r hr
    rw [deriv_eq_lem_694]
    have h1 := (h.deriv_sum_eq_of_coeff_lem i).1 _ _ (ih k r hr)
    have h2 := h.matrixLinearDef_1292.2.2 _ _ _ (submodule_deriv_deg_eq_zero_lem_2 h i) _ (ih k r hr)
    have e1 : k + (i :: l).length * d = k + l.length * d + d := by simp [List.length_cons]; ring
    have e2 : k + (i :: l).length * d = d + (k + l.length * d) := by simp [List.length_cons]; ring
    refine Submodule.sub_mem _ (e1 ▸ h1) ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (e2 ▸ h2)

theorem combinatorics_graph_mem_of_ideal_lem_2 (h : PolynomialRingsNs748 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (matrix_eq_zero_lem_168 : ArtinGaloisNs2104 V x δ 𝔇 ev O) (y : A) (l : List σ) :
    ∀ i k, ∀ r ∈ V k, r ∈ O y (i + l.length) → CombinatoricsGraphNs300 x δ 𝔇 l r ∈ O y i := by
  induction l with
  | nil => intro i k r _ hr; simpa [combinatorics_graph_mem_lem_210] using hr
  | cons a l ih =>
    intro i k r hrk hr
    have e1 : i + (a :: l).length = i + 1 + l.length := by simp; ring
    rw [e1] at hr
    have h1 : CombinatoricsGraphNs300 x δ 𝔇 l r ∈ O y (i + 1) := ih (i + 1) k r hrk hr
    rw [deriv_eq_lem_694]
    exact (O y i).sub_mem ((matrix_eq_zero_lem_168.deriv_sum_eq_of_coeff_lem y i _ _ (abs_mem_lem_254 h l k r hrk)).1 h1 a)
      ((O y i).mul_mem_left _ ((matrix_eq_zero_lem_168.ord y).2 i _ h1).1)

theorem combinatorics_graph_mem_of_ideal_lem_8 {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (matrix_eq_zero_lem_168 : ArtinGaloisNs2104 V x δ 𝔇 ev O) (y : A) (t : ℕ) : ∀ i, ∀ r ∈ O y (i + t), r ∈ O y i := by
  induction t with
  | zero => intro i r hr; simpa using hr
  | succ t ih =>
    intro i r hr
    exact ih i r ((matrix_eq_zero_lem_168.ord y).2 (i + t) r (by simpa [Nat.add_assoc] using hr)).1

theorem combinatorics_graph_mem_of_ideal_lem_10 (h : PolynomialRingsNs748 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (matrix_eq_zero_lem_168 : ArtinGaloisNs2104 V x δ 𝔇 ev O) (y : A) (hy : ev y 1 (aeval x 𝔇) ≠ 0) (j k : ℕ) (r : R) (hr : r ∈ V k)
    (hz : ∀ l : List σ, l.length < j → ev y 1 (CombinatoricsGraphNs300 x δ 𝔇 l r) = 0) : r ∈ O y j := by
  have key : ∀ s, ∀ l : List σ, l.length + s ≤ j → CombinatoricsGraphNs300 x δ 𝔇 l r ∈ O y s := by
    intro s
    induction s with
    | zero => intro l _; rw [(matrix_eq_zero_lem_168.ord y).1]; exact Submodule.mem_top
    | succ s ih =>
      intro l hl
      have hg := abs_mem_lem_254 h l k r hr
      refine (matrix_eq_zero_lem_168.deriv_sum_eq_of_coeff_lem y s _ _ hg).2 hy (hz l (by omega)) (fun i => ?_)
      have h1 := ih (i :: l) (by simp; omega)
      have h2 := ih l (by omega)
      rw [deriv_eq_lem_694] at h1
      have : δ i (CombinatoricsGraphNs300 x δ 𝔇 l r) = (δ i (CombinatoricsGraphNs300 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) *
          CombinatoricsGraphNs300 x δ 𝔇 l r) + ((l.length : R) * aeval x (pderiv i 𝔇)) * CombinatoricsGraphNs300 x δ 𝔇 l r := by ring
      rw [this]
      exact (O y s).add_mem h1 ((O y s).mul_mem_left _ h2)
  simpa [combinatorics_graph_mem_lem_210] using key j [] (by simp)

theorem mvpoly_poly_coeff_exists_lem_10 (h : PolynomialRingsNs748 V x δ 𝔇 d) (φ : R →ₐ[ℂ] ℂ) (hφ : φ (aeval x 𝔇) ≠ 0) : ∃ i, φ (x i) ≠ 0 := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  apply hφ
  rw [show φ (aeval x 𝔇) = (φ.comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
  simp only [core_arithmetic_eq_lem_7230]
  show MvPolynomial.eval (fun _ => (0 : ℂ)) 𝔇 = 0
  rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
  exact h.mvpoly_poly_det_exists_lem_2.1.coeff_eq_zero (by simp)

theorem combinatorics_graph_exists_lem_166 (j L k d : ℕ) (hL : L < j) : (j - L) * d + (k + L * d) = k + j * d := by
  obtain ⟨u, rfl⟩ : ∃ u, j = L + u := ⟨j - L, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring
end h_step_hyp_4334

theorem sum_exists_of_card_lem {A : Type} (T : Finset A) (N : ℕ) (hT : T.card ≤ N) (ι : A → ℕ) (hι : ∀ b ∈ T, ι b < N)
    (hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b') (v : A → A → ℂ) (core_arithmetic_eq_lem_15176 : ∀ b ∈ T, v b b ≠ 0) :
    ∃ s ∈ Finset.range (N * N + 1), ∀ b' ∈ T, ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b ≠ 0 := by
  classical
  let p : A → Polynomial ℂ := fun b' => ∑ b ∈ T, Polynomial.C (v b' b) * Polynomial.X ^ ι b
  have hp0 : ∀ b' ∈ T, p b' ≠ 0 := by
    intro b' hb' h0
    have := congrArg (fun q => Polynomial.coeff q (ι b')) h0
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single b'] at this
    · simp at this; exact core_arithmetic_eq_lem_15176 b' hb' this
    · intro b hb coeff_ne_zero_of_val_lem; rw [if_neg]; intro heq; exact coeff_ne_zero_of_val_lem (hinj b hb b' hb' heq.symm)
    · intro hn; exact absurd hb' hn
  have IsPolyCoeffNatDegLePred6 : ∀ b' ∈ T, (p b').natDegree ≤ N := fun b' _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun b hb => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_of_lt (hι b hb)))
  have heval : ∀ (s : ℕ) b', (p b').eval (s : ℂ) = ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b := by
    intro s b'; simp [p, Polynomial.eval_finset_sum]
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have hmaps : Set.MapsTo (fun s : ℕ => (s : ℂ)) (Finset.range (N * N + 1) : Set ℕ)
      (T.biUnion fun b' => (p b').roots.toFinset : Set ℂ) := by
    intro s hs
    obtain ⟨b', hb', h0⟩ := core_arithmetic_eq_lem_7230 s hs
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨b', hb', (Polynomial.mem_roots (hp0 b' hb')).mpr (by simp only [Polynomial.IsRoot, heval, h0])⟩
  have hcard := Finset.card_le_card_of_injOn _ hmaps (fun a _ b _ h => Nat.cast_injective h)
  have h2 : (T.biUnion fun b' => (p b').roots.toFinset).card ≤ N * N := by
    calc _ ≤ ∑ b' ∈ T, ((p b').roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ b' ∈ T, N := Finset.sum_le_sum fun b' hb' =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (IsPolyCoeffNatDegLePred6 b' hb'))
      _ = T.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right _ hT
  simp at hcard
  omega

theorem combinatorics_graph_eq_lem_4772 : IsSumExistsPred40 := by
  intro e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hR N
  classical
  let M : ℕ := (N * N + 1) ^ N
  refine ⟨(N : ℝ) * M, ?_⟩
  intro A ev O T n P B k F j matrix_eq_zero_lem_168 hT hn hP hS hb
  have h_step_hyp_38392 : ∀ b ∈ T, ∃ l : List (Fin (e + 1)), l.length < j ∧ ev b 1 (CombinatoricsGraphNs300 x δ 𝔇 l F) ≠ 0 := by
    intro b h_step_hyp_6868
    by_contra hc
    push Not at hc
    exact (hb b h_step_hyp_6868).2 (combinatorics_graph_mem_of_ideal_lem_10 hR matrix_eq_zero_lem_168 b (hb b h_step_hyp_6868).1 j k F hS.1 hc)
  have h_step_hyp_20834 : ∀ b ∈ T, ∃ i, ev b 1 (x i) ≠ 0 := fun b h_step_hyp_6868 => mvpoly_poly_coeff_exists_lem_10 hR (ev b 1) (hb b h_step_hyp_6868).1
  choose! lb hlb using h_step_hyp_38392
  choose! ib hib using h_step_hyp_20834
  let t : A → R := fun b => x (ib b) ^ ((j - (lb b).length) * d) * polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F
  let ι : A → ℕ := fun b => if hb' : b ∈ T then (T.equivFin ⟨b, hb'⟩ : ℕ) else 0
  have hι : ∀ b ∈ T, ι b < N := fun b hb' => by
    simp only [ι, dif_pos hb']
    exact lt_of_lt_of_le (Fin.is_lt _) hT
  have hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b' := by
    intro b hb1 b' hb2 h_ne_zero_hyp_1932
    simp only [ι, dif_pos hb1, dif_pos hb2] at h_ne_zero_hyp_1932
    have := T.equivFin.injective (Fin.ext h_ne_zero_hyp_1932)
    simpa using this
  have complex_analytic_eq_lem_858 : ∀ b ∈ T, ev b 1 (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F) ≠ 0 := by
    intro b h_step_hyp_6868
    simp only [polynomial_rings_le_of_nat_deg_lem, map_smul, smul_eq_mul]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) ?_) (hlb b h_step_hyp_6868).2
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have core_arithmetic_eq_lem_15176 : ∀ b ∈ T, ev b 1 (t b) ≠ 0 := by
    intro b h_step_hyp_6868
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hib b h_step_hyp_6868)) (complex_analytic_eq_lem_858 b h_step_hyp_6868)
  obtain ⟨s, hs, h_sum_hyp_338⟩ := sum_exists_of_card_lem T N hT ι hι hinj (fun b' b => ev b' 1 (t b)) core_arithmetic_eq_lem_15176
  have hsle : s ≤ N * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h_mem_hyp_112 : ∀ b ∈ T, polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F ∈ V (k + (lb b).length * d) := fun b _ =>
    Submodule.smul_mem _ _ (abs_mem_lem_254 hR (lb b) k F hS.1)
  have htV : ∀ b ∈ T, t b ∈ V (k + j * d) := by
    intro b h_step_hyp_6868
    have := hR.matrixLinearDef_1292.2.2 _ _ _ (abs_sum_prod_mem_lem_18 hR (ib b) ((j - (lb b).length) * d)) _ (h_mem_hyp_112 b h_step_hyp_6868)
    rwa [combinatorics_graph_exists_lem_166 j _ k d (hlb b h_step_hyp_6868).1] at this
  let G : R := ∑ b ∈ T, ((s ^ ι b : ℕ) : R) * t b
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun b h_step_hyp_6868 => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (htV b h_step_hyp_6868)
  · show (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem G
    refine Finset.sum_induction _ (fun r => (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem r)
      (fun a b ha hb => RingHom.IsIntegralElem.add _ ha hb) ?_ (fun b h_step_hyp_6868 => ?_)
    · simpa using (matrixDetDef_42 x MvpolyPolyStruct30).isIntegralElem_map (x := 0)
    · have h1 : (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem ((s ^ ι b : ℕ) : R) := by
        simpa using (matrixDetDef_42 x MvpolyPolyStruct30).isIntegralElem_map (x := ((s ^ ι b : ℕ) : MvPolynomial (Fin (e + 1)) MvpolyPolyStruct30))
      have h2 : (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem (x (ib b) ^ ((j - (lb b).length) * d)) := by
        have := (matrixDetDef_42 x MvpolyPolyStruct30).isIntegralElem_map (x := (X (ib b) ^ ((j - (lb b).length) * d) :
          MvPolynomial (Fin (e + 1)) MvpolyPolyStruct30))
        simpa [matrixDetDef_42] using this
      have h3 : (matrixDetDef_42 x MvpolyPolyStruct30).IsIntegralElem (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F) := (hS.2 (lb b)).1
      exact RingHom.IsIntegralElem.mul _ h1 (RingHom.IsIntegralElem.mul _ h2 h3)
  · intro τ χ hχ
    have h_step_hyp_4904 : 0 ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by positivity
    have h_abs_hyp_36 : ∀ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ ≤
        M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
      intro b h_step_hyp_6868
      have hl := (hlb b h_step_hyp_6868).1
      have h_eq_hyp_196 := (hS.2 (lb b)).2 τ χ hχ
      have hxi : ‖χ (x (ib b))‖ ≤ ‖χ ∘ x‖ := norm_le_pi_norm (χ ∘ x) (ib b)
      have hc : ((s ^ ι b : ℕ) : ℝ) ≤ M := by
        exact_mod_cast (Nat.pow_le_pow_left (by omega : s ≤ N * N + 1) _).trans
          (Nat.pow_le_pow_right (by omega) (le_of_lt (hι b h_step_hyp_6868)))
      have eq : ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ =
          ((s ^ ι b : ℕ) : ℝ) * (‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F)‖) := by
        simp only [t, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F)‖ ≤
          Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
        calc _ ≤ ‖χ ∘ x‖ ^ ((j - (lb b).length) * d) *
              (Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + (lb b).length * d)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxi _) h_eq_hyp_196 (norm_nonneg _) (by positivity)
          _ = Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              rw [← combinatorics_graph_exists_lem_166 j _ k d hl, pow_add]; ring
          _ ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : ((lb b).length : ℝ) ≤ j := by exact_mod_cast le_of_lt hl
              nlinarith
      rw [eq]
      exact mul_le_mul hc h1 (by positivity) (by positivity)
    calc ‖χ G‖ = ‖∑ b ∈ T, χ (((s ^ ι b : ℕ) : R) * t b)‖ := by simp only [G, map_sum]
      _ ≤ ∑ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ T, (M : ℝ) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := Finset.sum_le_sum h_abs_hyp_36
      _ = T.card * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) := by simp
      _ ≤ N * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
      _ ≤ Real.exp (N * M) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp ((N : ℝ) * M); linarith) h_step_hyp_4904
      _ = Real.exp ((N : ℝ) * M + B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
          rw [show ((N : ℝ) * M + B + j * P) = N * M + (B + j * P) by ring, Real.exp_add ((N : ℝ) * M) (B + j * P), mul_assoc]
  · intro b' hb'
    convert h_sum_hyp_338 b' hb' using 1
    simp only [G, map_sum, map_mul, Nat.cast_pow, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro y i hF
    refine Ideal.sum_mem _ fun b h_step_hyp_6868 => ?_
    have hl := (hlb b h_step_hyp_6868).1
    have h1 : CombinatoricsGraphNs300 x δ 𝔇 (lb b) F ∈ O y (i + (j - (lb b).length)) :=
      combinatorics_graph_mem_of_ideal_lem_2 hR matrix_eq_zero_lem_168 y (lb b) _ k F hS.1 (by rwa [show i + (j - (lb b).length) + (lb b).length = i + j by omega])
    have h2 := combinatorics_graph_mem_of_ideal_lem_8 matrix_eq_zero_lem_168 y _ i _ h1
    have h3 : polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n (lb b) F ∈ O y i := by
      simp only [polynomial_rings_le_of_nat_deg_lem]
      rw [Algebra.smul_def]
      exact (O y i).mul_mem_left _ h2
    exact (O y i).mul_mem_left _ ((O y i).mul_mem_left _ h3)

end PureShimura.CombinatoricsGraphNs948
