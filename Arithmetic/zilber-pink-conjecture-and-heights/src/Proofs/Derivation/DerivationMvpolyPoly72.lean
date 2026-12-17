import Mathlib
import Proofs.Galois.GaloisIntermediateFieldDerivation8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section h_step_3810
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]
theorem mvpoly_aeval_of_list_lem_6 (i : σ) (l : List σ) (r : R) : aux_sym_3053 x δ 𝔇 (i :: l) r =
    δ i (aux_sym_3053 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) * aux_sym_3053 x δ 𝔇 l r := by
  simp only [aux_sym_3053, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem aux_sym_5727 (r : R) : aux_sym_3053 x δ 𝔇 [] r = r := rfl

theorem aux_mem_lem_1662 (h : aux_sym_3464 V x δ 𝔇 d) (i : σ) (n : ℕ) : x i ^ n ∈ V n := by
  induction n with
  | zero => simpa using h.aux_sym_8744.1
  | succ n ih => rw [pow_succ]; exact h.aux_sym_8744.2.2 n 1 _ ih _ (h.aux_sym_8744.2.1 i)

theorem sum_prod_mem_of_finset_lem_30 (h : aux_sym_3464 V x δ 𝔇 d) (μ : σ →₀ ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.aux_sym_8744.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.aux_sym_8744.2.2 _ _ _ (aux_mem_lem_1662 h a _) _ ih

theorem aeval_mem_of_complex_lem (h : aux_sym_3464 V x δ 𝔇 d) (μ : σ →₀ ℕ) (c : ℂ) : aeval x (monomial μ c) ∈ V μ.degree := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have := sum_prod_mem_of_finset_lem_30 h μ μ.support
  rw [Finsupp.degree_apply]
  simpa [Finsupp.prod] using this

theorem mvpoly_aeval_mem_lem_14 (h : aux_sym_3464 V x δ 𝔇 d) (i : σ) : aeval x (pderiv i 𝔇) ∈ V d := by
  classical
  rw [as_sum 𝔇, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v aux_sym_6589 => ?_
  rw [pderiv_monomial]
  by_cases h_step_41242 : v i = 0
  · simp [h_step_41242]
  · have aux_sym_8921 : v.degree = d + 1 := by
      have := h.aux_sym_4684.1 (mem_support_iff.mp aux_sym_6589)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have : (v - Finsupp.single i 1).degree = d := by
      have h2 : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, aux_sym_8921] at h3
      omega
    rw [← this]
    exact aeval_mem_of_complex_lem h _ _

theorem mem_of_list_lem_40 (h : aux_sym_3464 V x δ 𝔇 d) (l : List σ) : ∀ k, ∀ r ∈ V k, aux_sym_3053 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => intro k r hr; simpa [aux_sym_5727] using hr
  | cons i l ih =>
    intro k r hr
    rw [mvpoly_aeval_of_list_lem_6]
    have h1 := (h.aux_sym_1508 i).1 _ _ (ih k r hr)
    have h2 := h.aux_sym_8744.2.2 _ _ _ (mvpoly_aeval_mem_lem_14 h i) _ (ih k r hr)
    have e1 : k + (i :: l).length * d = k + l.length * d + d := by simp [List.length_cons]; ring
    have e2 : k + (i :: l).length * d = d + (k + l.length * d) := by simp [List.length_cons]; ring
    refine Submodule.sub_mem _ (e1 ▸ h1) ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (e2 ▸ h2)

theorem mem_of_ideal_alg_hom_lem_5 (h : aux_sym_3464 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (aux_sym_5952 : aux_sym_7179 V x δ 𝔇 ev O) (y : A) (l : List σ) :
    ∀ i k, ∀ r ∈ V k, r ∈ O y (i + l.length) → aux_sym_3053 x δ 𝔇 l r ∈ O y i := by
  induction l with
  | nil => intro i k r _ hr; simpa [aux_sym_5727] using hr
  | cons a l ih =>
    intro i k r hrk hr
    have e1 : i + (a :: l).length = i + 1 + l.length := by simp; ring
    rw [e1] at hr
    have h1 : aux_sym_3053 x δ 𝔇 l r ∈ O y (i + 1) := ih (i + 1) k r hrk hr
    rw [mvpoly_aeval_of_list_lem_6]
    exact (O y i).sub_mem ((aux_sym_5952.aux_sym_1508 y i _ _ (mem_of_list_lem_40 h l k r hrk)).1 h1 a)
      ((O y i).mul_mem_left _ ((aux_sym_5952.ord y).2 i _ h1).1)

theorem mem_of_ideal_alg_hom_lem_8 {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (aux_sym_5952 : aux_sym_7179 V x δ 𝔇 ev O) (y : A) (t : ℕ) : ∀ i, ∀ r ∈ O y (i + t), r ∈ O y i := by
  induction t with
  | zero => intro i r hr; simpa using hr
  | succ t ih =>
    intro i r hr
    exact ih i r ((aux_sym_5952.ord y).2 (i + t) r (by simpa [Nat.add_assoc] using hr)).1

theorem mem_of_ideal_alg_hom_lem_9 (h : aux_sym_3464 V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (aux_sym_5952 : aux_sym_7179 V x δ 𝔇 ev O) (y : A) (hy : ev y 1 (aeval x 𝔇) ≠ 0) (j k : ℕ) (r : R) (hr : r ∈ V k)
    (hz : ∀ l : List σ, l.length < j → ev y 1 (aux_sym_3053 x δ 𝔇 l r) = 0) : r ∈ O y j := by
  have key : ∀ s, ∀ l : List σ, l.length + s ≤ j → aux_sym_3053 x δ 𝔇 l r ∈ O y s := by
    intro s
    induction s with
    | zero => intro l _; rw [(aux_sym_5952.ord y).1]; exact Submodule.mem_top
    | succ s ih =>
      intro l hl
      have hg := mem_of_list_lem_40 h l k r hr
      refine (aux_sym_5952.aux_sym_1508 y s _ _ hg).2 hy (hz l (by omega)) (fun i => ?_)
      have h1 := ih (i :: l) (by simp; omega)
      have h2 := ih l (by omega)
      rw [mvpoly_aeval_of_list_lem_6] at h1
      have : δ i (aux_sym_3053 x δ 𝔇 l r) = (δ i (aux_sym_3053 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) *
          aux_sym_3053 x δ 𝔇 l r) + ((l.length : R) * aeval x (pderiv i 𝔇)) * aux_sym_3053 x δ 𝔇 l r := by ring
      rw [this]
      exact (O y s).add_mem h1 ((O y s).mul_mem_left _ h2)
  simpa [aux_sym_5727] using key j [] (by simp)

theorem ne_zero_of_alg_hom_complex_lem (h : aux_sym_3464 V x δ 𝔇 d) (φ : R →ₐ[ℂ] ℂ) (hφ : φ (aeval x 𝔇) ≠ 0) : ∃ i, φ (x i) ≠ 0 := by
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  apply hφ
  rw [show φ (aeval x 𝔇) = (φ.comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
  simp only [aux_sym_3246]
  show MvPolynomial.eval (fun _ => (0 : ℂ)) 𝔇 = 0
  rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
  exact h.aux_sym_4684.1.coeff_eq_zero (by simp)

theorem aux_eq_lem_6064 (j L k d : ℕ) (hL : L < j) : (j - L) * d + (k + L * d) = k + j * d := by
  obtain ⟨u, rfl⟩ : ∃ u, j = L + u := ⟨j - L, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring
end h_step_3810

theorem complex_finset_ne_zero_of_card_lem {A : Type} (T : Finset A) (N : ℕ) (hT : T.card ≤ N) (ι : A → ℕ) (hι : ∀ b ∈ T, ι b < N)
    (hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b') (v : A → A → ℂ) (aux_sym_6589 : ∀ b ∈ T, v b b ≠ 0) :
    ∃ s ∈ Finset.range (N * N + 1), ∀ b' ∈ T, ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b ≠ 0 := by
  classical
  let p : A → Polynomial ℂ := fun b' => ∑ b ∈ T, Polynomial.C (v b' b) * Polynomial.X ^ ι b
  have hp0 : ∀ b' ∈ T, p b' ≠ 0 := by
    intro b' hb' h0
    have := congrArg (fun q => Polynomial.coeff q (ι b')) h0
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single b'] at this
    · simp at this; exact aux_sym_6589 b' hb' this
    · intro b hb aux_sym_8036; rw [if_neg]; intro heq; exact aux_sym_8036 (hinj b hb b' hb' heq.symm)
    · intro hn; exact absurd hb' hn
  have aux_sym_8921 : ∀ b' ∈ T, (p b').natDegree ≤ N := fun b' _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun b hb => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_of_lt (hι b hb)))
  have heval : ∀ (s : ℕ) b', (p b').eval (s : ℂ) = ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b := by
    intro s b'; simp [p, Polynomial.eval_finset_sum]
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  have hmaps : Set.MapsTo (fun s : ℕ => (s : ℂ)) (Finset.range (N * N + 1) : Set ℕ)
      (T.biUnion fun b' => (p b').roots.toFinset : Set ℂ) := by
    intro s hs
    obtain ⟨b', hb', h0⟩ := aux_sym_3246 s hs
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨b', hb', (Polynomial.mem_roots (hp0 b' hb')).mpr (by simp only [Polynomial.IsRoot, heval, h0])⟩
  have hcard := Finset.card_le_card_of_injOn _ hmaps (fun a _ b _ h => Nat.cast_injective h)
  have h2 : (T.biUnion fun b' => (p b').roots.toFinset).card ≤ N * N := by
    calc _ ≤ ∑ b' ∈ T, ((p b').roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ b' ∈ T, N := Finset.sum_le_sum fun b' hb' =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (aux_sym_8921 b' hb'))
      _ = T.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right _ hT
  simp at hcard
  omega

theorem aux_lem_25370 : auxDef_3595 := by
  intro e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hR N
  classical
  let M : ℕ := (N * N + 1) ^ N
  refine ⟨(N : ℝ) * M, ?_⟩
  intro A ev O T n P B k F j aux_sym_5952 hT hn hP hS hb
  have h_step_33896 : ∀ b ∈ T, ∃ l : List (Fin (e + 1)), l.length < j ∧ ev b 1 (aux_sym_3053 x δ 𝔇 l F) ≠ 0 := by
    intro b h_step_6004
    by_contra hc
    push Not at hc
    exact (hb b h_step_6004).2 (mem_of_ideal_alg_hom_lem_9 hR aux_sym_5952 b (hb b h_step_6004).1 j k F hS.1 hc)
  have h_step_18435 : ∀ b ∈ T, ∃ i, ev b 1 (x i) ≠ 0 := fun b h_step_6004 => ne_zero_of_alg_hom_complex_lem hR (ev b 1) (hb b h_step_6004).1
  choose! lb hlb using h_step_33896
  choose! ib hib using h_step_18435
  let t : A → R := fun b => x (ib b) ^ ((j - (lb b).length) * d) * aux_decl_385 x δ 𝔇 n (lb b) F
  let ι : A → ℕ := fun b => if hb' : b ∈ T then (T.equivFin ⟨b, hb'⟩ : ℕ) else 0
  have hι : ∀ b ∈ T, ι b < N := fun b hb' => by
    simp only [ι, dif_pos hb']
    exact lt_of_lt_of_le (Fin.is_lt _) hT
  have hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b' := by
    intro b hb1 b' hb2 h_step_51704
    simp only [ι, dif_pos hb1, dif_pos hb2] at h_step_51704
    have := T.equivFin.injective (Fin.ext h_step_51704)
    simpa using this
  have aux_sym_9255 : ∀ b ∈ T, ev b 1 (aux_decl_385 x δ 𝔇 n (lb b) F) ≠ 0 := by
    intro b h_step_6004
    simp only [aux_decl_385, map_smul, smul_eq_mul]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) ?_) (hlb b h_step_6004).2
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have aux_sym_6589 : ∀ b ∈ T, ev b 1 (t b) ≠ 0 := by
    intro b h_step_6004
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hib b h_step_6004)) (aux_sym_9255 b h_step_6004)
  obtain ⟨s, hs, h_step_53037⟩ := complex_finset_ne_zero_of_card_lem T N hT ι hι hinj (fun b' b => ev b' 1 (t b)) aux_sym_6589
  have hsle : s ≤ N * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h_step_1317 : ∀ b ∈ T, aux_decl_385 x δ 𝔇 n (lb b) F ∈ V (k + (lb b).length * d) := fun b _ =>
    Submodule.smul_mem _ _ (mem_of_list_lem_40 hR (lb b) k F hS.1)
  have htV : ∀ b ∈ T, t b ∈ V (k + j * d) := by
    intro b h_step_6004
    have := hR.aux_sym_8744.2.2 _ _ _ (aux_mem_lem_1662 hR (ib b) ((j - (lb b).length) * d)) _ (h_step_1317 b h_step_6004)
    rwa [aux_eq_lem_6064 j _ k d (hlb b h_step_6004).1] at this
  let G : R := ∑ b ∈ T, ((s ^ ι b : ℕ) : R) * t b
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun b h_step_6004 => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (htV b h_step_6004)
  · show (aux_sym_4731 x aux_sym_924).IsIntegralElem G
    refine Finset.sum_induction _ (fun r => (aux_sym_4731 x aux_sym_924).IsIntegralElem r)
      (fun a b ha hb => RingHom.IsIntegralElem.add _ ha hb) ?_ (fun b h_step_6004 => ?_)
    · simpa using (aux_sym_4731 x aux_sym_924).isIntegralElem_map (x := 0)
    · have h1 : (aux_sym_4731 x aux_sym_924).IsIntegralElem ((s ^ ι b : ℕ) : R) := by
        simpa using (aux_sym_4731 x aux_sym_924).isIntegralElem_map (x := ((s ^ ι b : ℕ) : MvPolynomial (Fin (e + 1)) aux_sym_924))
      have h2 : (aux_sym_4731 x aux_sym_924).IsIntegralElem (x (ib b) ^ ((j - (lb b).length) * d)) := by
        have := (aux_sym_4731 x aux_sym_924).isIntegralElem_map (x := (X (ib b) ^ ((j - (lb b).length) * d) :
          MvPolynomial (Fin (e + 1)) aux_sym_924))
        simpa [aux_sym_4731] using this
      have h3 : (aux_sym_4731 x aux_sym_924).IsIntegralElem (aux_decl_385 x δ 𝔇 n (lb b) F) := (hS.2 (lb b)).1
      exact RingHom.IsIntegralElem.mul _ h1 (RingHom.IsIntegralElem.mul _ h2 h3)
  · intro τ χ hχ
    have h_step_4308 : 0 ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by positivity
    have h_step_12338 : ∀ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ ≤
        M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
      intro b h_step_6004
      have hl := (hlb b h_step_6004).1
      have h_step_1307 := (hS.2 (lb b)).2 τ χ hχ
      have hxi : ‖χ (x (ib b))‖ ≤ ‖χ ∘ x‖ := norm_le_pi_norm (χ ∘ x) (ib b)
      have hc : ((s ^ ι b : ℕ) : ℝ) ≤ M := by
        exact_mod_cast (Nat.pow_le_pow_left (by omega : s ≤ N * N + 1) _).trans
          (Nat.pow_le_pow_right (by omega) (le_of_lt (hι b h_step_6004)))
      have eq : ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ =
          ((s ^ ι b : ℕ) : ℝ) * (‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (aux_decl_385 x δ 𝔇 n (lb b) F)‖) := by
        simp only [t, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (aux_decl_385 x δ 𝔇 n (lb b) F)‖ ≤
          Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
        calc _ ≤ ‖χ ∘ x‖ ^ ((j - (lb b).length) * d) *
              (Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + (lb b).length * d)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxi _) h_step_1307 (norm_nonneg _) (by positivity)
          _ = Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              rw [← aux_eq_lem_6064 j _ k d hl, pow_add]; ring
          _ ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : ((lb b).length : ℝ) ≤ j := by exact_mod_cast le_of_lt hl
              nlinarith
      rw [eq]
      exact mul_le_mul hc h1 (by positivity) (by positivity)
    calc ‖χ G‖ = ‖∑ b ∈ T, χ (((s ^ ι b : ℕ) : R) * t b)‖ := by simp only [G, map_sum]
      _ ≤ ∑ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ T, (M : ℝ) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := Finset.sum_le_sum h_step_12338
      _ = T.card * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) := by simp
      _ ≤ N * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
      _ ≤ Real.exp (N * M) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp ((N : ℝ) * M); linarith) h_step_4308
      _ = Real.exp ((N : ℝ) * M + B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
          rw [show ((N : ℝ) * M + B + j * P) = N * M + (B + j * P) by ring, Real.exp_add ((N : ℝ) * M) (B + j * P), mul_assoc]
  · intro b' hb'
    convert h_step_53037 b' hb' using 1
    simp only [G, map_sum, map_mul, Nat.cast_pow, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro y i hF
    refine Ideal.sum_mem _ fun b h_step_6004 => ?_
    have hl := (hlb b h_step_6004).1
    have h1 : aux_sym_3053 x δ 𝔇 (lb b) F ∈ O y (i + (j - (lb b).length)) :=
      mem_of_ideal_alg_hom_lem_5 hR aux_sym_5952 y (lb b) _ k F hS.1 (by rwa [show i + (j - (lb b).length) + (lb b).length = i + j by omega])
    have h2 := mem_of_ideal_alg_hom_lem_8 aux_sym_5952 y _ i _ h1
    have h3 : aux_decl_385 x δ 𝔇 n (lb b) F ∈ O y i := by
      simp only [aux_decl_385]
      rw [Algebra.smul_def]
      exact (O y i).mul_mem_left _ h2
    exact (O y i).mul_mem_left _ ((O y i).mul_mem_left _ h3)

end aux_sym_6671.aux_sym_9728
