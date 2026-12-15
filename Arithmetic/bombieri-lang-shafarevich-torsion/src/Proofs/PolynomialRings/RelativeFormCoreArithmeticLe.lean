module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open _root_.Arithmetic2.AbelianHeights.Dual Polynomial
open scoped NNReal

namespace PolynomialRingsNs1218

variable (w : Valuation ℂ ℝ≥0)

theorem core_arithmetic_le_lem_6190 {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem prod_le_lem_130 {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
    (hg : ∀ i ∈ s, w (g i) ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ ε) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      refine (mul_le_mul' (hf j (Finset.mem_insert_self j s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq ?_
      exact one_mul ε
    · rw [map_mul, map_prod]
      refine (mul_le_mul' (h j (Finset.mem_insert_self j s))
        (Finset.prod_le_one fun i hi => hg i (Finset.mem_insert_of_mem hi))).trans_eq (mul_one ε)

theorem coeff_le_lem_22 {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem polynomial_rings_le_of_coeff_lem_6 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem deriv_eq_lem_212 {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem deriv_le_of_coeff_lem_4 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (coeff_ne_zero_of_val_lem : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne coeff_ne_zero_of_val_lem).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (polynomial_rings_le_of_coeff_lem_6 w hm hP hy) (polynomial_rings_le_of_coeff_lem_6 w hm hP hγ)

theorem polynomial_rings_exists_of_deriv_lem {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (coeff_ne_zero_of_val_lem : P.roots ≠ 0)
    (diff_deriv_eq_lem_12 : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, artin_galois_exists_of_submodule_matrix_lem⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 coeff_ne_zero_of_val_lem)
  rw [Multiset.mem_toFinset] at hβ
  have h_step_hyp_50636 : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, h_step_hyp_50636, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (diff_deriv_eq_lem_12 β h_step_hyp_50636).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := artin_galois_exists_of_submodule_matrix_lem γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
    have e : β - γ = (β - y) + (y - γ) := by ring
    simp only [Function.comp_apply]
    rw [e]
    exact w.map_add_le ((w.map_sub_swap β y).trans_le hγ') le_rfl
  have hP : w (P.eval y) = w (y - β) * w (((P.roots.erase β).map (y - ·)).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm, ← Multiset.cons_erase hβ, Multiset.map_cons, Multiset.prod_cons,
      map_mul, Multiset.cons_erase hβ]
  by_contra hlt
  rw [not_le] at hlt
  have : c * c < w (P.eval y) := by
    rw [hP]
    exact (mul_lt_mul_of_pos_right hlt hc).trans_le (mul_le_mul' le_rfl hQ)
  exact absurd (hy.trans_lt' (by rwa [sq])) (lt_irrefl _)

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem mvpoly_poly_le_lem_14 {σ : Type*} {P : MvPolynomial σ ArtinGaloisStruct462} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap ArtinGaloisStruct462 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem mvpoly_poly_supp_le_lem_20 {σ : Type*} {P : MvPolynomial σ ArtinGaloisStruct462} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap ArtinGaloisStruct462 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (prod_le_lem_130 w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => core_arithmetic_le_lem_6190 w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem mvpoly_poly_eq_lem_2018 {L' : Ground} {τ : ℂ ≃+* ℂ} (hτ : ConvexMeasureFixedNs τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) ArtinGaloisStruct462} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end PolynomialRingsNs1218

open PolynomialRingsNs1218 in
public theorem polynomial_rings_eq_lem_7256 : IsArtinGaloisExistsPred558 → IsMvpolyPolySumNeZeroPred2 := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn h_mem_hyp_3192 hroots hθ hT hu hy
  obtain ⟨-, zmodDef_48, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : ArtinGaloisStruct462, IsIntegral ℤ c → w (algebraMap ArtinGaloisStruct462 ℂ c) ≤ 1 := fun c hc => (zmodDef_48 c).trans_le (hint c hc)
  have h_eq_hyp_8556 : w (n : ℂ) = s.v (n : ArtinGaloisStruct462) := by rw [← map_natCast (algebraMap ArtinGaloisStruct462 ℂ) n, zmodDef_48]
  set c := s.v (n : ArtinGaloisStruct462)
  have h_step_hyp_51278 : ∀ z : ℤ, IsIntegral ℤ (z : ArtinGaloisStruct462) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ArtinGaloisStruct462) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using h_step_hyp_51278 n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have log_height_le_lem_26 : ∀ x : ArtinGaloisStruct462, IsMvpolyPolyExistsPred82 x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have h_le_hyp_6890 : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_ne_zero_hyp_810 : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap ArtinGaloisStruct462 ℂ)]; exact hC _ (h_step_hyp_51278 _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, h_eq_hyp_8556]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (h_le_hyp_6890 _)
  have h_step_hyp_20508 : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (h_ne_zero_hyp_810 i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) ArtinGaloisStruct462, IsMvpolyPolyExistsPred82 (abelianHeightsDef_36 u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) ArtinGaloisStruct462 := fun i => MvPolynomial.C (u₀ i : ArtinGaloisStruct462) +
      MvPolynomial.C ((n : ArtinGaloisStruct462) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = abelianHeightsDef_36 u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ArtinGaloisStruct462) 0 f P
      have core_arithmetic_eq_zero_lem_46 : (fun i => MvPolynomial.eval₂Hom (RingHom.id ArtinGaloisStruct462) 0 (f i)) = fun i => (u₀ i : ArtinGaloisStruct462) := by
        funext i; simp [f]
      rw [core_arithmetic_eq_zero_lem_46] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have coeff_ne_zero_of_val_lem : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (abelianHeightsDef_36 u₀ P) := log_height_le_lem_26 _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 coeff_ne_zero_of_val_lem)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) ArtinGaloisStruct462 →+* ℂ := (MvPolynomial.aeval u).toRingHom with matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_step_hyp_40776 : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    mvpoly_poly_le_lem_14 w (fun d => hC _ (hE.matrix_linear_mem_lem_64.2 k d).2) hx
  have h_mono_hyp_14 : (Φ.map ev).Monic := hE.monic.map _
  have h_step_hyp_22054 : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact h_step_hyp_40776 u h_step_hyp_20508 k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := polynomial_rings_le_of_coeff_lem_6 w h_mono_hyp_14 h_step_hyp_22054 hyr
  refine ⟨lower l hE.leading, hy1, fun N τ h_le_hyp_5110 hN hτ h_step_hyp_13324 polynomial_rings_eq_lem_148 => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  set φ₀ := Φ.map (abelianHeightsDef_36 u₀) with hφ₀
  set h_eq_hyp_2736 := φ₀.map (algebraMap ArtinGaloisStruct462 ℂ) with h_step_hyp_21684
  have he₀ : ∀ P, algebraMap ArtinGaloisStruct462 ℂ (abelianHeightsDef_36 u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [abelianHeightsDef_36]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [abelianHeightsDef_36]
  have h_step_hyp_49588 : h_eq_hyp_2736.Monic := (hE.monic.map _).map _
  have h_step_hyp_42014 : ∀ k, w (h_eq_hyp_2736.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact h_step_hyp_40776 _ h_ne_zero_hyp_810 k
  have h_step_hyp_47216 : w (h_eq_hyp_2736.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (h_eq_hyp_2736.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (mvpoly_poly_supp_le_lem_20 w (fun d => hC _ (hE.matrix_linear_mem_lem_64.2 k d).2) h_ne_zero_hyp_810 h_step_hyp_20508 fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) ArtinGaloisStruct462 →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact mvpoly_poly_le_lem_14 w (fun d => hC _ ((hab k).2 d).2) hx
  have h_step_hyp_61460 : h_eq_hyp_2736 = Φ.map ((algebraMap ArtinGaloisStruct462 ℂ).comp (abelianHeightsDef_36 u₀)) := by rw [h_step_hyp_21684, hφ₀, Polynomial.map_map]
  have h_le_hyp_1148 : ∀ β, h_eq_hyp_2736.IsRoot β → c ≤ w (h_eq_hyp_2736.derivative.eval β) := by
    intro β hβ
    have h_le_hyp_2972 := polynomial_rings_le_of_coeff_lem_6 w h_step_hyp_49588 h_step_hyp_42014 hβ
    rw [h_step_hyp_61460] at hβ ⊢
    refine (log_height_le_lem_26 _ hr).trans ?_
    rw [← zmodDef_48, show algebraMap ArtinGaloisStruct462 ℂ (abelianHeightsDef_36 u₀ r) = ((algebraMap ArtinGaloisStruct462 ℂ).comp (abelianHeightsDef_36 u₀)) r from rfl,
      ← deriv_eq_lem_212 heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (coeff_le_lem_22 w (hbc _ _ h_ne_zero_hyp_810 (fun P => he₀ P)) h_le_hyp_2972)
  have h_ne_zero_hyp_1760 : h_eq_hyp_2736.roots ≠ 0 := by
    intro h0
    have h1 : h_eq_hyp_2736 = 1 := by rw [(IsAlgClosed.splits h_eq_hyp_2736).eq_prod_roots_of_monic h_step_hyp_49588, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap ArtinGaloisStruct462 ℂ).comp (abelianHeightsDef_36 u₀)), ← h_step_hyp_61460, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := h_mono_hyp_14.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, h_eq_hyp_9130⟩ := polynomial_rings_exists_of_deriv_lem w h_step_hyp_49588 hc0 h_ne_zero_hyp_1760 h_le_hyp_1148 h_step_hyp_47216
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap ArtinGaloisStruct462 ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap ArtinGaloisStruct462 ℂ).injective).1 hβ)
  have h_step_hyp_38728 : τ (algebraMap ArtinGaloisStruct462 ℂ α) = algebraMap ArtinGaloisStruct462 ℂ α := hτ ⟨α, hα⟩
  have h_le_hyp_9822 : algebraMap ArtinGaloisStruct462 ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap ArtinGaloisStruct462 ℂ α) / n) ≤ 1 := by
    rw [map_div₀, h_eq_hyp_8556]; exact div_le_one_of_le₀ h_eq_hyp_9130 hc0.le
  have h_eq_hyp_4402 := polynomial_rings_eq_lem_148 _ (N.div_mem (N.sub_mem h_le_hyp_5110 h_le_hyp_9822) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap ArtinGaloisStruct462 ℂ α) / n) - (y - algebraMap ArtinGaloisStruct462 ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, h_step_hyp_38728, map_natCast]; ring
  rw [e, map_div₀, h_eq_hyp_8556, div_lt_one hc0] at h_eq_hyp_4402
  have h_step_hyp_45300 : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, matrix_linear_eq_of_mvpoly_poly_lem_12, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        mvpoly_poly_eq_lem_2018 hτ h_step_hyp_13324 fun d => h_mem_hyp_3192 (hE.matrix_linear_mem_lem_64.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have h_le_hyp_6196 := (deriv_le_of_coeff_lem_4 w h_mono_hyp_14 h_step_hyp_22054 hyr h_step_hyp_45300 coeff_ne_zero_of_val_lem).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt h_eq_hyp_4402)
  have h_eq_hyp_6426 : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← deriv_eq_lem_212 heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (coeff_le_lem_22 w (hbc _ _ h_step_hyp_20508 fun P => rfl) hy1)
  exact lt_irrefl _ (h_eq_hyp_6426.trans_lt h_le_hyp_6196)

end Arithmetic2.AbelianHeights.RelativeForm
