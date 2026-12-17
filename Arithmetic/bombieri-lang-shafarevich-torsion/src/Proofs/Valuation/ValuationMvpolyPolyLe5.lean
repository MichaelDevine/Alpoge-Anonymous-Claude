module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open _root_.aux_sym_5167.aux_sym_6953.Dual Polynomial
open scoped NNReal

namespace ValuationMvpolyNs3

variable (w : Valuation ℂ ℝ≥0)

theorem aux_le_lem_9752 {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem prod_le_of_nnreal_finset_lem {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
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

theorem eval_le_of_poly_complex_lem {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem aux_le_lem_5135 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem eval_eq_of_poly_ring_hom_lem_2 {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem eval_le_of_poly_complex_lem_3 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (aux_sym_8036 : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne aux_sym_8036).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (aux_le_lem_5135 w hm hP hy) (aux_le_lem_5135 w hm hP hγ)

theorem le_of_poly_complex_lem_2 {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (aux_sym_8036 : P.roots ≠ 0)
    (aux_sym_2511 : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, aux_sym_2099⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 aux_sym_8036)
  rw [Multiset.mem_toFinset] at hβ
  have h_step_44835 : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, h_step_44835, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (aux_sym_2511 β h_step_44835).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := aux_sym_2099 γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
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

variable [Algebra aux_sym_7787 ℂ]

theorem aeval_le_of_mvpoly_lem_2 {σ : Type*} {P : MvPolynomial σ aux_sym_7787} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap aux_sym_7787 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem mvpoly_aeval_le_of_alg_hom_lem {σ : Type*} {P : MvPolynomial σ aux_sym_7787} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap aux_sym_7787 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (prod_le_of_nnreal_finset_lem w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => aux_le_lem_9752 w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem mvpoly_aeval_eq_of_ring_hom_lem_11 {L' : aux_decl_563} {τ : ℂ ≃+* ℂ} (hτ : AuxNs5938 τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) aux_sym_7787} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end ValuationMvpolyNs3

open ValuationMvpolyNs3 in
public theorem aux_lem_32517 : algHomComplexDef_22 → mvpolyRingHomSubfieldDef := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn h_step_41376 hroots hθ hT hu hy
  obtain ⟨-, aux_sym_1515, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : aux_sym_7787, IsIntegral ℤ c → w (algebraMap aux_sym_7787 ℂ c) ≤ 1 := fun c hc => (aux_sym_1515 c).trans_le (hint c hc)
  have h_step_48919 : w (n : ℂ) = s.v (n : aux_sym_7787) := by rw [← map_natCast (algebraMap aux_sym_7787 ℂ) n, aux_sym_1515]
  set c := s.v (n : aux_sym_7787)
  have h_step_45405 : ∀ z : ℤ, IsIntegral ℤ (z : aux_sym_7787) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := aux_sym_7787) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using h_step_45405 n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have aux_sym_2075 : ∀ x : aux_sym_7787, auxDef_3593 x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have h_step_24761 : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_step_22970 : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap aux_sym_7787 ℂ)]; exact hC _ (h_step_45405 _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, h_step_48919]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (h_step_24761 _)
  have h_step_18142 : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (h_step_22970 i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) aux_sym_7787, auxDef_3593 (aux_sym_636 u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) aux_sym_7787 := fun i => MvPolynomial.C (u₀ i : aux_sym_7787) +
      MvPolynomial.C ((n : aux_sym_7787) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = aux_sym_636 u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id aux_sym_7787) 0 f P
      have aux_sym_706 : (fun i => MvPolynomial.eval₂Hom (RingHom.id aux_sym_7787) 0 (f i)) = fun i => (u₀ i : aux_sym_7787) := by
        funext i; simp [f]
      rw [aux_sym_706] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have aux_sym_8036 : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (aux_sym_636 u₀ P) := aux_sym_2075 _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 aux_sym_8036)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) aux_sym_7787 →+* ℂ := (MvPolynomial.aeval u).toRingHom with aux_sym_398
  have h_step_36023 : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    aeval_le_of_mvpoly_lem_2 w (fun d => hC _ (hE.aux_sym_545.2 k d).2) hx
  have h_step_24514 : (Φ.map ev).Monic := hE.monic.map _
  have h_step_19498 : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact h_step_36023 u h_step_18142 k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := aux_le_lem_5135 w h_step_24514 h_step_19498 hyr
  refine ⟨lower l hE.leading, hy1, fun N τ h_step_18367 hN hτ h_step_11749 aux_sym_446 => ?_⟩
  by_contra aux_sym_8036
  set φ₀ := Φ.map (aux_sym_636 u₀) with hφ₀
  set h_step_15726 := φ₀.map (algebraMap aux_sym_7787 ℂ) with h_step_19190
  have he₀ : ∀ P, algebraMap aux_sym_7787 ℂ (aux_sym_636 u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [aux_sym_636]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [aux_sym_636]
  have h_step_43897 : h_step_15726.Monic := (hE.monic.map _).map _
  have h_step_37059 : ∀ k, w (h_step_15726.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact h_step_36023 _ h_step_22970 k
  have h_step_41736 : w (h_step_15726.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (h_step_15726.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (mvpoly_aeval_le_of_alg_hom_lem w (fun d => hC _ (hE.aux_sym_545.2 k d).2) h_step_22970 h_step_18142 fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) aux_sym_7787 →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact aeval_le_of_mvpoly_lem_2 w (fun d => hC _ ((hab k).2 d).2) hx
  have h_step_54386 : h_step_15726 = Φ.map ((algebraMap aux_sym_7787 ℂ).comp (aux_sym_636 u₀)) := by rw [h_step_19190, hφ₀, Polynomial.map_map]
  have h_step_4154 : ∀ β, h_step_15726.IsRoot β → c ≤ w (h_step_15726.derivative.eval β) := by
    intro β hβ
    have h_step_10953 := aux_le_lem_5135 w h_step_43897 h_step_37059 hβ
    rw [h_step_54386] at hβ ⊢
    refine (aux_sym_2075 _ hr).trans ?_
    rw [← aux_sym_1515, show algebraMap aux_sym_7787 ℂ (aux_sym_636 u₀ r) = ((algebraMap aux_sym_7787 ℂ).comp (aux_sym_636 u₀)) r from rfl,
      ← eval_eq_of_poly_ring_hom_lem_2 heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (eval_le_of_poly_complex_lem w (hbc _ _ h_step_22970 (fun P => he₀ P)) h_step_10953)
  have h_step_47186 : h_step_15726.roots ≠ 0 := by
    intro h0
    have h1 : h_step_15726 = 1 := by rw [(IsAlgClosed.splits h_step_15726).eq_prod_roots_of_monic h_step_43897, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap aux_sym_7787 ℂ).comp (aux_sym_636 u₀)), ← h_step_54386, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := h_step_24514.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, h_step_52303⟩ := le_of_poly_complex_lem_2 w h_step_43897 hc0 h_step_47186 h_step_4154 h_step_41736
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap aux_sym_7787 ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap aux_sym_7787 ℂ).injective).1 hβ)
  have h_step_34208 : τ (algebraMap aux_sym_7787 ℂ α) = algebraMap aux_sym_7787 ℂ α := hτ ⟨α, hα⟩
  have h_step_35014 : algebraMap aux_sym_7787 ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap aux_sym_7787 ℂ α) / n) ≤ 1 := by
    rw [map_div₀, h_step_48919]; exact div_le_one_of_le₀ h_step_52303 hc0.le
  have h_step_25136 := aux_sym_446 _ (N.div_mem (N.sub_mem h_step_18367 h_step_35014) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap aux_sym_7787 ℂ α) / n) - (y - algebraMap aux_sym_7787 ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, h_step_34208, map_natCast]; ring
  rw [e, map_div₀, h_step_48919, div_lt_one hc0] at h_step_25136
  have h_step_39992 : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, aux_sym_398, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        mvpoly_aeval_eq_of_ring_hom_lem_11 hτ h_step_11749 fun d => h_step_41376 (hE.aux_sym_545.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have h_step_22265 := (eval_le_of_poly_complex_lem_3 w h_step_24514 h_step_19498 hyr h_step_39992 aux_sym_8036).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt h_step_25136)
  have h_step_37040 : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← eval_eq_of_poly_ring_hom_lem_2 heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (eval_le_of_poly_complex_lem w (hbc _ _ h_step_18142 fun P => rfl) hy1)
  exact lt_irrefl _ (h_step_37040.trans_lt h_step_22265)

end aux_sym_5167.aux_sym_6953.AuxNs108
