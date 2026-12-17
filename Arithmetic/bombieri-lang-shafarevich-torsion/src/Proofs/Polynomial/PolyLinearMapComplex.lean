import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.LinearMap.LinearMapComplexDerivEq

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_8648

theorem of_complex_lem_652 {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : finsetAevalDef_2 n T) (a : U * U' = 1) (b : U' * U = 1) :
    finsetAevalDef_2 n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold finsetAevalDef_2 at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem eq_of_complex_lem_593 (L : algHomComplexListDef) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : finsetAevalDef_2 n T) (w : aux_sym_7418 T X (-2)) (k : ℕ) :
    (1 - aux_sym_4638 n (k + 1) T) * X * aux_sym_4638 n (k + 1) T = X * aux_sym_297 n k T ∧ aux_sym_297 n k T * X * aux_sym_4638 n k T = aux_sym_297 n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (aux_sym_297 n k T) (aux_sym_4638 n k T) := aux_sym_8686 o k
  have e : aux_sym_4638 n (k + 1) T = aux_sym_4638 n k T + aux_sym_297 n k T := sum_range_succ _ _
  have a : aux_sym_4638 n (k + 1) T * X = X * aux_sym_4638 n k T := by
    rw [aux_sym_4638, aux_sym_4638, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (aux_sym_4638 n k T + aux_sym_297 n k T) - X * r.aux_sym_9571 - X * r.aux_sym_6220
  · linear_combination (norm := noncomm_ring) -aux_sym_297 n k T * a + r.aux_sym_6514 * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem aux_lem_19454 {T X : A} (h : star T = T) (w : aux_sym_7418 T X (-2)) : aux_sym_7418 T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold aux_sym_7418
  rw [← neg_inj, ← this, neg_sub]

theorem aux_eq_lem_15026 (L : algHomComplexListDef) {T : A} (h : star T = T) : (∀ k, star (aux_sym_297 n k T) = aux_sym_297 n k T) ∧ star (aux_sym_178 n T) = aux_sym_178 n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem aux_sym_4025 (h : AuxNs5872 auxDef_12699 n O N θ U U') (hs : s ∈ O) :
    AuxNs5872 auxDef_12699 n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.aux_sym_8744, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem aux_sym_8187 (h : AuxNs5872 auxDef_12699 n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      AuxNs3684 n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have aux_sym_4629 : ∀ t ∈ O, ∀ (X : A) (c : ℂ), aux_sym_7418 (N t) X c → aux_sym_7418 (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold aux_sym_7418 at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => of_complex_lem_652 (h.aux_sym_8744 t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨aux_sym_4629 t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := aux_sym_4629 t ht _ _ (aux_lem_19454 (h.aux_sym_8744 t ht).2 (h.wt t ht v))
    change aux_sym_7418 _ (-(U t * star (θ t v) * U' t)) 2
    unfold aux_sym_7418 at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem aux_sym_216 [FiniteDimensional ℂ B] (aux_sym_9350 : complexDerivNormDef_5) (L : algHomComplexListDef) (fd : linearMapComplexDef_35) (aux_sym_6347 : linearMapComplexDerivDef)
    (h : AuxNs5872 auxDef_12699 n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (aux_sym_8753 : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, complexEventuallyNhdsDef_25 (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * aux_sym_297 n 0 (N t) = aux_sym_297 n 0 (N s) * U t * aux_sym_297 n 0 (N t)) ∧
    aux_sym_4312 s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := aux_sym_8187 h
  have aux_sym_2908 := fun t ht => (L A n _).2.2.1 (mv.aux_sym_8744 t ht)
  have aux_sym_9989 := fun t ht => (L A n _).2.2.1 (h.aux_sym_8744 t ht).1
  have h_step_18766 := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G aux_sym_4746 aux_sym_10825 G2 using fun k => aux_sym_6347 B A O (fun t => aux_sym_4638 n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (aux_sym_8686 (aux_sym_2908 t ht).1 k).aux_sym_9571) (h_step_18766 k) s hs
  have h_step_41061 := of_linear_map_complex_lem_20 (s := s) (θ s)
  have h_step_16214 : ∀ k, aux_sym_4312 s 1 fun t => aux_sym_4638 n k (U t * N t * U' t) - aux_sym_4638 n k (N s) := fun k => by
    have := aux_lem_10182 (h_step_18766 k s hs).isBigO
    simp only [e1, e2, u1, aux_sym_8753, one_mul, mul_one] at this
    exact (this.add (((h_step_41061.aux_decl_224 _).aux_decl_24 _).add ((h_step_41061.star.aux_sym_191.aux_decl_224 _).aux_decl_24 _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, aux_sym_8753, one_mul, mul_one] at aux_sym_4746 aux_sym_10825 G2
  have aux_sym_3888 : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := aux_sym_9350 B A (G k) W aux_sym_2416 fun t ht => (aux_sym_3055 t ht).1.differentiableWithinAt
    exact mem_of_superset (aux_sym_2416.mem_nhds aux_sym_9490) fun t ht => ⟨(aux_sym_3055 t ht).1,
      ((c.contDiffAt (aux_sym_2416.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have h_step_15509 : ∀ k, aux_sym_4312 s 2 fun t => G k t - aux_sym_4638 n k (N s) - (1 - aux_sym_4638 n k (N s)) * θ s (t - s) * aux_sym_4638 n k (N s) := fun k =>
    (complex_deriv_of_eventually_lem_2 ((aux_sym_3888 k).mono fun _ a => a.1) (aux_sym_3888 k).self_of_nhds.2).eq fun t => by rw [aux_sym_4746, aux_sym_10825]
  have sc : ∀ k (T : A), aux_sym_4638 n (k + 1) T = aux_sym_4638 n k T + aux_sym_297 n k T := fun k T => sum_range_succ _ _
  have aux_sym_10285 : ∀ k, Or (aux_sym_297 n k (N s)) (aux_sym_4638 n k (N s)) := aux_sym_8686 (aux_sym_9989 s hs).1
  have hat : ∀ t ∈ O, ∀ k, aux_sym_297 n k (U t * N t * U' t) = U t * aux_sym_297 n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have h_step_32750 : ∀ t ∈ O, ∀ k, Or (aux_sym_297 n k (U t * N t * U' t)) (aux_sym_4638 n k (U t * N t * U' t)) := fun t ht => aux_sym_8686 (aux_sym_2908 t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, aux_sym_11009 (G k t) (aux_sym_4638 n k (U t * N t * U' t)) (aux_sym_4638 n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have aux_sym_3452 := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    aux_sym_7739 (G₁ := G (k + 1) t) (aux_sym_10285 k) (h_step_32750 t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => aux_sym_3452 k
  obtain ⟨sp, sσ⟩ := aux_eq_lem_15026 (n := n) L (h.aux_sym_8744 s hs).2
  have fl : ∀ t ∈ O, ∀ k, aux_sym_178 n (N s) * aux_sym_297 n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * aux_sym_297 n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [aux_sym_8753, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (aux_sym_9989 t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * aux_sym_178 n (N t) * (h.inv t ht).2 * aux_sym_297 n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, aux_sym_178 n (N s) * aux_sym_297 n k (N s) = aux_sym_297 n k (N s) * aux_sym_178 n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), aux_sym_297 n k (N t) * (U' t * G (k + 1) t) * aux_sym_297 n k (N s),
    fun t => ∑ k ∈ range (n + 1), aux_sym_297 n k (N s) * ((1 - G k t) * U t) * aux_sym_297 n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (aux_sym_9989 s hs).2.2.1
    rw [aux_sym_8753, one_mul, aux_sym_4746, sc, mul_add, (aux_sym_10285 k).aux_sym_6514, zero_add, (aux_sym_10285 k).pp, (aux_sym_10285 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (aux_sym_9989 s hs).2.2.1
    rw [u1, mul_one, aux_sym_4746, mul_sub, (aux_sym_10285 k).aux_sym_6514, sub_zero, mul_one, (aux_sym_10285 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), aux_sym_297 n k (N s) * ((1 - G k t) * U t) * aux_sym_297 n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), aux_sym_297 n k (N t) * (U' t * G (k + 1) t) * aux_sym_297 n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          aux_sym_297 n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * aux_sym_297 n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, aux_sym_6135⟩ := a k hk
      have w := ((aux_sym_9989 t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := finset_sum_eq_lem_27 (aux_sym_9989 t ht).1 (aux_sym_9989 t ht).2.1 (fun k => aux_sym_297 n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (eq_of_complex_lem_593 L (mv.aux_sym_8744 t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := aux_sym_6135 v
      have i := (h.inv t ht).2
      generalize aux_sym_4638 n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), aux_sym_297 n k (N s) * ((1 - G k t) * U t) * aux_sym_297 n k (N t)) = Z at *
      have x1 : U t * θ t v * aux_sym_297 n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * aux_sym_297 n k (N t) * U' t * G (k + 1) t
      have aux_sym_9368 : Z * θ t v * aux_sym_297 n k (N t) = aux_sym_297 n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * aux_sym_297 n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) aux_sym_9368 * (U' t * G (k + 1) t) * aux_sym_297 n k (N s) +
        aux_sym_297 n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * aux_sym_297 n k (N s) +
        aux_sym_297 n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * aux_sym_297 n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => aux_sym_3888 (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (finset_sum_mem_lem_38 (aux_sym_9989 t ht).1 (aux_sym_9989 t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (aux_sym_9989 s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (finset_sum_mem_lem_38 (aux_sym_9989 s hs).1 (aux_sym_9989 s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (aux_sym_9989 t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.aux_sym_3197, aux_sym_4638, sum_range_zero, mul_zero]
      rw [finset_sum_eq_lem_27 (aux_sym_9989 t ht).1 (aux_sym_9989 t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => aux_lem_19454 (h.aux_sym_8744 s hs).2 (w t)
    have sF : ∀ k, star (aux_sym_4638 n k (N s)) = aux_sym_4638 n k (N s) := fun k => by simp only [aux_sym_4638, star_sum, sp]
    have aux_sym_4982 := fun k => term (s := s) (g := fun t => G (k + 1) t * aux_sym_297 n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => aux_sym_4638 n k (U t * N t * U' t)) (aux_sym_10285 k) (sp k) (sF k) (aux_sym_9989 s hs).2.2.2.2.1 (cp k)
      (by simp only [aux_sym_4638, mul_sum, sum_mul, cp])
      (fun t => ((aux_sym_9989 s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((aux_sym_9989 s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (eq_of_complex_lem_593 L (h.aux_sym_8744 s hs).1 (w t) k).2) (by
        filter_upwards [aux_sym_3452 k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (aux_sym_10285 k).pp], by rw [← mul_assoc, a.2.1, (aux_sym_10285 k).aux_sym_6220], b.GP, b.AuxNs4042, (h_step_32750 t ht k).aux_sym_9571, ?_⟩
        have : star (aux_sym_178 n (N s) * aux_sym_4638 n k (U t * N t * U' t)) = aux_sym_178 n (N s) * aux_sym_4638 n k (U t * N t * U' t) := by
          rw [aux_sym_4638, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (aux_eq_lem_15026 (n := n) L (h.aux_sym_8744 t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) h_step_41061
      (((h_step_15509 (k + 1)).aux_decl_24 (aux_sym_297 n k (N s))).eq fun t => by
        rw [(eq_of_complex_lem_593 L (h.aux_sym_8744 s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (aux_sym_10285 k).aux_sym_6220 + (aux_sym_10285 k).pp + θ s (t - s) * (aux_sym_10285 k).pp) (h_step_15509 k) (h_step_16214 k)
    refine (aux_sym_4312.aux_sym_39 (S := range (n + 1)) fun k _ => aux_sym_4982 k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, aux_sym_297 n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold aux_sym_7418 at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), aux_sym_297 n k (N t) * (U' t * G (k + 1) t) * aux_sym_297 n k (N s)) =
            ∑ k ∈ range (n + 1), aux_sym_297 n k (N s) * (star (G (k + 1) t) * star (U' t)) * aux_sym_297 n k (N t) := by
          simp only [star_sum, star_mul, sp, (aux_eq_lem_15026 (n := n) L (h.aux_sym_8744 t ht).2).1, mul_assoc]
        rw [this, finset_sum_mem_lem_38 (aux_sym_9989 t ht).1 (aux_sym_9989 t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : aux_sym_178 n (N s) * star (G (k + 1) t * aux_sym_297 n k (N s)) * aux_sym_178 n (N s) * (1 - aux_sym_4638 n k (U t * N t * U' t)) *
            (G (k + 1) t * aux_sym_297 n k (N s)) = aux_sym_178 n (N s) * aux_sym_297 n k (N s) * star (G (k + 1) t) *
              (aux_sym_178 n (N s) * aux_sym_297 n k (U t * N t * U' t)) * G (k + 1) t * aux_sym_297 n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(aux_sym_178 n (N s) * aux_sym_297 n k (N s) * star (G (k + 1) t) * aux_sym_178 n (N s)) * (a k hk).2.2.1 * aux_sym_297 n k (N s)
        rw [x, fl t ht, (aux_sym_9989 s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * aux_sym_297 n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), aux_sym_297 n k (N s) = 1 from (aux_sym_9989 s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * aux_sym_297 n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (aux_sym_10285 k).pp

end aux_sym_8648

theorem aux_lem_27062 : complexDerivNormDef_5 → algHomComplexListDef → linearMapComplexDef_35 → linearMapComplexDerivDef → linearMapComplexEventuallyDef_2 := by
  intro aux_sym_9350 L fd aux_sym_6347 B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, aux_sym_7014, aux_sym_5811, e, o⟩ := aux_sym_8648.aux_sym_216 aux_sym_9350 L fd aux_sym_6347 (aux_sym_8648.aux_sym_4025 h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have h_step_41061 := aux_sym_8648.of_linear_map_complex_lem_20 (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (aux_sym_8648.aux_decl_130 (K := fun t => Z t * star (Z t)) ((h_step_41061.mul h_step_41061.star).aux_sym_60 (h_step_41061.star.mul h_step_41061)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star aux_sym_7014).trans (star_one _), by simpa only [star_star] using aux_sym_5811, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (aux_sym_297 n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end aux_sym_7646.aux_sym_8701
