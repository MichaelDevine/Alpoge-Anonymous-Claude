import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero17
import Proofs.Matrix.MatrixTraceSubmoduleEq15

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5424
open Matrix Complex Filter Topology Set Pointwise
open aux_sym_10665.P (aux_sym_4150 aux_sym_95)
variable {D : AuxStruct54} {r j : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f : aux_sym_6710 D} {p : aux_sym_3583 D.n ℝ}

theorem mem_of_norm_lem_6 (h : D.aux_sym_8435 f) (m : ∀ i, (θ · i) ∈ D.aux_sym_4913) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.aux_sym_4913 := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (aux_sym_95 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (aux_sym_95 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem aux_sym_4681 {r₀ l : ℝ} {𝒜 : Set (aux_sym_5046 D.n ℚ)} (aux_sym_6612 : 0 < r₀) (l1 : 1 < l)
    (aux_sym_3836 : ∀ r ≥ r₀, aux_sym_3452 D p (l * r) ⊆ ⋃ a ∈ 𝒜, (aux_sym_4062 a).mulVec '' aux_sym_3452 D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ aux_sym_3452 D p r₀, aux_sym_4062 w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ aux_sym_3452 D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ aux_sym_3452 D p r₀, aux_sym_4062 w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.aux_eq_lem_4667, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (aux_sym_3836 _ (le_mul_of_one_le_left aux_sym_6612.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.aux_eq_lem_15563, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const aux_sym_6612).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem aux_mem_lem_1855 {S : Set (aux_sym_5046 D.n ℚ)} (o : aux_sym_9710 D 1) (h : ∀ a ∈ S, aux_sym_9710 D a) (m : ℕ) : ∀ w ∈ S ^ m, aux_sym_9710 D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact AuxNs5446.aux_lem_23664 (ih a s) (h b t)

theorem aux_sym_1440 (cn : aux_sym_10665.auxDef_10560) (aux_sym_7353 : mvpolyTraceRingHomDef) (aux_sym_822 : aux_sym_7375) (aux_sym_10829 : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (aux_sym_4565 : auxDef_10205) (aux_sym_10261 : matrixNhdsIUnionDef) (aux_sym_6691 : matrixCompactNormDef) (aux_sym_1033 : F.auxDef_6035)
    (el : nhdsNormExpDef) (aux_sym_5923 : eventuallyNhdsDef_8) (e1 : matrixIUnionDef) : eventuallyDef_22 := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 aux_sym_1323 aux_sym_1492
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D).2.2 ⊤ _ ⟨aux_sym_4150, fun _ _ _ _ => trivial, L.aux_lem_29828⟩⟩
  obtain ⟨U, u, R⟩ := aux_sym_5923 D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, aux_sym_3836⟩ := (aux_sym_10261 D p hp.1).2.2.2 U u
  have aux_sym_5026 := fun g (h : aux_sym_9710 D g) => aux_sym_2962.K.aux_lem_963 h.1
  have aux_sym_1850 : ∀ g, aux_sym_9710 D g → ∀ x, aux_sym_4062 g⁻¹ *ᵥ aux_sym_4062 g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (aux_sym_2962.K.aux_eq_lem_15113 h.1), one_mulVec]
  have wd := aux_sym_4681 ((Nat.cast_nonneg _).trans_lt n) l1 aux_sym_3836
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((aux_sym_5026 g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite aux_sym_1323).2 fun q h => wd q (aux_sym_1492 q h).1)).exists
  choose! w aux_sym_3055 x x1 aux_sym_9368 using h1
  choose! v v1 z aux_sym_7014 aux_sym_619 using h2
  have aux_sym_1756 := aux_mem_lem_1855 (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (aux_sym_5046 D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ p ∈ aux_sym_3452 D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨AuxNs5446.aux_lem_23664 (AuxNs5446.aux_lem_692 (aux_sym_1756 _ (aux_sym_3055 g h))) (g2 g h), by
          rw [L.aux_eq_lem_15563, ← mulVec_mulVec, ← aux_sym_9368 g h, aux_sym_1850 _ (aux_sym_1756 _ (aux_sym_3055 g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (aux_sym_3055 g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [AuxNs5446.aux_eq_lem_2456 (aux_sym_1756 _ (aux_sym_3055 g h)), one_mul])⟩
  have aux_sym_3946 := aux_mem_lem_1855 (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, aux_sym_7167, aux_sym_4350, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → aux_sym_6710 D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, aux_sym_9784 D (k * J a) (F a) := by
    rintro (i | i)
    · rw [aux_sym_7167, f1]; exact aux_sym_5170 cn B i
    · rw [aux_sym_4350, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => aux_decl_1005 rk K B (dvd_mul_right _ _) (r1 a.2) (aux_sym_3946 _ _ a.1.2)
  obtain ⟨op, aux_sym_6212, -⟩ := aux_sym_6691 D p hp.1 r₀
  have p0 := (aux_sym_6212 n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (aux_sym_7014 q h))
    (aux_sym_1323.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (aux_sym_1492 q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (AuxNs5446.aux_lem_1348 (AuxNs5446.aux_lem_692 (aux_sym_1756 _ (v1 q h))) a).2.1
    rwa [show aux_sym_4062 (v q)⁻¹ *ᵥ q = z q from (congrArg _ (aux_sym_619 q h)).symm.trans (aux_sym_1850 _ (aux_sym_1756 _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, aux_sym_10146⟩, -, aux_sym_10046, aux_sym_4544⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, aux_sym_9222⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 aux_sym_10146 (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (aux_sym_4544 rfl a (s1 q)).1⟩) aux_sym_3836 fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, h_step_7997, h_step_48764⟩ := aux_sym_4565 D K k r θ B c θ₁ D.X _ _ _ aux_lem_29820 (aux_sym_10261 D _ hp.1).2.1 aux_sym_9222 hp.1 (aux_sym_6738.aux_decl_314 aux_sym_7353 ⟨rfl, rfl, aux_sym_10146⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, complexEventuallyNhdsDef_25 D (Φ a) x := fun a x q => (h_step_48764 x q).elim fun d e => e.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (aux_sym_3452 D c.y' r₀) := fun a => (aux_sym_10829 D _).2.2 _ _ op
    (inter_self (aux_sym_3452 D c.y' r₀) ▸ (aux_sym_10261 D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((aux_sym_1952 aux_sym_7353 (aux_sym_10046 a)).1 (h_step_7997 a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (aux_sym_120 D (aux_sym_4062 1) w φ) φ D.X := fun w φ y q => L.aux_eq_lem_4667.symm ▸ aux_sym_2962.K.aux_lem_31686 cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (aux_sym_120 D (aux_sym_4062 u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have aux_sym_8370 := aux_sym_5026 b (s b t).1
      have e : ∀ φ, EqOn (aux_sym_120 D (aux_sym_4062 b) (k * J a) (aux_sym_120 D (aux_sym_4062 u) (k * J a) φ)) (aux_sym_120 D (aux_sym_4062 (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.aux_eq_lem_15563 u b).symm ▸ aux_sym_2962.K.aux_eq_lem_12420 cn _ aux_sym_8370 q
      exact ((aux_sym_10829 D _).2.2 _ _ aux_lem_29820 isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (h_step_48764 _ (aux_sym_8370.2 y q)).elim fun d e =>
        aux_sym_8119 cn aux_sym_7353 aux_sym_822 aux_sym_8370 q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((aux_sym_1952 aux_sym_7353 (h_step_7997 (⟨_, hu⟩, a))).1 (aux_sym_6436 aux_sym_7353 ((aux_sym_4544 rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (nhds_lem_10 aux_sym_8370 ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (aux_sym_8370.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.aux_sym_4913 := fun a => (int aux_sym_7353 rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    mem_of_norm_lem_6 ((aux_sym_10829 D _).1.2 (hΦ _)) t2 b.1 fun x q => (h_step_48764 x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : aux_sym_8668 D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.aux_sym_733 d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [aux_sym_7167, f1] using e (.inl i), fun i => by simpa only [aux_sym_4350, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := h_step_48764 y hy
  have d3 := A d fun a => aux_sym_6436 aux_sym_7353 (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨aux_sym_8407, aux_sym_6691, -⟩, aux_sym_5404, aux_sym_9087, -⟩ := h _ (sub (aux_sym_7014 y q))
      have aux_sym_6589 := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have aux_sym_9299 := aux_sym_5026 _ (aux_sym_3946 _ _ aux_sym_6589)
      obtain ⟨e, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_sym_1141 (K := K) cn aux_sym_7353 aux_sym_822 aux_sym_9299 d
      have := A e fun a => aux_sym_10170 aux_sym_7353 (u4 _ _ _ (aux_sym_10170 aux_sym_7353 (aux_sym_9087 (⟨_, aux_sym_6589⟩, a)) op (aux_sym_6691.symm ▸ aux_sym_7014 y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ aux_sym_6589 aux_sym_6589 t.1))) aux_lem_29820 e.ok.2.1 (aux_decl_336 cn aux_sym_9299)
      exact ⟨e, ⟨u1.trans aux_sym_8407, by rw [aux_sym_10939, aux_sym_6691, aux_sym_619 y q], this.1⟩, fun _ => by rw [aux_sym_8753, aux_sym_5404 ⟨y, q, rfl⟩, aux_sym_619 y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => aux_sym_10170 aux_sym_7353 (d2 (⟨g, s2 q⟩, a)) aux_lem_29820 d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [aux_sym_7167, f1] at this, fun i => by simpa only [aux_sym_4350, f2] using this (.inr i)⟩

end aux_sym_6671.aux_sym_2962.AuxNs5424
