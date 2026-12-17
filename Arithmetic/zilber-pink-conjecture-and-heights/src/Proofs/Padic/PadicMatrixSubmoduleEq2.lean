import Proofs.Padic.PadicMatrixDet6
import Proofs.Padic.PadicMatrixDetEq
import Proofs.Matrix.MatrixSubmoduleLinearMap16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E.AuxNs4262
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ}

theorem aux_eq_lem_10227 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : aux_sym_3583 n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_6327 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (aux_sym_9261 L R) = aux_sym_9261 L R' := by
  ext p q; simp [aux_sym_9261]
theorem aux_eq_lem_2050 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : aux_sym_5046 n R) (x : aux_sym_3583 n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem eventually_nhds_lem_7 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) : ∀ᶠ t in 𝓝 y, (-(aux_sym_9261 L ℝ * aux_sym_2332 L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (aux_sym_5248 L ℝ).continuous_on_pi
  have c1 : Continuous fun z : aux_sym_3583 n ℝ × aux_sym_3583 n ℝ => z.2 ⬝ᵥ (-(aux_sym_9261 L ℝ * aux_sym_2332 L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(aux_sym_9261 L ℝ * aux_sym_2332 L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [aux_sym_2332] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, aux_eq_lem_13520, aux_sym_2332, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, aux_eq_lem_351,
      mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using h_step_34921 (h_step_34921 this (inv_pos.2 p)) (inv_pos.2 p)
where h_step_34921 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem aux_eq_lem_10272 {A B : aux_sym_5046 n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, aux_lem_10768 fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have aux_sym_7858 := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at aux_sym_7858
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, aux_sym_7858]

theorem of_subring_lem_11 {R : Type} [CommRing R] {S : Subring R} {A : aux_sym_5046 n R} (h : AuxStruct101 S A) (k : ℕ) : AuxStruct101 S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem eventually_filter_eq_lem_19 {τ : aux_sym_5046 n ℚ} (h : AuxStruct101 (aux_sym_5249 l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, aux_sym_364 ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem aux_lem_29958 (aux_sym_7933 : 0 < l) {τ τ' : aux_sym_5046 n ℚ} (i : τ * τ' = 1) (h : AuxStruct101 (aux_sym_5249 l) τ) (h' : AuxStruct101 (aux_sym_5249 l) τ') : ∃ j, aux_sym_10647 (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_filter_eq_lem_19 h).and (eventually_filter_eq_lem_19 h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem lt_of_coprime_lem {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : aux_sym_5046 n ℚ} (i : τ * τ' = 1) (h : AuxStruct101 (aux_sym_5249 l) τ) (h' : AuxStruct101 (aux_sym_5249 l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_filter_eq_lem_19 h).and (eventually_filter_eq_lem_19 h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : aux_sym_5046 n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], aux_sym_364 R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, aux_lem_22779, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show aux_sym_364 ℚ _ = aux_sym_364 ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have aux_sym_1326 : IsUnit (aux_sym_364 (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have aux_sym_9707 : IsUnit (aux_sym_364 (ZMod M) A) := by
    have := aux_sym_1326.mul aux_sym_1326
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have aux_sym_9569 : ∀ X : aux_sym_5046 n (ZMod M), IsUnit X → X ^ Nat.card (aux_sym_5046 n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (aux_sym_5046 n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (aux_sym_5046 n (ZMod M))ˣ = m at aux_sym_9569
  have e2 : aux_sym_364 (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, aux_sym_9569 _ aux_sym_9707, aux_sym_9569 _ aux_sym_1326, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have aux_sym_7858 := congrArg (aux_sym_364 ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : aux_sym_5046 n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, aux_lem_22779, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at aux_sym_7858
  exact ⟨_, _, aux_sym_7858⟩

variable [Fact l.Prime]

theorem aux_sym_8840 {y : aux_sym_3583 n ℝ} {a : aux_sym_3583 n ℚ_[l]} {U : Set (aux_sym_3583 n ℝ)} {V : Set (aux_sym_3583 n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : aux_sym_3583 n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : aux_sym_3583 n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : aux_sym_3583 n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((aux_sym_10808 (l := l)).const_add 1).inv₀ (by simp)
  have aux_sym_5336 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have aux_sym_5555 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((aux_sym_5336.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (aux_sym_5555.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {w : aux_sym_5046 n ℚ_[l]} {t : aux_sym_3583 n ℚ_[l]} (a : aux_sym_10576 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, aux_sym_10576 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := aux_sym_6360 (l := l) d
  obtain ⟨y, rfl⟩ := PadicMatrixNs.aux_sym_1508 aux_sym_5952 X _ b (fun k => ⟨pow_ne_zero k aux_sym_7933, by rw [a1]; exact aux_lem_987 a _⟩) aux_sym_10808 a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => aux_sym_1149 d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : aux_sym_5046 n ℚ_[l]) = 0 := fun k => by
      have := aux_sym_8818 f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k aux_sym_7933)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem aux_decl_515 (D : AuxStruct54) (mk : aux_sym_2206 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : aux_sym_3583 D.n ℚ} {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X)
    (aux_sym_4382 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : aux_sym_5046 D.n ℚ_[l]} (i : s * s' = 1) (a : aux_sym_10576 D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ aux_sym_3254 D l M, ∃ (j : ℕ) (w : aux_sym_5046 D.n ℚ_[l]), 0 < j ∧ W.aux_sym_816 τ x = x ∧ aux_sym_10576 D.L w ∧ ‖w - 1‖ < ε ∧ aux_sym_274 τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have aux_sym_6521 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_step_49388 : ∀ (K : Type) [Field K] [CharZero K], aux_sym_364 K (-(aux_sym_9261 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(aux_sym_9261 D.L K * aux_sym_2332 D.L fun i => (t i : K)) := fun K _ _ => by
    have := aux_eq_lem_10227 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, aux_lem_22779, aux_lem_22779, map_one, map_pow, aux_eq_lem_6327, this, aux_sym_6521, aux_sym_8511, aux_sym_2332, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (aux_sym_6513 _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos aux_sym_6612 2
  obtain ⟨τ, τ', k, j, w, aux_sym_3336, aux_sym_1850, aux_sym_7014, aux_sym_619, h_step_39366, h_step_29505, aux_sym_1254, aux_sym_8790⟩ := aux_sym_216 (l := l) mk
    (Q := -(aux_sym_9261 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_step_49388]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [aux_sym_6521, mulVec_smul, st]) (by
      have e1 := aux_sym_10576.aux_sym_2332 (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [h_step_49388, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.aux_sym_9261 i]) (lt_min e p2)
  have h_step_27955 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_step_46741 : τ *ᵥ t = t := by
    rw [aux_sym_6521, mulVec_smul] at h_step_29505
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_step_29505
  have h_step_10946 : (aux_decl_38 ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := aux_eq_lem_2050 (Rat.castHom ℚ_[l]) τ t
    rwa [h_step_46741] at this
  have aux_sym_7481 : aux_sym_10576 D.L w := aux_sym_8790 ▸ ((aux_lem_987 (a.aux_decl_130 i) _).mul (of_ring_hom_lem_115 _ h_step_39366)).mul (aux_lem_987 a _)
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := tor D.mem aux_sym_7481 (aux_sym_1254.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [aux_sym_8790, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_8818 st, h_step_10946, aux_sym_8818 h_step_27955])
  have cm : Commute s w := (h_step_28263 s a (h y aux_sym_2778).1).symm
  have h_step_19898 : aux_decl_38 ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = aux_decl_38 ℚ_[l] τ := by
      rw [aux_sym_8790, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := aux_eq_lem_10272 (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have aux_sym_5336 := aux_eq_lem_2050 (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, aux_eq_lem_10227] at aux_sym_5336
    replace aux_sym_5336 : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := aux_sym_5336.trans (funext fun _ => map_zero _)
    have aux_sym_5555 : (aux_decl_38 ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := aux_eq_lem_2050 (Rat.castHom ℚ_[l]) τ z
    rw [h_step_19898, ← mulVec_mulVec, y2 _ ((h y aux_sym_2778).2 _ aux_sym_5336), aux_sym_8818 (h _ aux_sym_5336).1] at aux_sym_5555
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun aux_sym_5555 i).symm
  have h_step_44867 : aux_decl_38 ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => aux_decl_38 ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, aux_eq_lem_10227, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, aux_sym_4382, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := lt_of_coprime_lem M0 c aux_sym_1850 aux_sym_7014 aux_sym_619
  have im := pow_mul_pow_eq_one m aux_sym_1850
  have fx : aux_decl_38 ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact aux_sym_8818 h_step_44867 m
  refine ⟨τ ^ m, ⟨⟨aux_lem_987 h_step_39366 m, fun z hz => ?_⟩, aux_lem_29958 (Fact.out : l.Prime).pos im (of_subring_lem_11 aux_sym_7014 m) (of_subring_lem_11 aux_sym_619 m), hm⟩, j * m, w ^ m,
    mul_pos aux_sym_3336 m0, fx, aux_lem_987 aux_sym_7481 m, (norm_le_lem_315 ((aux_sym_1254.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ aux_sym_6612.le aux_decl_167.le)) m).trans_lt
      (aux_sym_1254.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.aux_mem_lem_1171 (of_ring_hom_lem_115 (Rat.castHom ℝ) (aux_lem_987 h_step_39366 m)) (g' := aux_decl_38 ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show aux_decl_38 ℚ_[l] (τ ^ m) = _
    rw [map_pow, h_step_19898, (cm.pow_left j).mul_pow, ← pow_mul]

def primeCoprimeDef_5 : Prop := ∀ (D : AuxStruct54) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : aux_sym_5046 D.n ℚ_[l]) (a : aux_sym_3583 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.AuxNs120 D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ aux_sym_3254 D l M, ∃ (j : ℕ) (v v' : aux_sym_5046 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.aux_sym_816 τ x = x) ∧ Lie.AuxNs120 D.L v ∧ Lie.AuxNs120 D.L v' ∧ aux_sym_7106 ε v 1 ∧ aux_sym_7106 ε v' 1 ∧ aux_sym_274 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem aux_decl_585 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : primeCoprimeDef_5 := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have aux_sym_5270 : Continuous fun t : aux_sym_3583 D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (aux_sym_3583 D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, aux_sym_4382⟩, pd⟩, v, a', aux_sym_7835, aux_sym_3308, ta, aux_sym_6806⟩ := aux_sym_8840
    (((aux_sym_5270.tendsto D.y₀).eventually (eventually_nhds_eq_zero_of_submodule_lem (V := ⊤) aux_sym_3129 (fun _ _ _ _ => trivial) trivial univ_mem)).and (eventually_nhds_lem_7 D.mem))
    (aux_sym_4255 sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', aux_sym_1850, aux_sym_8261, h_step_8860⟩ := aux_lem_8628 (aux_sym_3308.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have aux_sym_795 := mul_eq_one_comm.1 aux_sym_1850
  have aux_sym_3836 : ∀ X : aux_sym_5046 D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, aux_sym_795, one_mul]
  have h_step_34110 : ∀ X : aux_sym_5046 D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, aux_sym_1850, one_mul]
  have aux_sym_8706 : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => aux_sym_6806 _ (by
    have := (aux_sym_7835.aux_decl_130 aux_sym_1850).aux_sym_1028 (v *ᵥ a') z
    rwa [mulVec_mulVec a', aux_sym_795, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, h_step_54365, j, w, aux_sym_3336, fx, aux_sym_7481, aux_sym_1254, h_step_19898, cm⟩ := aux_decl_515 D (R.aux_lem_14144 aux_sym_3555 aux_sym_1247 _) M0 c hx aux_sym_4382 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', aux_sym_3836, mul_assoc, ← mul_assoc s, is, one_mul, aux_sym_1850]) ((aux_sym_7835.mul as.2).mul (aux_sym_7835.aux_decl_130 aux_sym_1850))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (aux_sym_8706 z hz)).1, mulVec_mulVec, aux_sym_1850, one_mulVec], fun z' hz' => by
      have := aux_sym_7835.aux_sym_1028 (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (aux_sym_8706 z hz)).2 _ (aux_sym_8706 z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', aux_sym_1850, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, aux_sym_795]]
    exact ((aux_sym_10648 aux_sym_8261 _).trans (aux_sym_1545 h_step_8860 _)).trans_lt aux_sym_1254
  obtain ⟨u, aux_sym_6253, -⟩ := aux_lem_8628 (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, aux_sym_1850]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, aux_sym_3836]
  refine ⟨τ, h_step_54365, j, v, v' * w * v, aux_sym_3336, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ aux_sym_1850, aux_sym_7835⟩,
    ⟨IsUnit.of_mul_eq_one _ aux_sym_6253, ((aux_sym_7835.aux_decl_130 aux_sym_1850).mul aux_sym_7481).mul aux_sym_7835⟩, (aux_sym_580 e).1 (aux_sym_3308.trans_le (min_le_left _ _)),
    (aux_sym_580 e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [h_step_19898, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, aux_sym_3836, aux_sym_795, mul_one] using this

omit [Fact l.Prime] in
theorem aux_sym_358 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) : auxDef_8584 := fun D l _ M s a M0 c as sp =>
  aux_decl_585 aux_sym_3555 aux_sym_1247 D l M s a M0 c as fun _ => aux_eq_zero_lem_340 sp

end aux_sym_6671.E.AuxNs4262
