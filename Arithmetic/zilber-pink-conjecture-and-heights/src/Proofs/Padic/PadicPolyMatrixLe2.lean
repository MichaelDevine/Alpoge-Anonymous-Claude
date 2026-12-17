import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.Padic.PadicMatrixSubmoduleEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.A
open Matrix Filter Topology IsUltrametricDist aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module
open NormedSpace (exp)
open aux_sym_2639 (aux_sym_8252 aux_sym_6650 aux_sym_9307 aux_sym_5717 aux_sym_5128)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n}

theorem aux_lem_21399 {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast aux_sym_3308 (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos aux_sym_6612 m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem aux_lem_10849 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := aux_sym_6612 (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (aux_lem_16441 h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le aux_decl_167.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (aux_lem_21399 (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem norm_le_of_tendsto_nhds_lem_2 {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := aux_sym_6612 (l := l)
  have p1 := aux_decl_167 (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have aux_sym_8407 : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans aux_sym_8407
    obtain ⟨c, d, e⟩ := aux_le_lem_9885 (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (aux_sym_7933 (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) aux_sym_8407 (norm_nonneg _) (norm_nonneg _)
end

theorem aux_sym_8874 {g : aux_sym_5046 n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : aux_sym_8252 r g ↔ ‖g‖ ≤ r := (aux_sym_10707 h).symm
theorem norm_le_lem_195 (A : aux_sym_5046 n ℚ_[l]) (x : aux_sym_3583 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((aux_sym_10707 (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem norm_le_lem_24 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : aux_sym_3583 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (norm_le_lem_195 A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem aux_lem_11114 (x : aux_sym_3583 n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem aux_sym_8017 (x y : aux_sym_3583 n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (norm_le_lem_195 _ _).trans (mul_le_mul_of_nonneg_right (aux_lem_11114 x) (norm_nonneg _))
theorem aux_sym_3742 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem aux_sym_6326 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem eq_zero_of_norm_lem_3 {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem aux_iff_lem_1028 {a x : aux_sym_3583 n ℚ_[l]} : x ∈ aux_sym_6806 L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem aux_iff_lem_794 {K : Type} [Field K] {V : aux_sym_6650 n K} {a : aux_sym_3583 n K} : a ∈ aux_sym_9307 L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [aux_eq_lem_10312, neg_mem_iff]

theorem aux_sym_1009 {K : Type} [Field K] (V : aux_sym_6650 n K) (f : aux_sym_5046 n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem aux_sym_6457 {K : Type} [Field K] {V : aux_sym_6650 n K} {f : aux_sym_5046 n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← aux_sym_1009 V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem aux_sym_10211 {S V : aux_sym_6650 n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (eq_zero_of_norm_lem_3 (this.trans d) c1) ▸ ms

variable {V : aux_sym_6650 n ℚ_[l]} {v v' : aux_sym_5046 n ℚ_[l]}
theorem aux_mem_lem_1247 {W W' : aux_sym_6650 n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : aux_sym_5046 n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem norm_le_lem_327 (h : aux_sym_4774 L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (aux_sym_8874 (by positivity)).1 h.2.1
theorem norm_le_lem_54 (h : aux_sym_4774 L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  aux_lem_8628 ((norm_le_lem_327 h).trans_lt (pow_lt_one₀ aux_sym_6612.le aux_decl_167 two_ne_zero))
theorem norm_le_lem_127 (h : aux_sym_4774 L V v) (x : aux_sym_3583 n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := norm_le_lem_54 h
  have := norm_le_lem_24 b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem aux_lem_24415 : aux_sym_4774 L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem aux_lem_28983 (h : aux_sym_4774 L V v) (h' : aux_sym_4774 L V v') : aux_sym_4774 L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := norm_le_lem_54 h
  refine ⟨h.1.mul h'.1, (aux_sym_8874 (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact aux_sym_6326 ((aux_sym_1545 b _).trans (norm_le_lem_327 h')) (norm_le_lem_327 h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem aux_eq_lem_15221 (h : aux_sym_4774 L V v) {W : aux_sym_6650 n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (aux_mem_lem_1247 le_rfl s h.2.2 w m) m)
    (aux_sym_6457 fun x _ e => norm_le_zero_iff.1 ((norm_le_lem_127 h x).trans_eq (by rw [e, norm_zero])))
theorem aux_eq_lem_12546 (h : aux_sym_4774 L V v) {z : aux_sym_3583 n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := aux_mem_lem_1247 (W := ⨅ x ∈ V, aux_sym_6806 L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem aux_lem_12645 : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (aux_sym_5046 n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem norm_exp_le_lem_37 {z : aux_sym_3583 n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : aux_sym_4774 L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (aux_lem_11114 (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := aux_lem_10849 h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (aux_lem_11114 z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact aux_sym_6326 (aux_lem_11114 z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos aux_sym_6612 2))
  refine ⟨⟨E.AuxNs4262.exp_lem_17 h', (aux_sym_8874 (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ aux_lem_12645 a)
theorem aux_lem_22542 (x : aux_sym_3583 n ℚ_[l]) : Continuous fun v : aux_sym_5046 n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem aux_lem_4036 : IsClosed {v : aux_sym_5046 n ℚ_[l] | aux_sym_10576 L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (aux_sym_5248 L ℚ_[l]).continuous_on_pi
  simp only [aux_sym_10576, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (aux_lem_22542 x)).mul continuous_id)
theorem compact_lem_8 : IsCompact {v | aux_sym_4774 L V v} := by
  have e : {v | aux_sym_4774 L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | aux_sym_10576 L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (aux_sym_5046 n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (norm_le_lem_327 h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (aux_sym_8874 (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : aux_sym_5046 n ℚ_[l]) _).inter_right (aux_lem_4036.inter (aux_lem_12645.preimage (continuous_sub_right 1)))

theorem norm_le_lem_16 {b : ℝ} {a a' : aux_sym_3583 n ℚ_[l]} (aux_sym_9440 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (aux_sym_8407 : 1 ≤ b) (aux_sym_2268 : ‖a‖ ≤ 1)
    (aux_sym_1303 : ∀ x ∈ V ⊓ aux_sym_6806 L a, V ⊓ aux_sym_6806 L a ≤ aux_sym_6806 L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ aux_sym_6806 L a)
    (aux_sym_10448 : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (aux_sym_4774 L V v ∧ (V ⊓ aux_sym_6806 L a).map v.mulVecLin = V ⊓ aux_sym_6806 L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := aux_sym_6612 (l := l)
  have p1 := aux_decl_167 (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at aux_sym_10448 ⊢
  have aux_sym_1492 : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_8407 (by norm_num)) δ0) aux_sym_10448
  have aux_sym_1323 : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) aux_sym_8407).trans aux_sym_1492
  have aux_sym_1252 : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have aux_sym_8706 : ∀ k z x : aux_sym_3583 n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (aux_sym_8017 k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (aux_sym_1492.trans aux_sym_1252) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨aux_sym_6589, aux_sym_3308⟩, aux_sym_2375, mk⟩, aux_sym_6281⟩ := (((compact_lem_8 (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : aux_sym_3583 n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ aux_sym_6806 L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨aux_lem_24415, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at aux_sym_2375
  rw [mem_closedBall_iff_norm] at aux_sym_3308
  obtain ⟨_, -, aux_sym_8261, -⟩ := norm_le_lem_54 aux_sym_6589
  have aux_sym_8367 := aux_eq_lem_15221 aux_sym_6589 s
  obtain ⟨y, my, aux_sym_5223⟩ := aux_sym_8367.ge ma'
  replace aux_sym_5223 : v *ᵥ y = a' := aux_sym_5223
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have aux_sym_4537 : x ∈ V := hx ▸ sub_mem my (add_mem aux_sym_9440 mk.1)
  have aux_sym_1305 : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← aux_sym_5223, ← mulVec_sub, ← hx]; exact norm_le_lem_127 aux_sym_6589 x
  have aux_sym_8270 : ‖x‖ ≤ δ := aux_sym_1305.trans ((aux_sym_6281 (a := (1, 0)) ⟨⟨aux_lem_24415, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, aux_sym_7331, nz, aux_sym_4128⟩ := dec x aux_sym_4537
  have h_step_47767 : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left aux_sym_8270 (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have h_step_49620 : ‖k'‖ ≤ b * δ := hk' ▸ aux_sym_6326 aux_sym_2375 (aux_sym_3742 (aux_sym_8270.trans (le_mul_of_one_le_left δ0 aux_sym_8407)) ((norm_le_lem_24 ((aux_lem_11114 a).trans aux_sym_2268) z).trans h_step_47767))
  obtain ⟨hE, aux_sym_6275, r, aux_sym_801, aux_sym_10648⟩ := norm_exp_le_lem_37 (L := L) (neg_mem aux_sym_7331) (by
    rw [norm_neg]; exact h_step_47767.trans (aux_sym_1323.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := eq_zero_of_norm_lem_3 (aux_sym_1305.trans ((aux_sym_6281 (a := (_, k')) ⟨⟨aux_lem_28983 aux_sym_6589 hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact aux_sym_6326 ((aux_sym_1545 aux_sym_8261 _).trans (aux_sym_6275.trans ((norm_neg z).trans_le h_step_47767))) aux_sym_3308)⟩, mem_closedBall_zero_iff.2 h_step_49620,
      hk' ▸ add_mem mk ⟨sub_mem aux_sym_4537 (s a aux_sym_9440 z aux_sym_7331), aux_sym_4128⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, aux_eq_lem_14178, neg_mulVec, ← aux_eq_lem_10312, aux_sym_5935, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← aux_sym_5223, ← mulVec_mulVec, ← mulVec_sub, aux_sym_801, e]
    refine (norm_le_lem_24 aux_sym_8261 _).trans (aux_sym_3742 (by rw [norm_neg]; exact aux_sym_8706 _ _ _ h_step_49620 nz) ((norm_le_lem_195 _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (aux_sym_6326 aux_sym_2268 (h_step_49620.trans (aux_sym_1323.trans (aux_sym_1252.trans p1.le))))).trans (le_of_mul_le_mul_right (aux_sym_10648.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul h_step_47767 nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right aux_sym_1492 (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have aux_sym_10145 : y ∈ V ⊓ aux_sym_6806 L a := hx ▸ add_mem ⟨aux_sym_9440, aux_sym_6513 a⟩ mk
  have e1 : V ⊓ aux_sym_6806 L a = V ⊓ aux_sym_6806 L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (aux_sym_1303 y aux_sym_10145)) ?_
    have h1 := Submodule.finrank_mono (aux_sym_10211 (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ aux_sym_6806 L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, aux_sym_7331, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, aux_sym_7331, rfl⟩ ⟨sub_mem m (s a aux_sym_9440 z aux_sym_7331), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.aux_sym_1028, hx, aux_sym_5935, add_mulVec, show ∀ p q : aux_sym_3583 n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact aux_sym_8706 _ _ _ aux_sym_2375 nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ aux_sym_6806 L a)
    exact Nat.le_of_add_le_add_left ((aux_sym_1009 V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨aux_sym_6589, le_antisymm ?_ fun w m => ?_⟩, aux_sym_3308⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨aux_sym_8367.le ⟨w, m.1, rfl⟩, aux_iff_lem_1028.2 (by rw [← aux_sym_5223, mulVecLin_apply, ← aux_sym_6589.1.aux_sym_1028, aux_iff_lem_1028.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := aux_sym_8367.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((norm_le_lem_127 aux_sym_6589 _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, aux_sym_6589.1.aux_sym_1028, aux_sym_5223]
    exact norm_eq_zero.2 m.2

theorem aux_lem_14541 : normDef_25 := fun _ _ _ _ _ _ _ _ aux_sym_9440 _ ma' s aux_sym_8407 aux_sym_2268 aux_sym_1303 dec aux_sym_10448 => (norm_le_lem_16 aux_sym_9440 ma' s aux_sym_8407 aux_sym_2268 aux_sym_1303 dec aux_sym_10448).imp fun _ => And.left

theorem aux_sym_911 {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def aux_decl_65 : Subring (aux_sym_5046 n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (aux_sym_1545 a _).trans b
  one_mem' := aux_decl_242
  add_mem' := aux_sym_6326
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def aux_sym_472 {K : Type} [Field K] (V : aux_sym_6650 n K) : Subalgebra K (aux_sym_5046 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : aux_sym_3583 n ℚ_[l]}
theorem subalgebra_norm_eq_zero_lem (h : aux_sym_5961 L a) : ∃ Q : aux_sym_5046 n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (aux_sym_5046 n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨aux_sym_2268, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (aux_sym_911 S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact aux_sym_911 (aux_decl_65 n l) ((aux_lem_11114 a).trans aux_sym_2268) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, aux_sym_6513, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, aux_eq_zero_lem_1359]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem aux_eq_zero_lem_1844 {K : Type} [Field K] [CharZero K] {a b x : aux_sym_3583 n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (aux_sym_6513 b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, aux_eq_zero_lem_1359, zero_mulVec]
theorem aux_eq_lem_4312 {π : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1158 L π V) {x : aux_sym_3583 n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem aux_sym_2526 {π : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1158 L π V) (x : aux_sym_3583 n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem aux_eq_lem_6726 {π : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1158 L π V) (x y : aux_sym_3583 n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ y = x ⬝ᵥ aux_sym_9261 L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem aux_eq_lem_14010 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {π : aux_sym_5046 n ℚ_[l]} (h : aux_sym_1158 L π V) (aux_sym_2268 : a ∈ aux_sym_9307 L V) {x : aux_sym_3583 n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (aux_sym_2526 h a) x m) (aux_iff_lem_794.1 aux_sym_2268 x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← aux_sym_6328, aux_eq_lem_10312, neg_mem_iff] at w
  rw [← sub_mulVec, ← aux_sym_6328, aux_eq_lem_10312, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 (R := ℚ_[l]) aux_sym_5952) (funext fun i => ?_)
  have e := aux_eq_lem_6726 h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [aux_eq_lem_4312 h w, ← neg_neg (_ ⬝ᵥ _), ← aux_eq_lem_8861, ← aux_eq_lem_4312 h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (aux_sym_2526 h _)), aux_eq_lem_6726 h, mulVec_sub π,
    aux_eq_lem_4312 h (aux_sym_2526 h a), sub_self] at e
  simpa using e.symm

theorem aux_sym_2297 : finrankNormDef := by
  rintro n L l _ ⟨J, aux_sym_5952⟩ a π V T' g g' c aux_sym_8463 pj aux_sym_2268 aux_sym_1168 gg le hT aux_sym_3558
  have p0 := aux_sym_6612 (l := l)
  have aux_sym_1252 : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le aux_decl_167 (by norm_num)
  obtain ⟨Q, h_step_46465, aux_sym_1855, mQ⟩ := subalgebra_norm_eq_zero_lem aux_sym_8463
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (aux_sym_472 V) (aux_iff_lem_794.1 aux_sym_2268)
  have aux_sym_5078 : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have aux_sym_2418 : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have aux_sym_8069 : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ aux_sym_6806 L a := fun x m =>
    ⟨sub_mem m (aux_iff_lem_794.1 aux_sym_2268 _ (sQ x m)), aux_iff_lem_1028.2 (by rw [← aux_sym_2418, mulVec_mulVec, aux_sym_1855, zero_mulVec])⟩
  have aux_sym_6827 : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := aux_sym_1168 x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, aux_iff_lem_1028.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, aux_sym_5078]
    have d' := (norm_le_lem_195 (g - g') x).trans (mul_le_mul_of_nonneg_right ((aux_sym_8874 (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (norm_le_lem_24 h_step_46465 _).trans ((norm_le_lem_24 ((aux_lem_11114 a).trans aux_sym_8463.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have aux_sym_6527 : V ⊓ aux_sym_6806 L (π *ᵥ a) = V ⊓ aux_sym_6806 L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [aux_eq_lem_14010 aux_sym_5952 pj aux_sym_2268 m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ aux_sym_6806 L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, aux_sym_2418]; exact aux_sym_8069 x (le m)) (aux_sym_3558.trans_eq (aux_sym_6457 fun x m e => by
      rw [aux_sym_2418, sub_eq_zero] at e
      exact eq_zero_of_norm_lem_3 ((congrArg norm e).trans_le (aux_sym_6827 x m)) aux_sym_1252).symm)).ge (aux_sym_6527.le ⟨aux_sym_2526 pj a, aux_sym_6513 _⟩)
  rw [mulVecLin_apply, aux_sym_2418] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (norm_le_lem_24 ((aux_sym_8874 zero_le_one).1 pj.1) a).trans aux_sym_8463.1
  have aux_sym_6544 : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [eq_zero_of_norm_lem_3 (h.trans (aux_sym_6827 a' ma')) aux_sym_1252, norm_zero]; exact zero_le_one
  obtain ⟨v, aux_sym_6589, ev⟩ := aux_lem_14541 n L l ⟨J, aux_sym_5952⟩ V 1 _ (aux_sym_2526 pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [aux_sym_6527]; exact fun x m y m' => aux_eq_zero_lem_1844 (aux_sym_8463.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (norm_le_lem_24 h_step_46465 x).trans_eq (one_mul _).symm, by rw [aux_eq_lem_14010 aux_sym_5952 pj aux_sym_2268 (sQ x m)]; exact (aux_sym_6527.ge (aux_sym_8069 x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (aux_sym_6827 a' ma').trans (mul_le_of_le_one_right (by positivity) aux_sym_6544))
  rw [aux_sym_6527] at ev
  exact ⟨v, aux_sym_6589, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans aux_sym_3558)).symm⟩

theorem norm_iff_lem_30 {g : aux_sym_5046 n ℚ_[l]} : aux_sym_5717 L g ↔ aux_sym_10576 L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (aux_sym_8874 zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (aux_sym_8874 zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (aux_sym_8874 zero_le_one).2 b, (aux_sym_8874 zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem aux_sym_7138 : AuxNs3054 := by
  rintro n L l _ ⟨J, aux_sym_5952⟩ G _ ϱ G₀ aux_sym_5702 aux_sym_4494 x aux_sym_4537 ε e
  have p0 := aux_sym_6612 (l := l)
  have aux_sym_5630 : ad L ℚ_[l] x ∈ aux_decl_380 l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (aux_decl_380 l _).comap (aux_sym_5248 L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, aux_sym_3⟩ := Subgroup.exists_pow_mem_of_index_ne_zero aux_sym_4494 g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (aux_sym_7933 (l := l)))] using ((aux_sym_10808 (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (aux_sym_6854.of_tendsto_nhds_lem_21 (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem aux_sym_3 _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ aux_sym_7933), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) aux_sym_4537
  obtain ⟨C, C0, hC⟩ := (aux_sym_5248 L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (aux_injective_lem_139 aux_sym_5952))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, aux_sym_5940, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, aux_sym_5336, aux_sym_5555⟩ := ((aux_sym_5630 η aux_sym_5940).and ((aux_decl_442 (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (aux_decl_442 (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 aux_sym_5940)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k aux_sym_7933
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g aux_sym_9338 d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h_step_10505 : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (aux_sym_8874 (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact aux_sym_6326 (le_of_mul_le_mul_left this (by positivity)) dA.le
  have aux_sym_6050 : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := aux_sym_6360 (l := l) (aux_sym_6050.trans aux_sym_5336.le)
  obtain ⟨y, rfl⟩ := E.PadicMatrixNs.aux_sym_1508 aux_sym_5952 Y _ b (fun k => ⟨pow_ne_zero k aux_sym_7933, by rw [a1]; exact aux_lem_987 aux_sym_9338.1.2 _⟩) aux_sym_10808 a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (norm_le_of_tendsto_nhds_lem_2 (aux_sym_6050.trans aux_sym_5336.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) aux_sym_6050 2)
  rw [hB, aux_sym_8511, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ aux_sym_7933)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (aux_sym_6326 (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans aux_sym_5555.le) p0) h_step_10505) C1.le)

end aux_sym_6671.aux_sym_3065.A
