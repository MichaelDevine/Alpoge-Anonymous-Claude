import Proofs.Padic.PadicMatrixSubmoduleEq4
import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Matrix.MatrixDetTrace45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262
open W (aux_sym_11009 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263)
variable {D : AuxStruct54} {r M : ℕ} [hr : Fact r.Prime] {α β : aux_sym_5046 D.n ℚ}

theorem aux_lem_23574 {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem aux_eq_lem_10988 {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem aux_decl_296 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : aux_sym_3583 D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem aux_injective_lem_279 {n : ℕ} : Function.Injective (aux_sym_274 (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem aux_lem_16902 (a : α ∈ aux_sym_3254 D r M) (b : β ∈ aux_sym_3254 D r M) : α * β ∈ aux_sym_3254 D r M :=
  let ⟨_, c, e⟩ := (aux_decl_215 r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  aux_injective_lem_279 (r := r) ((map_mul (aux_decl_38 ℚ_[r]) α β).trans e) ▸ c
theorem aux_lem_7243 (a : α ∈ aux_sym_3254 D r M) : ∃ β ∈ aux_sym_3254 D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (aux_iff_lem_1976 hr.1.pos).1 a
  have i' : aux_sym_4062 α * aux_sym_4062 β = 1 := by rw [← aux_eq_lem_15563, i, aux_eq_lem_4667]
  refine ⟨β, (aux_iff_lem_1976 hr.1.pos).2 ⟨⟨aux_sym_10576.aux_decl_130 h.1 i, (inv_eq_right_inv i' ▸ aux_sym_10665.P.aux_lem_2217 ⟨⟨isUnit_det_of_right_inverse i', aux_eq_lem_6556 h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem mem_of_coprime_lem_6 (aux_sym_1252 : 3 < r) (aux_sym_9570 : ∀ α (q : ℕ), D.AuxNs199 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → aux_sym_1372 α ∈ aux_sym_11009 D)
    (a : α ∈ aux_sym_3254 D r 3) : aux_sym_1372 α ∈ aux_sym_11009 D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine aux_sym_9570 α (r ^ j) (aux_lem_33483 a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 aux_sym_1252.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (aux_sym_364 ℚ).toIntAlgHom
theorem of_norm_lem_7 (a : α ∈ aux_sym_3254 D r M) {B : ℕ} (aux_sym_9577 : B ≠ 0) (h : ‖aux_sym_274 (l := r) α‖ ≤ B) : matrixDef_334 (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (aux_iff_lem_1976 hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r aux_sym_9577), fun p q =>
    (eq_of_norm_lem_14 (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => aux_lem_23574 (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((aux_sym_10707 (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem aux_lem_26672 {j : ℕ} {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 (3 * r ^ j)) : ‖aux_sym_274 (l := r) (aux_sym_3395 γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((aux_lem_8125 D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show aux_sym_274 (aux_sym_3395 γ) = aux_sym_364 ℚ_[r] γ.1 from PadicMatrixNs.aux_eq_lem_14678 γ, ← (aux_sym_364 ℚ_[r]).map_one, ← map_sub, e, aux_lem_22779, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem eq_of_norm_lem_15 (aux_sym_1252 : 3 < r) (a : α ∈ aux_sym_3254 D r 3) {j : ℕ} (h : ‖aux_sym_274 (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.aux_sym_5807 (3 * r ^ j), aux_sym_3395 γ = α := by
  obtain ⟨β, b, i⟩ := aux_lem_7243 a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (aux_iff_lem_1976 hr.1.pos).1 a
  obtain ⟨-, _, _, -, aux_sym_8407, -⟩ := (aux_iff_lem_1976 hr.1.pos).1 b
  obtain ⟨v, aux_sym_1850, n1, aux_sym_6544⟩ := aux_lem_8628 (h.trans_le (pow_le_one₀ aux_sym_6612.le aux_decl_167.le))
  obtain rfl : v = aux_sym_274 β := (inv_eq_right_inv aux_sym_1850).symm.trans (inv_eq_right_inv ((map_mul (aux_decl_38 ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => eq_of_norm_lem_14 (a1 p q) ((aux_sym_10707 zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => eq_of_norm_lem_14 (aux_sym_8407 p q) ((aux_sym_10707 zero_le_one).1 aux_sym_6544 p q)
  obtain rfl : α = aux_sym_364 ℚ (of A) := Matrix.ext hA
  obtain rfl : β = aux_sym_364 ℚ (of A') := Matrix.ext hA'
  have aux_sym_2279 : Function.Injective (aux_sym_364 ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := aux_sym_2279 (by rw [map_mul, i, map_one])
  have c : ∀ x, aux_sym_364 ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := aux_decl_296 _
  have iR : aux_sym_364 ℝ (of A) * aux_sym_4062 (aux_sym_364 ℚ (of A')) = 1 :=
    (congrArg (· * aux_sym_4062 (aux_sym_364 ℚ (of A'))) (aux_eq_lem_12512 (K := ℝ) _).symm).trans ((aux_eq_lem_15563 _ _).symm.trans (by rw [i, aux_eq_lem_4667]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((aux_lem_8125 D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => aux_sym_2279 ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (aux_eq_lem_12512 (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : aux_sym_5046 D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show aux_sym_364 ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((aux_sym_580 (pow_pos aux_sym_6612 j)).1 h p q).le
  rw [show aux_sym_274 (aux_sym_364 ℚ (of A)) = aux_sym_364 ℚ_[r] (of A) from aux_eq_lem_12512 _, ← (aux_sym_364 ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, aux_sym_7858⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 aux_sym_1252.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← aux_sym_7858]; push_cast; ring)⟩) (aux_sym_3308 e2)

omit hr in
theorem aux_sym_8070 (num : AuxNs1720) (tr : aux_sym_10769) (aux_sym_4243 : auxDef_8510) {D₀ : AuxStruct54} (s₀ : W.auxDef_194 D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.auxDef_194 D → D.n ≤ n → W.aux_sym_8415 D₀ D ι X X → AuxNs5263 D (2 * (d * X) ^ 2) (aux_sym_816 ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.auxDef_194 D → D.n = m → W.aux_sym_8415 D₀ D ι X X →
      256 * c * aux_sym_8639 D (aux_sym_816 ι y₀) (aux_sym_816 ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.auxDef_194 D → D.n = m → ¬ W.aux_sym_8415 D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => aux_sym_816 ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.aux_sym_6532 (aux_sym_816 ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [aux_sym_816])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := aux_sym_4243 D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ aux_sym_816 ι v = aux_sym_816 ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le aux_sym_10091 => ⟨aux_sym_10091.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * aux_sym_8639 D (aux_sym_816 ι y₀) (aux_sym_4062 ι *ᵥ (aux_sym_8218 t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl aux_sym_10091
  obtain ⟨⟨q, q0, aux_sym_4611, aux_sym_9054⟩, -, -, m, -⟩ := aux_sym_10091
  obtain ⟨-, -, -, -, -, -, n1, aux_sym_6544⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < aux_sym_8639 D (aux_sym_816 ι y₀) v := fun v => (aux_sym_10142 (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ aux_sym_8639 D (aux_sym_816 ι y₀) v := fun v => (aux_sym_10142 (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => aux_eq_lem_10988 (aux_sym_9054 i k)
  choose w hw using fun k => aux_eq_lem_10988 (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : aux_sym_8218 (aux_sym_7755 (of u *ᵥ w)) = (d * q : ℝ) • (aux_sym_816 ι y₀ + aux_sym_4062 ι *ᵥ (aux_sym_8218 t - y₀)) := by
    rw [mulVec_sub, show aux_sym_816 ι y₀ = aux_sym_4062 ι *ᵥ y₀ from rfl, add_sub_cancel, eq_of_matrix_lem_481]
    refine funext fun i => (congrArg Rat.cast (show aux_sym_7755 (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [aux_sym_8218])
    simp only [aux_sym_7755, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_8706 : ∀ x : aux_sym_3583 D.n ℤ, aux_sym_8218 (aux_sym_7755 x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 (aux_sym_7755 x) = (x ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [aux_sym_8218, aux_sym_7755, aux_sym_9261, mulVec, dotProduct]
  have aux_sym_5336 := aux_sym_8706 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show aux_sym_8218 (aux_sym_7755 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 (of u *ᵥ w))) *ᵥ aux_sym_8218 (aux_sym_7755 a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [aux_decl_296]; rfl), eT, aux_sym_8511, aux_sym_5935, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    aux_eq_lem_3627 (ad D.L ℝ (aux_sym_4062 ι *ᵥ _) *ᵥ _) (ad D.L ℝ (aux_sym_816 ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at aux_sym_5336
  have aux_sym_3759 := pd (aux_sym_8218 (aux_sym_7755 a)) fun e => a0 (funext fun i => by simpa [aux_sym_8218, aux_sym_7755] using congrFun e i)
  have aux_sym_5555 := aux_sym_8706 a
  change 1 ≤ _ * aux_sym_8639 D _ _
  generalize aux_sym_8218 (aux_sym_7755 a) = b at aux_sym_5336 aux_sym_5555 aux_sym_3759 ⊢
  generalize aux_sym_4062 ι *ᵥ (aux_sym_8218 t - y₀) = v at aux_sym_5336 ht
  generalize aux_sym_816 ι y₀ = y at *
  have f : aux_sym_8639 D y b = -(b ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [aux_eq_lem_8861, aux_sym_8639, show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have aux_sym_8407 := abs_le.1 (abs_le_of_sq_le_sq (b := aux_sym_8639 D y b / 16) ((aux_sym_6544 _ _).2.trans ((mul_le_mul ((aux_sym_6544 y b).1.trans
    (mul_le_mul_of_nonneg_right n1 aux_sym_3759.le)) (aux_sym_6544 v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos aux_sym_3759 aux_sym_3759]))) (by positivity))
  have aux_sym_6691 := abs_le.1 ((abs_le_of_sq_le_sq ((aux_sym_6544 _ _).2.trans_eq (sq _).symm) (nn _)).trans ((aux_sym_6544 v b).1.trans
    (mul_le_mul_of_nonneg_right (show aux_sym_8639 D y v ≤ 1 / 16 by nlinarith [nn v]) aux_sym_3759.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← aux_sym_5336, ← aux_sym_5555]; nlinarith
  have aux_sym_7014 := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at aux_sym_7014 ⊢
  rw [← aux_sym_5336, ← aux_sym_5555] at aux_sym_7014
  nlinarith

end aux_sym_6671.aux_sym_10278.M
