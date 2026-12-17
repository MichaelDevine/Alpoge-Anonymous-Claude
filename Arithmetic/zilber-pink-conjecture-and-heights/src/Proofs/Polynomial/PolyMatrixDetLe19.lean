import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.Matrix.MatrixDetRingHom34
import Proofs.Matrix.MatrixSubmoduleLinearMap13

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs5435
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.Z.AuxNs34 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902 Matrix AuxNs924
attribute [local irreducible] aux_sym_9569
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : AuxStruct54} {L : MatrixSumStruct n} {M N g g' : aux_sym_5046 n ℝ} {y : aux_sym_3583 n ℝ}
theorem aux_sym_5130 (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem aux_sym_6514 (g : AuxStruct114 F) (b : aux_sym_6058 R) (k : ℕ) (h : k ≤ 99 := by omega) : aux_sym_9569^[k] R ≤ F R := (aux_le_lem_5047 b).trans ((aux_sym_5130 (by omega)).trans (g.le R))
theorem aux_le_lem_10335 (g : AuxStruct114 F) (h : k ≤ 99) : F^[k] R ≤ aux_sym_8270 F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (aux_sym_5130 (Nat.zero_le 9)).trans (g.le x)) h R
theorem aux_lem_11460 {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : aux_sym_1701 b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem aux_lem_7978 {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : aux_sym_1701 b r :=
  aux_lem_11460 (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def aux_sym_5701 (X k : ℕ) (M : aux_sym_5046 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem aux_sym_10448 (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem aux_sym_2765 {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem aux_sym_5701.mul (h : aux_sym_5701 X k M) (c : n ≤ X) (h' : aux_sym_5701 X l N) : aux_sym_5701 X (k + l + 1) (M * N) := fun _ _ => aux_sym_10448 c fun _ => aux_sym_2765 (h _ _) (h' _ _)
theorem aux_sym_490 {B : aux_sym_5046 n ℤ} (h : ∀ i j, |B i j| ≤ X) : aux_sym_5701 X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem aux_sym_6869 (s : aux_sym_270 L X) : aux_sym_5701 X 4 (aux_sym_9261 L ℝ) := fun i j => by
  have := aux_sym_10448 s.1 fun a => (aux_sym_490 (s.2 i)).mul s.1 (aux_sym_490 (s.2 j)) a a
  simpa [aux_sym_9261, trace, mul_apply] using this
theorem aux_sym_9084 (s : aux_sym_270 L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : aux_sym_5701 X 13 (aux_sym_9137 L y) := fun i j => by
  have a : aux_sym_5701 X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact aux_sym_10448 s.1 fun a => aux_sym_2765 ((h a).trans_eq (pow_one _).symm) (aux_sym_490 (s.2 a) i j)
  refine (abs_neg _).trans_le ((aux_sym_6869 s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : aux_sym_5046 n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : aux_sym_5046 n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem aux_eq_lem_10551 (h : aux_sym_10576 L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ aux_sym_9137 L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ aux_sym_9137 L y *ᵥ v := by
  have t : aux_sym_2332 L (g *ᵥ y) * g = g * aux_sym_2332 L y := by
    rw [aux_sym_2332, aux_sym_2332, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(aux_sym_9261 L ℝ * aux_sym_2332 L _)) *ᵥ _ = _ ⬝ᵥ (-(aux_sym_9261 L ℝ * aux_sym_2332 L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.aux_sym_9261 e]
theorem aux_le_lem_5867 (h : y ∈ aux_sym_8060 L) (u w) : (u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ aux_sym_9137 L y *ᵥ u) * (w ⬝ᵥ aux_sym_9137 L y *ᵥ w) := by
  have aux_sym_4960 : ∀ M : aux_sym_5046 n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, aux_sym_9137 L y *ᵥ w = -(aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ aux_sym_9137 L y *ᵥ u) (b := -2 * (u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ w)) (c := w ⬝ᵥ aux_sym_9137 L y *ᵥ w) fun t => by
    have := (aux_lem_13689 h).posSemidef.dotProduct_mulVec_nonneg (t • u + aux_sym_2332 L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, aux_sym_4960 (aux_sym_9137 L y) (aux_lem_13689 h).1 (aux_sym_2332 L y *ᵥ w) (t • u), e (aux_sym_2332 L y *ᵥ w), aux_decl_268 h,
      dotProduct_neg (aux_sym_2332 L y *ᵥ w), aux_sym_4960 (aux_sym_9261 L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (aux_sym_2332 L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem aux_lem_19494 {α γ} (q0 : 0 < q) (h : aux_sym_8996 D q α) (m : γ ∈ D.aux_sym_5807 3) : aux_sym_8996 D q (aux_sym_5088 γ * α) :=
  ⟨aux_lem_28435 (aux_lem_10051 m) h.1, aux_lem_13046 q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (aux_mem_lem_2426 h.2))⟩

theorem aux_lem_17970 : auxDef_7551 := fun F aux_sym_8744 aux_sym_3555 _ D R b s l q aux_sym_8297 q0 α h => by
  obtain ⟨γ, m, P, aux_sym_8803, aux_sym_4298, χ, -, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := (aux_sym_3555 D R s).1 _ (aux_sym_5080 h.1 (mem_connectedComponentIn D.mem))
  have h' := aux_lem_19494 q0 h m
  rw [← aux_eq_lem_7574, ← aux_lem_29333] at aux_sym_4298 aux_sym_2416 aux_sym_9490
  refine ⟨γ, m, ?_⟩
  generalize aux_sym_5088 γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((aux_le_lem_4 R).trans (aux_sym_6514 aux_sym_8744 s.1 1))
  have aux_sym_768 : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (aux_sym_32 (by omega) (by omega)).trans ((aux_sym_6514 aux_sym_8744 aux_sym_768 1).trans ((aux_le_lem_10335 (k := 2) aux_sym_8744 (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := aux_sym_9084 (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, aux_sym_838, aux_sym_2364⟩ := s.2.2 (i, ())
    have := (K.AuxNs6209.aux_sym_1298 R (D.y₀ i) ⟨p, p1, p2, aux_sym_838, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ aux_sym_2364).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : aux_sym_4062 β * aux_sym_4062 β⁻¹ = 1 := by rw [← aux_eq_lem_15563, mul_nonsing_inv _ (det_lem_54 h'.1), aux_eq_lem_4667]
  have hm : aux_sym_10576 D.L (aux_sym_4062 β) := aux_eq_lem_6556 h'.1.2.2
  have aux_sym_2418 : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, aux_sym_4062 β *ᵥ Pi.single j 1 ⬝ᵥ aux_sym_9137 D.L (aux_sym_4062 β *ᵥ D.y₀) *ᵥ aux_sym_4062 β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [aux_eq_lem_10551 hm e]; simpa using (le_abs_self _).trans (B j j)
  have aux_sym_3836 : ∀ (T : aux_sym_5046 D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.aux_sym_6532 (aux_sym_192 D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ aux_sym_9137 D.L (aux_sym_4062 β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, aux_sym_5944⟩ := aux_mem_lem_2426 h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * aux_sym_9261 D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_4062 β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * aux_sym_9261 D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * aux_sym_9261 D.L ℝ * aux_sym_4062 β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [aux_sym_4062] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ aux_sym_5944 a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * aux_sym_9261 D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : aux_sym_7081 _ (P.1ᵀ * aux_sym_9261 D.L ℤ * Z) = (aux_sym_5088 P)ᵀ * aux_sym_9261 D.L ℚ * q • β := by rw [map_mul, map_mul, aux_sym_5944]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (aux_sym_7081 _))).ne_zero (det_ne_zero_lem_7 D.mem))
        (mul_ne_zero (by positivity) (det_lem_54 h'.1).ne_zero) this.symm
    have a := aux_le_lem_5867 (connectedComponentIn_subset _ _ aux_sym_4298) (P.1.map Int.cast *ᵥ Pi.single i 1) (aux_sym_4062 β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ aux_sym_9137 D.L (aux_sym_4062 β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← aux_sym_3836, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ aux_sym_2416 i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * aux_sym_9261 D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := aux_sym_3055 i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((aux_lem_13689 (connectedComponentIn_subset _ _ aux_sym_4298)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have aux_sym_2756 : aux_sym_5701 X 15 (P⁻¹.1.map Int.cast * aux_sym_4062 β) := fun i j => abs_le_of_sq_le_sq (by
    have := aux_sym_9490 ((P⁻¹.1.map Int.cast * aux_sym_4062 β) *ᵥ Pi.single j 1)
    rw [aux_sym_3836, mulVec_mulVec _ (P.1.map _), ← mul_assoc, aux_sym_2418, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (aux_sym_3055 a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (aux_sym_490 fun i j => (aux_sym_8803 i j).1).mul c aux_sym_2756 i j
  rw [← mul_assoc, aux_sym_2418, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine aux_sym_8505 (aux_lem_7978 (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := aux_sym_2765 (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * aux_sym_4062 β i j = (β i j).num by rw [aux_sym_4062, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem aux_sym_2477 (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : aux_sym_7081 _ B₀ = d • (aux_sym_9261 D.L ℚ)⁻¹) (S : aux_sym_5046 D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, aux_sym_8996 D q α → ∃ γ ∈ D.aux_sym_5807 3, S (aux_sym_5088 γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → aux_sym_5046 D.n ℚ, 𝒜 0 = 1 ∧
      AuxNs5727 (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i := by
  have aux_sym_9284 := Nat.mul_pos d0 q0
  have aux_sym_5336 : ∀ α, aux_sym_8996 D q α → (d * q) • α ∈ aux_sym_10380 D.n ∧ (d * q) • α⁻¹ ∈ aux_sym_10380 D.n := fun α h => by
    obtain ⟨B, e⟩ := aux_mem_lem_2426 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (aux_mem_lem_2426 h.2) d, B₀ * Bᵀ * aux_sym_9261 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show aux_sym_7081 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show aux_sym_7081 _ (aux_sym_9261 D.L ℤ) = aux_sym_9261 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (aux_sym_9261 D.L ℚ)⁻¹ * αᵀ * aux_sym_9261 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, aux_eq_lem_16247 h.1, nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : aux_sym_8996 D q 1 := ⟨aux_lem_20394, aux_lem_13046 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at aux_sym_9284 aux_sym_5336
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (aux_sym_5336 α h).1
  choose r r1 r2 using fun t : aux_sym_5046 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, aux_sym_8996 D q β ∧ ∀ α, aux_sym_8996 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, aux_sym_8996 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : aux_sym_5046 D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have aux_sym_5555 : ∀ i, aux_sym_8996 D q ((Fin.cons 1 fun i => aux_sym_5088 (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → aux_sym_5046 D.n ℚ) i) :=
    Fin.cases o fun i => aux_lem_19494 q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(aux_sym_5555 i).1, aux_lem_13046 aux_sym_9284 (aux_sym_5336 _ (aux_sym_5555 i)).1⟩, aux_lem_29732 (aux_sym_5555 i).1, aux_lem_13046 aux_sym_9284 (aux_sym_5336 _ (aux_sym_5555 i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := aux_sym_4255 (aux_sym_5555 i).1 (aux_sym_5336 _ (aux_sym_5555 i)).1 (aux_sym_5336 _ (aux_sym_5555 i)).2 dvd_rfl (aux_sym_8451 g)
    obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (aux_sym_5555 i).1 (aux_lem_10051 g)) (aux_lem_29732 (aux_sym_5555 i).1)) s c
    exact ⟨δ, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (aux_sym_5555 i).1)]⟩
  · obtain ⟨S, s, c⟩ := aux_lem_22820.1 (aux_lem_1067.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := aux_eq_lem_12967 aux_sym_9284 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (M := 3) (aux_lem_28435 h.1 (aux_lem_29732 b.1)) (mul_mem s (aux_sym_5336 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_lem_54 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem aux_sym_8407 (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show aux_sym_5088 _ * aux_sym_5088 _ = aux_sym_5088 δ from (aux_eq_lem_4990 _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), aux_sym_6691,
      nonsing_inv_mul_cancel_right _ _ (det_lem_54 b.1)]
theorem aux_lem_20445 : auxDef_8710 := fun F aux_sym_8744 aux_sym_10448 D R b s l q aux_sym_8297 q0 => by
  replace l : F R ≤ b := (aux_le_lem_10335 (k := 1) aux_sym_8744 (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((aux_sym_9261 D.L ℤ).det : ℚ) = (aux_sym_9261 D.L ℚ).det := Int.cast_det _
  have n : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_7 D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := aux_sym_6514 aux_sym_8744 s.1 0
  obtain ⟨𝒜, h⟩ := aux_sym_2477 (B₀ := (aux_sym_9261 D.L ℤ).det.sign • (aux_sym_9261 D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (det_ne_zero_lem_7 D.mem), Int.cast_smul_eq_zsmul]; rfl) (AuxNs4330 b)
    (fun i j => aux_sym_8505 (aux_lem_7978 (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (aux_sym_10448 D R b s l q aux_sym_8297 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((aux_sym_6514 aux_sym_8744 s.1 9).trans l), h⟩
  have d : (aux_sym_9261 D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := aux_sym_9261 D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := aux_sym_6869 s.2.1 i j
      simp only [aux_sym_9261, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, aux_sym_9569 (aux_sym_9569^[k] R) = aux_sym_9569^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ aux_sym_9569^[k] R → b ≤ aux_sym_9569^[k] R → a * b ≤ aux_sym_9569^[k + 1] R := fun k _ _ a b => (aux_sym_351 a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ aux_sym_9569^[k] R → b ≤ R → a ^ b ≤ aux_sym_9569^[k + 1] R := fun k _ _ a b =>
    (aux_sym_32 (a.trans (Nat.le_add_right _ _)) ((b.trans (aux_sym_2349 k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (aux_sym_2349 _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (aux_sym_2349 1 R))).trans
    ((aux_lem_14268 _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (aux_sym_8297.trans (aux_sym_2349 _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (aux_lem_25700 (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((aux_le_lem_4 (aux_sym_9569^[8] R)).trans_eq (t 8)))

end aux_sym_4729.Z.AuxNs5435
