import Mathlib
import Proofs.Matrix.MatrixFinrankSubmodule41
import Proofs.Padic.PadicMatrixSubmoduleNeZero
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Filter Topology IsUltrametricDist
open aux_sym_6671.E (aux_sym_7106)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open aux_sym_6671.E.AuxNs4262

abbrev aux_sym_4543 (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem aux_lt_lem_1210 : 0 < aux_sym_4543 l := aux_sym_6612
theorem aux_lt_lem_122 : aux_sym_4543 l < 1 := aux_decl_167

theorem norm_le_lem_32 (k : ℕ) : aux_sym_4543 l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : aux_sym_4543 l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : aux_sym_4543 l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have aux_sym_10106 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at aux_sym_10106
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def auxDef_1309 (A : aux_sym_5046 n ℚ_[l]) (k : ℕ) : aux_sym_5046 n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def sumDef_66 (A : aux_sym_5046 n ℚ_[l]) : aux_sym_5046 n ℚ_[l] := ∑' k, auxDef_1309 A k

theorem norm_le_lem_114 : ‖(1 : aux_sym_5046 n ℚ_[l])‖ ≤ 1 :=
  (aux_sym_10707 zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_le_lem_220 (A : aux_sym_5046 n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact norm_le_lem_114
  · exact norm_pow_le' A hk

theorem norm_le_lem_19 (A : aux_sym_5046 n ℚ_[l]) (k : ℕ) : ‖auxDef_1309 A k‖ ≤ (aux_sym_4543 l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold auxDef_1309
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (norm_le_lem_220 A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos aux_lt_lem_1210 k) (norm_le_lem_32 k)

theorem norm_le_lem_271 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) (k : ℕ) : ‖auxDef_1309 A k‖ ≤ aux_sym_4543 l ^ k := by
  refine (norm_le_lem_19 A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ aux_lt_lem_1210, ← sq]
  exact h

theorem norm_lem_26 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) : Summable fun k => ‖auxDef_1309 A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_lem_271 h) (summable_geometric_of_lt_one aux_lt_lem_1210.le aux_lt_lem_122)

theorem of_norm_lem_32 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) : Summable (auxDef_1309 A) := (norm_lem_26 h).of_norm

theorem norm_sum_le_lem_16 {f : ℕ → aux_sym_5046 n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem aux_eq_lem_4108 (A : aux_sym_5046 n ℚ_[l]) : auxDef_1309 A 0 = 1 := by simp [auxDef_1309]
theorem aux_eq_lem_15617 (A : aux_sym_5046 n ℚ_[l]) : auxDef_1309 A 1 = A := by simp [auxDef_1309]

theorem norm_le_lem_202 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) : ‖sumDef_66 A‖ ≤ 1 :=
  norm_sum_le_lem_16 (of_norm_lem_32 h) zero_le_one fun k => (norm_le_lem_271 h k).trans (pow_le_one₀ aux_lt_lem_1210.le aux_lt_lem_122.le)

theorem norm_le_lem_284 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) :
    ‖sumDef_66 A - 1 - A‖ ≤ (aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := of_norm_lem_32 h
  have e : sumDef_66 A - 1 - A = ∑' k, auxDef_1309 A (k + 2) := by
    rw [sumDef_66, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, aux_eq_lem_4108, aux_eq_lem_15617]
    abel
  rw [e]
  have h1 : (aux_sym_4543 l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ aux_lt_lem_1210, mul_one]
    exact h.trans (pow_le_of_le_one aux_lt_lem_1210.le aux_lt_lem_122.le two_ne_zero)
  refine norm_sum_le_lem_16 ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (norm_le_lem_19 A (k + 2)).trans ?_
  calc (aux_sym_4543 l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((aux_sym_4543 l)⁻¹ * ‖A‖) ^ k * ((aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem aux_lem_30118 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem finset_sum_eq_lem_120 {A B : aux_sym_5046 n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ aux_sym_9366 ∈ Finset.HasAntidiagonal.antidiagonal k, auxDef_1309 A aux_sym_9366.1 * auxDef_1309 B aux_sym_9366.2 = auxDef_1309 (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun aux_sym_9366 hpq => ?_
  obtain ⟨p, q⟩ := aux_sym_9366
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [auxDef_1309]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, aux_lem_30118]

theorem eq_of_norm_lem_13 {A B : aux_sym_5046 n ℚ_[l]} (hA : ‖A‖ ≤ aux_sym_4543 l ^ 2) (hB : ‖B‖ ≤ aux_sym_4543 l ^ 2) (c : Commute A B) :
    sumDef_66 A * sumDef_66 B = sumDef_66 (A + B) := by
  show (∑' k, auxDef_1309 A k) * (∑' k, auxDef_1309 B k) = ∑' k, auxDef_1309 (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (norm_lem_26 hA) (norm_lem_26 hB)).trans
    (tsum_congr (finset_sum_eq_lem_120 c))

theorem aux_eq_lem_3059 : sumDef_66 (0 : aux_sym_5046 n ℚ_[l]) = 1 := by
  rw [sumDef_66, tsum_eq_single 0 fun k hk => by simp [auxDef_1309, zero_pow hk], aux_eq_lem_4108]

theorem eq_of_norm_lem_7 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) : sumDef_66 A * sumDef_66 (-A) = 1 := by
  rw [eq_of_norm_lem_13 h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, aux_eq_lem_3059]

def linearMapFinsetDef (L : MatrixSumStruct n) : aux_sym_3583 n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_5046 n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def linearMapDef_17 (x : aux_sym_3583 n ℚ_[l]) : aux_sym_5046 n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_3583 n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem norm_le_lem_310 (M : aux_sym_5046 n ℚ_[l]) (v : aux_sym_3583 n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem norm_le_lem_255 (L : MatrixSumStruct n) (v : aux_sym_3583 n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (aux_sym_10707 zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem finset_sum_mem_lem_84 (L : MatrixSumStruct n) {D : aux_sym_5046 n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : aux_sym_3583 n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ aux_sym_9366 ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose aux_sym_9366.1 • (ad L ℚ_[l] (D ^ aux_sym_9366.1 *ᵥ x) * D ^ aux_sym_9366.2) := by
  set aux_sym_8736 := LinearMap.mulLeft ℚ_[l] D
  set aux_sym_4644 := LinearMap.mulRight ℚ_[l] D
  set δ := aux_sym_8736 - aux_sym_4644
  have hc : Commute δ aux_sym_4644 := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl aux_sym_4644)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : aux_sym_8736 = δ + aux_sym_4644 := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (aux_sym_8736 ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun aux_sym_9366 _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow aux_sym_9366.1 aux_sym_9366.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem eq_of_norm_lem_20 (L : MatrixSumStruct n) {D : aux_sym_5046 n ℚ_[l]} (h : ‖D‖ ≤ aux_sym_4543 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : aux_sym_3583 n ℚ_[l]) :
    sumDef_66 D * ad L ℚ_[l] x = ad L ℚ_[l] (sumDef_66 D *ᵥ x) * sumDef_66 D := by
  let ψ : aux_sym_5046 n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_5046 n ℚ_[l] := (linearMapFinsetDef L).comp (linearMapDef_17 x)
  let h_step_27602 := LinearMap.toContinuousLinearMap ψ
  have hs := of_norm_lem_32 h
  have hf : Summable fun p => ‖ψ (auxDef_1309 D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (norm_le_lem_255 L _).trans (norm_le_lem_310 _ _)) ((norm_lem_26 h).mul_right ‖x‖)
  calc sumDef_66 D * ad L ℚ_[l] x = ∑' k, auxDef_1309 D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ aux_sym_9366 ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (auxDef_1309 D aux_sym_9366.1) * auxDef_1309 D aux_sym_9366.2 := tsum_congr fun k => by
      rw [auxDef_1309, smul_mul_assoc, finset_sum_mem_lem_84 L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun aux_sym_9366 hpq => ?_
      obtain ⟨p, q⟩ := aux_sym_9366
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [auxDef_1309, auxDef_1309, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, aux_lem_30118]
      rfl
    _ = (∑' p, ψ (auxDef_1309 D p)) * ∑' q, auxDef_1309 D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (norm_lem_26 h)).symm
    _ = ψ (sumDef_66 D) * sumDef_66 D := by
      rw [sumDef_66]
      congr 1
      exact (h_step_27602.map_tsum hs).symm
    _ = _ := rfl

theorem of_norm_lem_45 (L : MatrixSumStruct n) {D : aux_sym_5046 n ℚ_[l]} (h : ‖D‖ ≤ aux_sym_4543 l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : aux_sym_6671.Lie.AuxNs120 L (sumDef_66 D) := by
  have h' : ‖-D‖ ≤ aux_sym_4543 l ^ 2 := by rwa [norm_neg]
  have aux_sym_4725 := eq_of_norm_lem_7 h'
  rw [neg_neg] at aux_sym_4725
  exact ⟨⟨⟨sumDef_66 D, sumDef_66 (-D), eq_of_norm_lem_7 h, aux_sym_4725⟩, rfl⟩, eq_of_norm_lem_20 L h hD⟩

theorem aux_lem_24935 (L : MatrixSumStruct n) (c : ℚ_[l]) (y x : aux_sym_3583 n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, aux_sym_6671.L.aux_sym_8511, aux_sym_6671.L.aux_eq_lem_5927]

theorem eq_of_norm_lem_9 (L : MatrixSumStruct n) {X : aux_sym_5046 n ℚ_[l]} (h : ‖X‖ ≤ aux_sym_4543 l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    aux_sym_5717 L (sumDef_66 X) ∧ (sumDef_66 X)⁻¹ = sumDef_66 (-X) := by
  have h' : ‖-X‖ ≤ aux_sym_4543 l ^ 2 := by rwa [norm_neg]
  have e : (sumDef_66 X)⁻¹ = sumDef_66 (-X) := Matrix.inv_eq_right_inv (eq_of_norm_lem_7 h)
  refine ⟨⟨of_norm_lem_45 L h hD, (aux_sym_10707 zero_le_one).1 (norm_le_lem_202 h), ?_⟩, e⟩
  rw [e]; exact (aux_sym_10707 zero_le_one).1 (norm_le_lem_202 h')

theorem mem_of_submodule_norm_lem_2 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) (V : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, sumDef_66 A *ᵥ v ∈ V := by
  intro v aux_sym_6589
  have hk : ∀ k, auxDef_1309 A k *ᵥ v ∈ V := fun k => by
    rw [auxDef_1309, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using aux_sym_6589
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => auxDef_1309 A k *ᵥ v) (sumDef_66 A *ᵥ v) :=
    (of_norm_lem_32 h).hasSum.mapL (LinearMap.toContinuousLinearMap (linearMapDef_17 v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem of_norm_lem_48 {A T : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) (c : Commute A T) : Commute (sumDef_66 A) T := by
  have hs := of_norm_lem_32 h
  show sumDef_66 A * T = T * sumDef_66 A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show auxDef_1309 A k * T = T * auxDef_1309 A k
    rw [auxDef_1309, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem aux_eq_lem_7294 (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = aux_sym_4543 l ^ m := by
  rw [aux_sym_4543, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem aux_lem_14445 (𝔥 : aux_sym_6650 n ℚ_[l]) (m : ℕ) : AuxNs51 𝔥 m (1 : aux_sym_5046 n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem of_norm_lem_21 (𝔥 : aux_sym_6650 n ℚ_[l]) {m : ℕ} {g : aux_sym_5046 n ℚ_[l]} (h : ‖g - 1‖ ≤ aux_sym_4543 l ^ m) : AuxNs51 𝔥 m g :=
  fun a ha aux_sym_2268 => ⟨a, ha, by
    rw [aux_eq_lem_7294]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((norm_le_lem_310 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) aux_sym_2268)).trans h⟩

theorem aux_lem_15983 (𝔥 : aux_sym_6650 n ℚ_[l]) (m : ℕ) {g : aux_sym_5046 n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : AuxNs51 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem of_norm_lem_50 {𝔥 : aux_sym_6650 n ℚ_[l]} {m : ℕ} {u v : aux_sym_5046 n ℚ_[l]} (hu : ‖u‖ ≤ 1) (aux_sym_6589 : ‖v‖ ≤ 1)
    (pu : AuxNs51 𝔥 m u) (aux_sym_2167 : AuxNs51 𝔥 m v) : AuxNs51 𝔥 m (u * v) := fun a ha aux_sym_2268 => by
  obtain ⟨b, hb, aux_sym_3338⟩ := aux_sym_2167 a ha aux_sym_2268
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_le_lem_310 _ _).trans (mul_le_one₀ aux_sym_6589 (norm_nonneg _) aux_sym_2268)
    · rw [norm_neg]
      rw [aux_eq_lem_7294] at aux_sym_3338
      exact aux_sym_3338.trans (pow_le_one₀ aux_lt_lem_1210.le aux_lt_lem_122.le)
  obtain ⟨b', hb', h_step_15750⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ h_step_15750)
  exact ((norm_le_lem_310 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans aux_sym_3338

theorem norm_le_lem_242 (X X' : aux_sym_5046 n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_le_lem_142 _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (norm_le_lem_142 _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((norm_le_lem_220 X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem norm_le_lem_304 {X X' : aux_sym_5046 n ℚ_[l]} {r : ℝ} (hr : r ≤ aux_sym_4543 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖sumDef_66 X' - sumDef_66 X - (X' - X)‖ ≤ (aux_sym_4543 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have aux_sym_6612 : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := of_norm_lem_32 (hX.trans hr)
  have s2 := of_norm_lem_32 (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : sumDef_66 X' - sumDef_66 X - (X' - X) = ∑' k, (auxDef_1309 X' (k + 2) - auxDef_1309 X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, aux_eq_lem_4108, aux_eq_lem_15617] at a1 a2
    rw [sumDef_66, sumDef_66, ← a1, ← a2]
    abel
  rw [e]
  have hq : (aux_sym_4543 l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ aux_lt_lem_1210, mul_one]
    exact hr.trans (pow_le_of_le_one aux_lt_lem_1210.le aux_lt_lem_122.le two_ne_zero)
  refine norm_sum_le_lem_16 (t2.sub t1) (by positivity) fun k => ?_
  have e2 : auxDef_1309 X' (k + 2) - auxDef_1309 X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [auxDef_1309, auxDef_1309, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := norm_le_lem_32 (l := l) (k + 2)
  have p := norm_le_lem_242 X X' aux_sym_6612 hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((aux_sym_4543 l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos aux_lt_lem_1210 _) f) p (norm_nonneg _) (by positivity)
    _ = ((aux_sym_4543 l)⁻¹ * r) ^ k * ((aux_sym_4543 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((aux_sym_4543 l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem norm_le_lem_154 {X X' : aux_sym_5046 n ℚ_[l]} {r : ℝ} (hr : r ≤ aux_sym_4543 l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖sumDef_66 (-X) * sumDef_66 X' - 1 - (X' - X)‖ ≤ (aux_sym_4543 l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have aux_sym_6612 : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ aux_sym_4543 l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : sumDef_66 (-X) * sumDef_66 X = 1 := by
    have := eq_of_norm_lem_7 h1
    rwa [neg_neg] at this
  have e : sumDef_66 (-X) * sumDef_66 X' - 1 - (X' - X) =
      sumDef_66 (-X) * (sumDef_66 X' - sumDef_66 X - (X' - X)) + (sumDef_66 (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have aux_sym_1323 : (aux_sym_4543 l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos aux_lt_lem_1210 2), mul_one]; exact hr
  have n1 : ‖sumDef_66 (-X) - 1‖ ≤ r := by
    have h2 := norm_le_lem_284 h1
    have e2 : sumDef_66 (-X) - 1 = (sumDef_66 (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (aux_sym_4543 l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (aux_sym_4543 l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((aux_sym_4543 l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (aux_sym_4543 l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ aux_lt_lem_1210).2 aux_lt_lem_122.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_le_lem_142 _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_lem_202 h1)).trans (norm_le_lem_304 hr hX hX'))
  · refine (norm_le_lem_142 _ _).trans ?_
    calc ‖sumDef_66 (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (aux_sym_4543 l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left aux_sym_6612 one_le) (norm_nonneg _)

theorem norm_le_lem_207 {A : aux_sym_5046 n ℚ_[l]} (h : ‖A‖ ≤ aux_sym_4543 l ^ 2) : ‖sumDef_66 A - 1‖ ≤ ‖A‖ := by
  have e : sumDef_66 A - 1 = (sumDef_66 A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((norm_le_lem_284 h).trans ?_) le_rfl)
  have q : (aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos aux_lt_lem_1210 2), mul_one]; exact h
  calc (aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((aux_sym_4543 l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section h_step_20184
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open aux_sym_6671.E.AuxNs4262

theorem norm_finset_le_of_submodule_lem (L : MatrixSumStruct n) (𝔥 : aux_sym_6650 n ℚ_[l]) (C : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])) (hC : C ⊓ aux_sym_9307 L 𝔥 = ⊥) :
    ∃ (S : Finset (aux_sym_3583 n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : aux_sym_5046 n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have AuxStruct242 : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, aux_sym_4543 l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (aux_lt_lem_122 (l := l))
    refine ⟨N, ?_⟩
    calc aux_sym_4543 l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have aux_sym_1595 : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : aux_sym_3583 n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : aux_sym_3583 n ℚ_[l] →ₗ[ℚ_[l]] aux_sym_3583 n ℚ_[l] := H'.projection 𝔥 hc.symm
  have h_step_13469 : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let h_step_23078 := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → aux_sym_3583 n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (linearMapDef_17 ((l : ℚ_[l]) ^ N • (s : aux_sym_3583 n ℚ_[l]))) ∘ₗ (linearMapFinsetDef L) ∘ₗ C.subtype
  have h_step_44615 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : aux_sym_3583 n ℚ_[l]))) := fun _ _ => rfl
  have h_step_22133 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (h_step_13469 _).1 ((h_step_44615 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ aux_sym_7933), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (aux_sym_3583 n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : aux_sym_3583 n ℚ_[l]) ∈ aux_sym_9307 L 𝔥 := by
      simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [aux_sym_6671.L.aux_eq_lem_10312]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : aux_sym_3583 n ℚ_[l]) ∈ C ⊓ aux_sym_9307 L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, h_step_21447, hK0⟩ := Φ.exists_antilipschitzWith h_step_22133
  refine ⟨S, N, K0 * (2 * ‖h_step_23078‖) + 1, by positivity, AuxStruct242, aux_sym_1595, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖h_step_23078‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, h_step_29025, aux_sym_3338⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : aux_sym_3583 n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (h_step_13469 b).2 h_step_29025, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖h_step_23078‖ * δ :=
      (h_step_23078.le_opNorm _).trans (mul_le_mul_of_nonneg_left aux_sym_3338 (norm_nonneg _))
    have aux_sym_6544 : ‖π (F *ᵥ w)‖ ≤ ‖h_step_23078‖ * ‖F‖ :=
      (h_step_23078.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_le_lem_310 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (aux_sym_1595 s s.2))) (norm_nonneg _))
    calc _ ≤ ‖h_step_23078‖ * δ + ‖h_step_23078‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 aux_sym_6544)
      _ ≤ ‖h_step_23078‖ * max δ ‖F‖ + ‖h_step_23078‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖h_step_23078‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖h_step_23078‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖h_step_23078‖) + 1) * max δ ‖F‖ := by nlinarith

end h_step_20184

section h_step_36400
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open aux_sym_6671.E.AuxNs4262

theorem norm_le_lem_40 (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem norm_lt_lem_18 {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    aux_sym_4543 l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← aux_eq_lem_7294] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem finrank_finset_le_of_submodule_lem_2 (L : MatrixSumStruct n) (𝔥 : aux_sym_6650 n ℚ_[l]) (C : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])) (hC : C ⊓ aux_sym_9307 L 𝔥 = ⊥)
    {r : ℝ} (aux_sym_6612 : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (aux_sym_5046 n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, aux_sym_5717 L g ∧ aux_sym_7106 r g 1 ∧ ∀ g' ∈ s, AuxNs51 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, AuxStruct242, aux_sym_1595, hsep⟩ := norm_finset_le_of_submodule_lem L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let aux_sym_10347 := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] aux_sym_3583 n ℚ_[l] := C.subtype ∘ₗ aux_sym_10347.equivFun.symm.toLinearMap
  have h_step_7686 : ∀ t, β t ∈ C := fun t => (aux_sym_10347.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp aux_sym_10347.equivFun.symm.injective
  obtain ⟨aux_sym_7932, h_step_18111, h_step_33515⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(aux_sym_10347 i : aux_sym_3583 n ℚ_[l])‖
  have aux_sym_9577 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_step_26419 : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (aux_sym_10347 i : aux_sym_3583 n ℚ_[l]) := by
      show ((aux_sym_10347.equivFun.symm t : C) : aux_sym_3583 n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg aux_sym_9577 fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(aux_sym_10347 j : aux_sym_3583 n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have aux_sym_5470 : 0 < aux_sym_4543 l ^ 2 := pow_pos aux_lt_lem_1210 2
  set μ := min (aux_sym_4543 l ^ 2) (min r (aux_sym_4543 l ^ 2 / K))
  have aux_sym_3731 : 0 < μ := lt_min aux_sym_5470 (lt_min aux_sym_6612 (div_pos aux_sym_5470 K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos aux_sym_3731 (by linarith : (0 : ℝ) < B + 1)) (aux_lt_lem_122 (l := l))
  set R := aux_sym_4543 l ^ k * B
  have hR : R < μ := by
    have aux_sym_8905 : 0 ≤ aux_sym_4543 l ^ k := pow_nonneg aux_lt_lem_1210.le k
    calc R ≤ aux_sym_4543 l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_8905
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have aux_sym_6736 : R ≤ aux_sym_4543 l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have aux_sym_7689 : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (aux_sym_4543 l)⁻¹ ^ 2 * R with h_step_8192
  have aux_sym_4211 : K * q < 1 := by
    have h1 : R < aux_sym_4543 l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (aux_sym_4543 l ^ 2)⁻¹ := by rw [h_step_8192, inv_pow]; ring
      _ < aux_sym_4543 l ^ 2 * (aux_sym_4543 l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ aux_sym_5470.ne'
  have h_step_28479 : (0 : ℝ) < aux_sym_7932 := NNReal.coe_pos.2 h_step_18111
  obtain ⟨M0, aux_sym_7333⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * aux_sym_7932 + 1)) (aux_lt_lem_122 (l := l))
  have hM : aux_sym_4543 l ^ M0 * (K * aux_sym_7932) ≤ 1 := by
    have p0 : 0 ≤ aux_sym_4543 l ^ M0 := pow_nonneg aux_lt_lem_1210.le M0
    calc aux_sym_4543 l ^ M0 * (K * aux_sym_7932) ≤ aux_sym_4543 l ^ M0 * (K * aux_sym_7932 + 1) := by gcongr; linarith
      _ ≤ (K * aux_sym_7932 + 1)⁻¹ * (K * aux_sym_7932 + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let aux_sym_5955 : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have h_step_49845 : ∀ t, ‖aux_sym_5955 t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_le_lem_40 _
  let X : (Fin d → Fin (l ^ m')) → aux_sym_5046 n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (aux_sym_5955 t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (aux_sym_5955 t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_le_lem_255 L _).trans (h_step_26419 _ (h_step_49845 t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → aux_sym_5046 n ℚ_[l] := fun t => sumDef_66 (X t)
  have aux_sym_3824 : ∀ t, aux_sym_5717 L (g t) ∧ (g t)⁻¹ = sumDef_66 (-X t) := fun t => eq_of_norm_lem_9 L ((hX t).trans aux_sym_6736) (fun x => aux_lem_24935 L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ AuxNs51 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' h_step_36891 hP
    set y := (l : ℚ_[l]) ^ k • (β (aux_sym_5955 t') - β (aux_sym_5955 t)) with h_step_33282
    have aux_sym_5144 : y ∈ C := C.smul_mem _ (C.sub_mem (h_step_7686 _) (h_step_7686 _))
    have aux_sym_5223 : ad L ℚ_[l] y = X t' - X t := by
      rw [h_step_33282, aux_sym_6671.L.aux_sym_8511, aux_sym_6671.L.aux_sym_6328, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with h_step_55963
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := norm_le_lem_154 aux_sym_6736 (hX t) (hX t')
      rw [← aux_sym_5223] at hb
      calc ‖F‖ = ‖sumDef_66 (-X t) * sumDef_66 (X t') - 1 - ad L ℚ_[l] y‖ := by rw [h_step_55963, (aux_sym_3824 t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact norm_le_lem_255 L y
    have hy := hsep y aux_sym_5144 F (aux_sym_4543 l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, aux_sym_3338⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (AuxStruct242 s hs)) (aux_sym_1595 s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (AuxStruct242 s hs)), ?_⟩
      rw [aux_eq_lem_7294] at aux_sym_3338
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [h_step_55963, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * aux_sym_4543 l ^ m := by
      rcases le_total (aux_sym_4543 l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_step_36891
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have aux_sym_3399 := norm_lt_lem_18 hi
    have d1 : aux_sym_4543 l ^ m' < ‖aux_sym_5955 t' - aux_sym_5955 t‖ := aux_sym_3399.trans_le (norm_le_pi_norm (aux_sym_5955 t' - aux_sym_5955 t) i)
    have d2 : ‖aux_sym_5955 t' - aux_sym_5955 t‖ ≤ aux_sym_7932 * ‖β (aux_sym_5955 t') - β (aux_sym_5955 t)‖ := by
      have := h_step_33515.le_mul_dist (aux_sym_5955 t') (aux_sym_5955 t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = aux_sym_4543 l ^ k * ‖β (aux_sym_5955 t') - β (aux_sym_5955 t)‖ := by
      rw [h_step_33282, norm_smul, norm_pow]
    have low : K * aux_sym_4543 l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have aux_sym_8905 : 0 < aux_sym_4543 l ^ k := pow_pos aux_lt_lem_1210 k
      have h5 : aux_sym_4543 l ^ m' < aux_sym_7932 * ‖β (aux_sym_5955 t') - β (aux_sym_5955 t)‖ := d1.trans_le d2
      calc K * (aux_sym_4543 l ^ m' * aux_sym_4543 l ^ k * aux_sym_4543 l ^ M0)
          = aux_sym_4543 l ^ k * aux_sym_4543 l ^ m' * (aux_sym_4543 l ^ M0 * K) := by ring
        _ ≤ aux_sym_4543 l ^ k * aux_sym_4543 l ^ m' * (1 / aux_sym_7932) := by
          gcongr
          rw [le_div_iff₀ h_step_28479]
          linarith [hM]
        _ < aux_sym_4543 l ^ k * (aux_sym_7932 * ‖β (aux_sym_5955 t') - β (aux_sym_5955 t)‖) * (1 / aux_sym_7932) := by gcongr
        _ = aux_sym_4543 l ^ k * ‖β (aux_sym_5955 t') - β (aux_sym_5955 t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (aux_sym_3824 t).1.1.1)]
    exact aux_lem_14445 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro aux_sym_6713 hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(aux_sym_3824 t).1, (aux_sym_580 aux_sym_6612).1 ((norm_le_lem_207 ((hX t).trans aux_sym_6736)).trans_lt ((hX t).trans_lt aux_sym_7689)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end h_step_36400

def finsetCardDef_69 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (𝔥 : aux_sym_6650 n ℚ_[l]) (T : aux_sym_5046 n ℚ_[l]), (aux_sym_8060 L).Nonempty →
  aux_sym_6671.Lie.AuxNs120 L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ aux_sym_9307 L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (aux_sym_5046 n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ aux_sym_9307 L 𝔥) - 1)) ∧
      ∀ g, aux_sym_5717 L g → g * T = T * g → ∃ g' ∈ s, aux_sym_5717 L g' ∧ AuxNs51 𝔥 m (g'⁻¹ * g)

theorem aux_decl_950 (h2 : finsetCardDef_69) : AuxNs539 := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, aux_sym_514⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (aux_sym_9307 L 𝔥)
  have aux_sym_9486 : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ aux_sym_9307 L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : aux_sym_9307 L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := finrank_finset_le_of_submodule_lem_2 L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := aux_sym_514 m
    refine ⟨s, ?_, hs'⟩
    rw [aux_sym_9486]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section h_step_49546
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem aux_mem_lem_1329 (L : MatrixSumStruct n) {T : aux_sym_5046 n ℚ_[l]} (hT : aux_sym_6671.Lie.AuxNs120 L T) {𝔥 : aux_sym_6650 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ aux_sym_9307 L 𝔥, T *ᵥ x ∈ aux_sym_9307 L 𝔥 := by
  intro x hx
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem finrank_linear_map_le_lem (L : MatrixSumStruct n) {T : aux_sym_5046 n ℚ_[l]} (hT : aux_sym_6671.Lie.AuxNs120 L T) {𝔥 : aux_sym_6650 n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ aux_sym_9307 L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ aux_sym_9307 L 𝔥) ≤
      Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ aux_sym_9307 L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := aux_sym_9307 L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (aux_mem_lem_1329 L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (aux_sym_3583 n ℚ_[l] ⧸ 𝔫) - 1
  omega

end h_step_49546

end aux_sym_6671.aux_sym_2639
