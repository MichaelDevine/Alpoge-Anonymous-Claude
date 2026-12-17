import Proofs.MvPolynomial.MvpolyMatrixFinrankLe4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix
theorem aux_iff_lem_1459 (D : AuxStruct54) {c : ℕ} (hc : aux_sym_4729.AuxNs301.auxDef_3194 D c) : ∀ (x : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aux_sym_816 δ y = y ↔ y = x) → aux_sym_2902.AuxNs4273 (linearMapDef_7 δ) B →
      ∃ t : aux_sym_3583 D.n ℤ, E.AuxNs2409 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + mvpolyFinsetSumDef_4 D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix h_step_16431
  have hxV : x ∈ aux_sym_4713 (linearMapDef_7 δ) := aux_iff_lem_471.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ linearMapDef_7 δ, MvPolynomial.eval a (mvpolyCoeffDef_14 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvpoly_eval_ne_zero_lem_7 D 0⟩
  have aux_sym_1391 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvpoly_eval_ne_zero_lem_7 D 0⟩
  have aux_sym_8976 : ∀ j < Nat.find ex, ∀ a ∈ linearMapDef_7 δ, MvPolynomial.eval a (mvpolyCoeffDef_14 D.L j) = 0 := by
    intro j hj a ha
    by_contra aux_sym_8036
    exact Nat.find_min ex hj ⟨a, ha, aux_sym_8036⟩
  have hsub : D.Sub (linearMapDef_7 δ) := fun u hu u' hu' => aux_iff_lem_1175.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, aux_iff_lem_1175.1 hu, aux_iff_lem_1175.1 hu'])
  have h_step_28412 : D.aux_sym_5787 (linearMapDef_7 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ aux_sym_4713 (linearMapDef_7 δ), ad D.L ℝ y *ᵥ aux_sym_8218 u ∈ aux_sym_4713 (linearMapDef_7 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, aux_sym_6589, rfl⟩ := hy
        rw [aux_sym_6671.aux_sym_122.aux_eq_lem_11692, ← aux_sym_6671.aux_sym_122.eq_of_matrix_lem_167]
        exact aux_sym_6671.aux_sym_122.aux_lem_33201 (hsub v aux_sym_6589 u hu)
      | zero => simp [aux_sym_6671.L.aux_eq_zero_lem_1359]
      | add y z _ _ hy hz =>
        rw [aux_sym_6671.L.aux_sym_5935, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvpolyCoeffDef_14 D.L (Nat.find ex)).totalDegree ≤ mvpolyFinsetSumDef_4 D :=
    Finset.single_le_sum (f := fun j => (mvpolyCoeffDef_14 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_step_47829, h_step_26073, aux_sym_7917⟩ := hc (linearMapDef_7 δ) x B (mvpolyFinsetSumDef_4 D) _ h_step_28412 h_step_16431 hκ aux_sym_1391
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (aux_iff_lem_471.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, of_mvpoly_eval_lem_12 δ x' (connectedComponentIn_subset _ _ hx) hxV _ aux_sym_8976 t h_step_47829 h_step_26073, aux_sym_7917⟩
end aux_sym_6671.aux_sym_2639
namespace aux_sym_6671.aux_sym_2639.AuxNs955
open Matrix aux_sym_6671.L
open aux_sym_7103.E (aux_sym_8368)
open aux_sym_7836 (aux_sym_3395)
theorem aux_lem_24070 {aux_sym_6930 : ℕ} {D : AuxStruct54} (aux_sym_9322 : aux_sym_4729.AuxNs301.aux_sym_1382 D aux_sym_6930) (aux_sym_6806 : aux_sym_4729.AuxNs301.auxDef_3462) {C : ℝ} (_ : ⌈C⌉₊ ≤ aux_sym_6930) (c : ℝ) : ∃ b ≤ aux_sym_4729.A 30 aux_sym_6930, ∀ P,
    aux_sym_4729.AuxNs301.B.auxDef_1335 D P P c C → ∀ x (δ δ' : aux_sym_5046 D.n ℚ) (N : ℕ) A B, D.aux_sym_22 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → aux_sym_3395 A = (N : ℚ) • δ → aux_sym_3395 B = (N : ℚ) • δ' → (∀ y ∈ D.X, aux_sym_4062 δ *ᵥ y = y ↔ y = x) →
    ∃ t : aux_sym_3583 D.n ℤ, E.AuxNs2409 D ⊤ t x ∧ |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have aux_sym_8675 := aux_sym_9322.aux_sym_7269
  have := aux_sym_9322.sz.1
  obtain ⟨c₁, _, h₁⟩ := aux_sym_6806 D.n aux_sym_6930 aux_sym_8675 this
  obtain ⟨c₂, _, h₂⟩ := aux_sym_9322.aux_sym_8198
  replace h₂ := aux_iff_lem_1459 D h₂
  obtain ⟨b, aux_sym_3452, hb⟩ := aux_sym_4729.AuxNs301.B.aux_lem_24334 (f := fun q => (∑ i, ∑ j, (aux_sym_9261 D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + mvpolyFinsetSumDef_4 D + 2) ^ c₂) ^ 2) (by repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply AuxNs3977.aux_sym_207.add | apply AuxNs3977.aux_sym_207.mul | apply AuxNs3977.aux_sym_207.pow)
  refine ⟨b, aux_sym_3452.trans (by
    have := aux_sym_4729.AuxNs301.B.sum_le_lem_228 aux_sym_8675 aux_sym_9322.sz
    have : mvpolyFinsetSumDef_4 D ≤ aux_sym_4729.A 2 aux_sym_6930 := (aux_sym_4729.AuxNs301.B.aux_sym_10288 D).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
    beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun P hC x δ δ' N A B r m h i aux_sym_3759 a a' f => ?_⟩
  have i' : aux_sym_4062 δ * aux_sym_4062 δ' = 1 := by rw [← aux_eq_lem_15563, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have aux_sym_4182 : (aux_sym_4062 δ)ᵀ * D.aux_sym_6532 (aux_sym_4062 δ *ᵥ x) = D.aux_sym_6532 x * aux_sym_4062 δ' := by
    change _ * -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L _) = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L x) * _
    rw [aux_sym_10576.aux_sym_2332 (aux_eq_lem_6556 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, aux_sym_10576.aux_sym_9261 (aux_eq_lem_6556 h) i']
  rw [(f x m).2 rfl] at aux_sym_4182
  have aux_sym_10261 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (aux_eq_lem_7136 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have aux_sym_2926 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [aux_sym_8374 a, aux_sym_8374 a', transpose_smul, smul_mul_assoc, mul_smul_comm, aux_sym_4182])
    (by positivity) (by
      rw [aux_sym_10261, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have aux_sym_1771 : aux_sym_2902.aux_sym_5562.AuxNs200 (linearMapDef_7 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : aux_sym_5046 D.n ℤ) : aux_sym_5046 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (aux_sym_2926 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [aux_iff_lem_1175, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : aux_sym_7755 ((A - (N : ℤ) • (1 : aux_sym_5046 D.n ℤ) : aux_sym_5046 D.n ℤ) p) = (N : ℚ) • (δ - 1 : aux_sym_5046 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [aux_sym_7755, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 aux_sym_3759.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ aux_sym_1771)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem aux_le_lem_4059 {aux_sym_6930 : ℕ} {D : AuxStruct54} (aux_sym_9322 : aux_sym_4729.AuxNs301.aux_sym_1382 D aux_sym_6930) (aux_sym_6806 : aux_sym_4729.AuxNs301.auxDef_3462) :
    ∃ b ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : auxDef_5841 ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2) b := by
  obtain ⟨c, PP, aux_sym_3555, -, -, C, aux_sym_3044, bs⟩ := aux_sym_4729.AuxNs301.B.aux_sym_27 aux_sym_9322.red
  obtain ⟨b, aux_sym_3452, hb⟩ := aux_lem_24070 aux_sym_9322 aux_sym_6806 aux_sym_3044 c
  refine ⟨b, aux_sym_3452, fun x δ N h ⟨aux_sym_3759, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := aux_sym_3555 x m
  have u := aux_sym_2902.aux_sym_4503.aux_decl_416 g
  have u' := aux_sym_2902.aux_sym_4503.aux_decl_416 (inv_mem g)
  have e : ∀ y, aux_sym_4062 (aux_sym_5088 γ * δ * aux_sym_5088 γ⁻¹) *ᵥ y = aux_sym_47 γ (aux_sym_4062 δ *ᵥ aux_sym_47 γ⁻¹ y) := fun y => by
    rw [aux_eq_lem_15563, aux_eq_lem_15563, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (aux_sym_122.aux_eq_lem_9447 γ), congrFun (aux_sym_122.aux_eq_lem_9447 γ⁻¹)]
  have k : ∀ y, aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := fun y => by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]
  have k' : ∀ y, aux_sym_47 γ (aux_sym_47 γ⁻¹ y) = y := fun y => by rw [← aux_sym_122.aux_sym_10662, mul_inv_cancel, aux_sym_122.aux_sym_324]
  have z : ∀ {A ε}, aux_sym_3395 A = (N : ℚ) • ε → aux_sym_3395 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (aux_sym_5088 γ * ε * aux_sym_5088 γ⁻¹) := fun q => by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 ∧ aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 := aux_eq_lem_10532 γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (aux_sym_5088 γ * δ * aux_sym_5088 γ⁻¹) (aux_sym_5088 γ * δ⁻¹ * aux_sym_5088 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨aux_sym_10576.mul (aux_sym_10576.mul (aux_eq_lem_13218 u) h.1) (aux_eq_lem_13218 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (aux_sym_5088 γ⁻¹), ← mul_assoc (aux_sym_5088 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    aux_sym_3759 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (R := ℚ) u) v (aux_sym_5088 γ⁻¹ *ᵥ aux_sym_7755 t)
    rw [mulVec_mulVec _ (aux_sym_7426 ℚ γ) (aux_sym_5088 γ⁻¹), show aux_sym_7426 ℚ γ * aux_sym_5088 γ⁻¹ = 1 from i.1, one_mulVec, show aux_sym_5088 γ⁻¹ *ᵥ aux_sym_7755 t = _ from (aux_sym_122.aux_eq_lem_11509 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← eq_of_matrix_lem_481, show aux_sym_4062 (aux_sym_7426 ℚ γ) *ᵥ aux_sym_8218 v = _ from congrFun (aux_sym_122.aux_eq_lem_9447 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (R := ℝ) u) x (aux_sym_8218 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← aux_sym_10576.aux_sym_9261 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end aux_sym_6671.aux_sym_2639.AuxNs955
namespace aux_sym_6671.aux_sym_2639
open Matrix
theorem aux_lem_8195 (S : aux_sym_10109) : aux_sym_4729.AuxNs301.auxDef_388 S := by
  rintro aux_sym_6806 D aux_sym_6930 aux_sym_9322 ⟨c, _, hc⟩ pt
  have aux_sym_8675 := aux_sym_9322.aux_sym_7269
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  obtain ⟨b, _, hb⟩ := AuxNs955.aux_le_lem_4059 aux_sym_9322 aux_sym_6806
  obtain ⟨y, k, η, aux_sym_7472, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).AuxStruct101 k y ∧ (S.C D).AuxNs211 k y η ∧
      ∃ m ≤ aux_sym_4729.A 2 aux_sym_6930, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, aux_sym_6930 + aux_sym_6930 + 3, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d aux_sym_6930) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) aux_sym_7472 hh ⟨aux_sym_122.aux_lem_18342 aux_sym_7472.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [aux_sym_7755]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [aux_eq_lem_15144]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [aux_eq_lem_15144]; exact aux_sym_6671.L.aux_lem_29828⟩ (by rw [aux_eq_lem_15144]; exact hp) ht
  obtain ⟨k', -, hfin, h_step_715, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_step_53387 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_step_53387 c
  refine ⟨k', h_step_715, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end aux_sym_6671.aux_sym_2639
