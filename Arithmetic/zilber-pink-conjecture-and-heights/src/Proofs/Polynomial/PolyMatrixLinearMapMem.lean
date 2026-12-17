import Proofs.Polynomial.PolyMatrixDet95

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.AuxNs1277
open Matrix Polynomial aux_sym_6671.L
open aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_10278 (aux_sym_9701)
open aux_sym_6929 (Val aux_sym_8736)
variable {n : ℕ}

theorem aux_decl_209 {M B : aux_sym_5046 n ℚ} {P : ℂ[X]} (h : aeval (aux_sym_9701 M) P = aux_sym_9701 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show aux_sym_9701 (M ^ k) = aux_sym_9701 M ^ k from map_pow algHomComplexDef_23 M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem aux_sym_9828 {A : aux_sym_5046 n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (aux_sym_9701 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := aux_sym_111 ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (aux_sym_4155 A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply algHomComplexDef_23 A _).trans (by rw [minpoly.aeval, map_zero])
theorem aux_sym_168 {A B : aux_sym_5046 n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, aux_sym_5370⟩ := aux_sym_9828 a
  obtain ⟨T, aux_sym_10075, eT⟩ := aux_sym_9828 b
  obtain ⟨s1, s2⟩ := aux_sym_9907 aux_sym_5370
  obtain ⟨t1, t2⟩ := aux_sym_9907 eT
  obtain ⟨_, aux_sym_5336, aux_sym_5555⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS aux_sym_10075) (Nat.mul_le_mul cS aux_sym_10075)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 aux_sym_5336
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (aux_sym_5555 (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), aux_decl_209 (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, aux_sym_10607 S (aux_sym_9701 A) q.1 * aux_sym_10607 T (aux_sym_9701 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => aux_sym_10607 S (aux_sym_9701 A) z * aux_sym_10607 T (aux_sym_9701 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : aux_sym_9701 B * (aux_sym_10607 S (aux_sym_9701 A) q.1 * aux_sym_10607 T (aux_sym_9701 B) q.2) = q.2 • (aux_sym_10607 S (aux_sym_9701 A) q.1 * aux_sym_10607 T (aux_sym_9701 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (aux_sym_9701 B) (c.symm.map algHomComplexDef_23), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show aux_sym_9701 (A + (k : ℚ) • B) = aux_sym_9701 A + aux_sym_9701 ((k : ℚ) • B) from map_add algHomComplexDef_23 _ _, complex_eq_lem_353, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ}
theorem den (o : D.aux_sym_7570 𝔱 x) {δ : aux_sym_5046 D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : aux_sym_10647 N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.AuxNs313 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : aux_sym_4062 δ *ᵥ x = x := sub_eq_zero.1 (aux_sym_122.aux_lem_7492 ((aux_sym_4062 δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := aux_sym_369 o.1 h.1 u (by rw [aux_eq_lem_6556 h, f]) N
  obtain ⟨g, G, e⟩ := aeval_eq_zero_of_complex_norm_lem (eA ▸ (Matrix.isIntegral A).map algHomDef_177) s b
  obtain ⟨k, K, r, e'⟩ := G.aux_sym_196 N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.aux_sym_8326 p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, aux_sym_7755 (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ aux_sym_7755 a := fun a => by
    rw [aux_sym_122.aux_eq_lem_11509, ← eA]
    exact congrArg (· *ᵥ aux_sym_7755 a) (aeval_algHom_apply algHomDef_177 A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ aux_sym_7755 a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * aux_sym_9261 D.L ℚ), ← i, ← mul_assoc, aux_sym_10576.aux_sym_9261 h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, aux_sym_9137, aux_decl_76 a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem aux_sym_9323 (o : D.aux_sym_7570 𝔱 x) (ce : D.aux_sym_5619 𝔱 = 𝔱) {b : aux_sym_3583 D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (aux_sym_8218 b)) (ad D.L ℝ x) := by
    have := aux_eq_lem_5927 (L := D.L) x (aux_sym_8218 b)
    rw [aux_iff_lem_1689.1 (aux_sym_7515 (ce.ge m)) x o.2.2, aux_eq_zero_lem_1359] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine aux_lem_24772 (R' := -ad D.L ℝ (aux_sym_8218 b)) (aux_sym_122.aux_lem_24295 o.1) ?_ ?_ <;> rw [← aux_eq_lem_11692]
  · rw [AuxStruct54.aux_sym_6532, mul_neg, neg_mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem aux_sym_323 (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) : aux_sym_9778 := fun D => by
  obtain ⟨c, PP, c0, R⟩ := aux_sym_3555 D
  choose C hC using fun P => aux_sym_2902.aux_sym_463.aux_sym_1650 (D := D) aux_sym_2767 P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize aux_sym_5944 : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h aux_sym_9054 fx => ?_⟩
  obtain ⟨d₁, b₁, aux_sym_4684⟩ := den o h aux_sym_9054 fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have aux_sym_1524 := ((aux_lem_8125 D 3).1 γ).1 hγ |>.1
  have aux_sym_10648 := (aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 aux_sym_1524 (aux_lem_4423 o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r aux_sym_10648 (aux_sym_122.aux_lem_17073 aux_sym_1524 aux_sym_4684)
  have aux_sym_1303 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => aux_iff_lem_1823.1 (ce.ge q) a p
  have gi : ∀ y, aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (aux_eq_lem_10532 γ).2).trans (one_mulVec y)
  have tm : ∀ w, aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [aux_sym_122.aux_eq_lem_11509, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : aux_sym_3583 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s aux_sym_9867 ih =>
      obtain ⟨w, aux_sym_2567, aux_sym_7481⟩ := ih
      obtain ⟨k, aux_sym_6869, aux_sym_1197⟩ := aux_sym_168 (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, aux_sym_1303 _ (tm w) _ (tm (Pi.single j 1)), aux_eq_zero_lem_1359])) (aux_sym_9323 o ce (tm w))
        (aux_sym_9323 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem aux_sym_9867, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (aux_sym_2567 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast aux_sym_6869) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • aux_sym_7755 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [aux_sym_7755, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          aux_sym_5935, aux_sym_8511]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨aux_sym_1197, fun i p => Algebra.adjoin_singleton_le ?_ (aux_sym_7481 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ aux_sym_1197 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, aux_sym_2567, aux_sym_7481⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga aux_sym_7481
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} := fun b p => gi b ▸ aux_sym_2902.aux_sym_463.aux_sym_5684 pj aux_sym_10648
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)}).toSubmodule.comap (aux_sym_5248 D.L ℚ ∘ₗ (aux_sym_5088 γ⁻¹).mulVecLin))
    (fun j => by have := aux_sym_7481 j (Finset.mem_univ j); rwa [aux_sym_122.aux_eq_lem_11509] at this) ⟨b, p, rfl⟩
  have zc : algHomDef_177 (ad D.L ℤ a) = ad D.L ℚ (aux_sym_7755 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := aeval_eq_zero_of_complex_norm_lem (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map algHomDef_177) (aux_sym_9323 o ce ta) fun z u ne e => by
    rw [show aux_sym_9701 (ad D.L ℚ (aux_sym_7755 a)) = ad D.L ℂ fun i => a i by ext i j; simp [aux_sym_9701, ad, aux_sym_7755, Matrix.sum_apply]] at e
    have e' : aux_sym_7426 ℂ γ *ᵥ _ = aux_sym_7426 ℂ γ *ᵥ _ := congrArg (aux_sym_7426 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, aux_eq_lem_13218 aux_sym_1524, ← mulVec_mulVec, mulVec_smul, show aux_sym_7426 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (aux_le_lem_6607 (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using aux_sym_2567 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.aux_sym_196 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.aux_sym_8326 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have aux_sym_6438 := Nat.pow_pos (n := 2) aux_sym_4684.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← aux_sym_5944]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨aux_sym_1303 _ ta b, fun z => ce.le (aux_iff_lem_1823.2 fun y p => ?_)⟩, al b⟩, ⟨F.aux_sym_1403, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (aux_sym_7755 a)) q = ad D.L ℚ y := e
    have a1 := ev ((aux_sym_1303 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (aux_sym_6513 y))
    · rw [a2, h0, zero_smul]
    · rw [aux_eq_zero_lem_1359, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply algHomDef_177 _ _).symm.trans (Eq.trans ?_ (map_zero algHomDef_177).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.aux_sym_638 z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end aux_sym_6671.aux_sym_3065.AuxNs1277
