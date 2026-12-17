import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero3
import Proofs.Valuation.ValuationMvpolyMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6818.aux_sym_6058
open aux_sym_10004 MvPolynomial Module IntermediateField Filter aux_sym_10583 AuxNs ENNReal
noncomputable section
variable {ν : ℕ}

theorem aux_lem_358 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {A Λ d D B P c w e J X Q : Γ} {m k a r r' p q j s t ν : ℕ}
    (aux_sym_6643 : w ≠ 0) (aux_sym_9577 : B ≠ 0) (h0 : A ≤ w ^ (2 * r') * Λ)
    (h1 : Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) ≤ P)
    (h2 : D ^ (ν + 1) * B ^ (2 * (ν + 1) * a * r) = c * w ^ (k * r)) (hp : 34 * k * r = p + 2 * r' * m)
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r')
    (h3 : 1 ≤ w ^ (j * j) * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))) (h4 : B * X ^ s = Q)
    (ht : (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t) : (d * c ^ 34) ^ (j * j) * A ^ (m * (j * j)) ≤
      J ^ ((j + 2 * ν) * (j + ν) * p) * (P ^ (j * j) * Q ^ (q * (j * j)) * e ^ (2 * ν * j * p) * X ^ t) := by
  have a1 : d * c ^ 34 * A ^ m * w ^ p ≤ P * B ^ q := by
    calc _ ≤ d * c ^ 34 * (w ^ (2 * r') * Λ) ^ m * w ^ p := by gcongr
      _ = Λ ^ m * d * (c * w ^ (k * r)) ^ 34 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show k * r * 34 = p + 2 * r' * m by rw [← hp]; ring, pow_add]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = Λ ^ m * d * (D ^ 17) ^ (ν + 1 + (ν + 1)) * (B ^ (a * r')) ^ (ν + 1 + (ν + 1)) * B ^ q := by
        rw [← h2, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * (ν + 1) * a * r * 34 = a * r' * (ν + 1 + (ν + 1)) + q by linarith, pow_add,
          show (ν + 1) * 34 = 17 * (ν + 1 + (ν + 1)) by ring]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  generalize (j + 2 * ν) * (j + ν) = n at h3 ht ⊢
  generalize j * j = i at h3 ht ⊢
  calc _ ≤ (d * c ^ 34) ^ i * A ^ (m * i) * (w ^ i * e ^ (2 * ν * j) * (J * X ^ (ν + 1)) ^ n) ^ p :=
        le_mul_of_one_le_right' (one_le_pow_of_one_le' h3 p)
    _ = (d * c ^ 34 * A ^ m * w ^ p) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by
        simp only [mul_pow, ← pow_mul, mul_comm p i]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (P * B ^ q) ^ i * (e ^ (2 * ν * j * p) * J ^ (n * p) * X ^ ((ν + 1) * n * p)) := by gcongr
    _ = _ := by rw [ht, ← h4]; simp only [mul_pow, ← pow_mul, pow_add, mul_assoc s]; simp only [mul_comm, mul_left_comm, mul_assoc]
theorem aux_le_lem_2733 {ν a r r' : ℕ} (h : r' ≤ r) : 2 * (ν + 1) * a * r' ≤ 68 * (ν + 1) * a * r :=
  Nat.mul_le_mul (Nat.mul_le_mul_right a (by omega)) h
theorem aux_le_lem_3289 {n b r r' : ℕ} (h : r' ≤ r) : 2 * r' * (4 * n) ≤ 34 * (8 * n + b) * r := by
  have := Nat.mul_le_mul_left (8 * n) h
  nlinarith [Nat.zero_le (b * r), Nat.zero_le (n * r)]
theorem aux_eq_lem_8011 {ν p q s n a b r r' : ℕ} (hp : 34 * (8 * n + b) * r = p + 2 * r' * (4 * n))
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') (aux_sym_2268 : 4 * n = a * s) : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r := by
  zify at hp hq aux_sym_2268 ⊢
  linear_combination -(ν + 1 : ℤ) * hp + s * hq + (68 * (ν + 1) * r - 2 * (ν + 1) * r' : ℤ) * aux_sym_2268
theorem aux_lem_29973 {ν p q s b r j t : ℕ} (h : (ν + 1) * p = s * q + 34 * (ν + 1) * b * r)
    (ht : t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p) :
    (ν + 1) * ((j + 2 * ν) * (j + ν)) * p = s * q * (j * j) + t := by
  zify at h ht ⊢
  linear_combination (j * j : ℤ) * h - ht
theorem aux_le_lem_8166 {ν j p c' Y a r' : ℕ} (hY : Y = (ν + 1) * (3 * ν + 2 * ν * ν)) (hj : j = p * (2 * ν * c' + Y) + 1) (ha : 0 < a)
    (hr : 0 < r') : 2 * ν * j * p * c' + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p + 1 ≤ a * r' * (j * j) := by
  have aux_sym_3336 : 0 < j := by omega
  have aux_sym_1305 : j * j = j * (p * (2 * ν * c' + Y) + 1) := by rw [← hj]
  have aux_sym_2730 : (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ Y * j := by
    calc (ν + 1) * (3 * ν * j + 2 * ν * ν) ≤ (ν + 1) * (3 * ν * j + 2 * ν * ν * j) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ aux_sym_3336) _)
      _ = Y * j := by rw [hY]; ring
  exact le_trans (by linarith [Nat.mul_le_mul_right p aux_sym_2730]) (Nat.le_mul_of_pos_left (j * j) (Nat.mul_pos ha hr))
theorem aux_le_lem_774 {ν a b q r r' C : ℕ} (hC : C = 100 * (ν + 1) * 2 ^ ν) (aux_sym_1303 : 4 * b ≤ a) (hr : r ≤ 2 ^ ν * r')
    (hq : 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r') :
    (ν + 1 + (ν + 1)) * (r' * (2 * a + b)) + q + 34 * (ν + 1) * b * r + a * r' ≤ C * (a * r') := by
  have e1 := Nat.mul_le_mul_left ((ν + 1) * a) hr
  have e2 := Nat.mul_le_mul_left ((ν + 1) * b) hr
  have aux_sym_7858 := Nat.mul_le_mul_right ((ν + 1) * 2 ^ ν * r') aux_sym_1303
  have aux_sym_755 := Nat.mul_le_mul_right ((ν + 1) * r') aux_sym_1303
  have aux_sym_6595 := Nat.mul_le_mul_left ((ν + 1) * a * r') (Nat.one_le_two_pow (n := ν))
  have aux_sym_8197 : a * r' ≤ (ν + 1) * a * r' := by nlinarith [Nat.zero_le (a * r')]
  rw [hC]
  linarith [Nat.zero_le ((ν + 1) * a * r' * 2 ^ ν), Nat.zero_le ((ν + 1) * a * r'), Nat.zero_le ((ν + 1) * b * r'),
    Nat.zero_le ((ν + 1) * b * 2 ^ ν * r')]
theorem aux_exists_lem_441 (hV : numberFieldDerivationFinrankDef) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) : ∃ s₀, ∀ s ≥ s₀, IsEmpty (AuxStruct29 ν s η) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 100 * (ν + 1) * 2 ^ ν := ⟨_, rfl⟩
  refine ⟨⌈(C : ℝ) / η⌉₊ + 1, fun s hs => ⟨fun d => ?_⟩⟩
  have := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 d.σ.Q).injective
  have h_step_7138 : (C : ℝ≥0∞) ≤ s * ENNReal.ofReal η := by
    rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul s.cast_nonneg]
    exact ofReal_le_ofReal ((div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_of_succ_le hs))))
  have s0 : 0 < s := by omega
  obtain ⟨b₀, A, e, c, hA, hc, he, hg⟩ := d.null s0
  obtain ⟨c', hc'⟩ := ENNReal.exists_nat_gt hc
  obtain ⟨b, hb⟩ : ∃ b, b = (ν + 1) * b₀ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (b + 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b + 2) * s := ⟨_, rfl⟩
  have aux_sym_8874 : b + 2 ≤ n := hn ▸ Nat.le_mul_of_pos_right _ s0
  have aux_sym_2268 : 4 * n = a * s := by rw [ha, hn]; ring
  obtain ⟨g, g1⟩ := exists_of_sum_lem d.Φ d.hom A hA (2 * a) (8 * n + b) (by rw [← hb]; linarith)
  obtain ⟨g', g2⟩ := exists_of_sum_lem d.Φ d.hom A hA a (4 * n + b) (by rw [← hb]; linarith)
  rw [← hb] at g1 g2
  obtain ⟨c₁, c0, hc₁⟩ := matrix_det_ne_zero_lem_37 g
  let S := Finset.univ.biUnion fun a => (d.Φ a).coeffs
  have hS : ∀ x ∈ S, d.toAuxStruct297.AuxStruct101 x := fun x hx => by
    obtain ⟨a, -, h⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 h
    exact d.coef a α
  have hκ : ∀ a α, (d.Φ a).coeff α ∈ Subfield.closure (S : Set d.σ.Q) := fun a α => (eq_or_ne ((d.Φ a).coeff α) 0).elim
      (fun e => by rw [e]; exact zero_mem _) fun h =>
    Subfield.subset_closure (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, coeff_mem_coeffs _ h⟩)
  obtain ⟨c₀, hc₀, aux_sym_9569⟩ := d.toAuxStruct297.aux_decl_196 (ν := ν) hV S hS _ rfl
  obtain ⟨h_step_49064, h_step_37913⟩ := ENNReal.exists_nat_gt hc₀
  obtain ⟨z, E, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := d.aux_sym_97 _ (d.subfield_lem_4 S.countable_toSet hS).1 (d.subfield_lem_4 S.countable_toSet hS).2
  obtain ⟨N₀, ⟨ε⟩⟩ := Finite.exists_equiv_fin (aux_sym_6957 ν (4 * n + b))
  have d0 := fun t => matrix_det_ne_zero_of_subfield_lem ε g' E (fun i => z i t) (fun i a α => aux_sym_7014 i (coeff_mem_of_subfield_lem hκ (g2 _) α)) (fun i j h => aux_sym_619 i j h t)
    fun i => ((aux_sym_2634 i).1 t).2
  obtain ⟨τ, _, aux_sym_1895, a1, a2, a3⟩ := sum_prod_ne_zero_of_finset_lem_2 d.σ (fun i => aux_sym_7739 (z (ε i))) (fun i e => (ofReal_pos.2 hη).not_ge
    ((aux_sym_2634 (ε i)).2.trans_eq ((congrArg _ e).trans (d.σ.aux_eq_zero_lem_306 0)))) Finset.univ
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card (aux_sym_6957 ν (8 * n + b)) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = Fintype.card (aux_sym_6957 ν (4 * n + b)) := ⟨_, rfl⟩
  rw [← hr] at hc₁
  have aux_sym_1252 : r' ≤ r ∧ r ≤ 2 ^ ν * r' ∧ 0 < r' := ⟨by rw [hr, hr']; exact card_le_lem_158 (by omega), by rw [hr, hr']; exact card_le_lem_368 n b,
    by rw [hr']; exact Fintype.card_pos_iff.2 ⟨⟨0, by simp⟩⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, 34 * (8 * n + b) * r = p + 2 * r' * (4 * n) := Nat.exists_eq_add_of_le' (aux_le_lem_3289 aux_sym_1252.1)
  obtain ⟨q, hq⟩ : ∃ q, 68 * (ν + 1) * a * r = q + 2 * (ν + 1) * a * r' :=
    Nat.exists_eq_add_of_le' (aux_le_lem_2733 aux_sym_1252.1)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (ν + 1) * (3 * ν + 2 * ν * ν) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = p * (2 * ν * c' + Y) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 34 * (ν + 1) * b * r * (j * j) + (ν + 1) * (3 * ν * j + 2 * ν * ν) * p := ⟨_, rfl⟩
  have ind := AuxStruct29.aux_lem_150 _ (fun i => z i (.inl 0)) E (fun i => ⟨aux_sym_7014 i, ((aux_sym_2634 i).1 (.inl 0)).1.1⟩) (fun i j h => aux_sym_619 i j h (.inl 0))
    fun i => ((aux_sym_2634 i).1 (.inl 0)).2
  choose D U p1 p2 aux_sym_838 using fun i => aux_sym_296 _ d.Φ d.hom hκ A hA (z i (.inl 0)) ((aux_sym_2634 i).1 (.inl 0)).1.1
    ((ind (i + 1)).comp (Prod.mk (Fin.last i)) (Prod.mk_right_injective _)) ((4 * n + 2 * a) * (j + ν) + 8 * n + b) j
      (by omega) (by nlinarith)
  have hb' : ∀ i t, aux_sym_2880 d.σ (fun O => aux_sym_9734 O (z i t)) 1 ∧ aux_sym_2880 d.σ (fun O => aux_sym_9734 O fun c => eval (z i t) (d.Φ c)) 1 := fun i t =>
    have h := ((aux_sym_2634 i).1 t).1
    have h0 : z i t ≠ 0 := fun e => one_ne_zero (h.1.symm.trans (congrFun e 0))
    ⟨⟨_, inferInstance, _, h0, fun _ => rfl, h.2.2.1⟩, _, inferInstance, _, fun e => h0 (d.aux_sym_5360 _ (congrFun e)), fun _ => rfl,
      h.2.2.2⟩
  have key := aux_sym_9569 ((j + 2 * ν) * (j + ν) * p * h_step_49064 + 1) (fun i a => z i (.inl 0) a.succ) (fun i a => ((aux_sym_2634 i).1 (.inl 0)).1.2.1 _)
    (ind _) (fun i => D i) (fun i => U i) (fun i => p1 i) (fun i => p2 i) τ aux_sym_1895 (fun _ => _) (4 * n * (j * j))
    ((j + 2 * ν) * (j + ν) * p) _ _ a1
    (fun i => ⟨pow_ne_zero (j * j) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => d0 t) (pow_ne_zero 34 c0)),
      ((((aux_sym_2880.aux_decl_100 fun t => aux_sym_2880.aux_decl_100 fun i => (((hb' (ε i) t).2.pow (2 * a)).mul ((hb' (ε i) t).1.pow b))).pow (j * j)).mul
        ((hb' i (.inl 0)).2.pow (q * (j * j)))).mul (he.pow (2 * ν * j * p))).mul ((hb' i (.inl 0)).1.pow t)⟩) fun O hO i => by
      have h_step_27837 : ∀ q : ℚ, (q : d.σ.Q) ∈ O := fun q => map_ratCast (algebraMap aux_sym_7787 d.σ.Q) q ▸ hO q
      obtain ⟨u, hu, u1, ξ, β, aux_sym_4684, aux_sym_1323, aux_sym_1492⟩ := aux_sym_838 i O (e O) h_step_27837 (hg O).1 (hg O).2.1 (hg O).2.2
      refine ⟨u, hu, u1, ?_⟩
      have s2 := Finset.prod_le_prod' fun t (_ : t ∈ Finset.univ) => aux_sym_7381 O g hν h_step_27837 aux_sym_4684 g1 aux_sym_8874 le_rfl (fun α => g' α)
        (fun α => ⟨g2 α, (g' α).2⟩) fun i => z (ε i) t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← hr'] at s2
      rw [map_pow, map_mul, map_pow, map_prod]
      refine aux_lem_358 ((map_ne_zero _).2 aux_sym_4684.ne) ((map_ne_zero _).2 aux_sym_4684.fld_2811) ?_ s2 ?_ hp hq aux_sym_1492 aux_sym_1323 ?_
      · rw [a2, Finset.prod_comm, pow_mul, hr', ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod' fun i _ => matrix_det_le_lem_23 O _ aux_sym_4684.ne _
      · rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← hc₁ ξ aux_sym_4684.ne,
          show AuxNs4597 g (2 * a) ξ β = _ from Matrix.det_mul_column _ _, Finset.prod_const, Finset.card_univ, ← hr, mul_pow,
          mul_right_comm, ← pow_mul, ← pow_mul, show 2 * a * (r * (ν + 1)) = 2 * (ν + 1) * a * r by ring, ← mul_pow,
          inv_mul_cancel₀ aux_sym_4684.fld_2811, one_pow, one_mul]
        rfl
      · exact aux_lem_29973 (aux_eq_lem_8011 hp hq aux_sym_2268) ht
  have lo : ((C * (a * r' * (j * j)) : ℕ) : ℝ≥0∞) ≤ (4 * n * (j * j) : ℕ) * d.σ.aux_sym_9676 aux_sym_1895 := by
    rw [show 4 * n * (j * j) = a * s * (j * j) by rw [aux_sym_2268], a3]
    refine le_trans ?_ (mul_le_mul_right (Finset.card_nsmul_le_sum _ _ _ fun i _ => (aux_sym_2634 (ε i)).2) _)
    rw [Nat.cast_mul, Finset.card_univ, ← hr', nsmul_eq_mul]
    exact (mul_le_mul_left h_step_7138 _).trans_eq (by push_cast; ring)
  replace key := ((mul_le_mul_right lo _).trans key).trans (add_le_add (mul_le_mul_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hc'.le _)) le_rfl) _) (mul_le_mul_right h_step_37913.le _))
  rw [← hr', Fintype.card_sum, Fintype.card_fin] at key
  norm_cast at key
  have aux_sym_1303 : 4 * b ≤ a := by omega
  have f1 := aux_le_lem_8166 (c' := c') (a := a) hY hj (by omega) aux_sym_1252.2.2
  have f2 := aux_le_lem_774 hC aux_sym_1303 aux_sym_1252.2.1 hq
  have fin : ∀ N A B : ℕ, (N + 1) * A ≤ (N + 1) * B + N → A ≤ B := fun N A B h => by_contra fun l => by
    linarith [Nat.mul_le_mul_left (N + 1) (show B + 1 ≤ A by omega)]
  have aux_sym_5555 := fin _ _ _ key
  have aux_sym_3657 := Nat.mul_le_mul_right (j * j) f2
  clear * - aux_sym_5555 aux_sym_3657 f1 ht
  linarith
theorem aux_lem_27974 (hV : numberFieldDerivationFinrankDef) (N : ℕ) (hN : 1 ≤ N) : AuxNs6818.auxDef_10264 N := aux_lem_24455 (ν := N) (aux_exists_lem_441 hV hN)
theorem aux_lem_10870 : AuxNs6818.auxDef_14215 := fun hV N hN => aux_lem_27974 hV N hN

end
end AuxNs6818.aux_sym_6058
