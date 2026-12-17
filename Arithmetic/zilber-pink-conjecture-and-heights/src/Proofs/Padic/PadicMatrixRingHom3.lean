import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs34 Eqv aux_sym_3395 aux_sym_10647)
variable {p n : ℕ}
abbrev auxDef_9580 (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def aux_sym_7115 (p : ℕ) : ℚ →+* aux_sym_1633 p := Pi.ringHom fun _ => Rat.castHom _
theorem aux_eq_lem_4272 (α : aux_sym_5046 n ℚ) : aux_sym_4055 p α = (aux_sym_7115 p).mapMatrix α := rfl
theorem aux_eq_lem_7517 (α β : aux_sym_5046 n ℚ) : aux_sym_4055 p (α * β) = aux_sym_4055 p α * aux_sym_4055 p β := map_mul (aux_sym_7115 p).mapMatrix α β
theorem aux_eq_lem_7028 : aux_sym_4055 p (1 : aux_sym_5046 n ℚ) = 1 := map_one (aux_sym_7115 p).mapMatrix
theorem aux_eq_lem_15127 (α : aux_sym_5046 n ℚ) (k : ℕ) : aux_sym_4055 p (α ^ k) = aux_sym_4055 p α ^ k := map_pow (aux_sym_7115 p).mapMatrix α k
theorem aux_eq_lem_6723 (α β : aux_sym_5046 n ℚ) : aux_sym_4055 p (α - β) = aux_sym_4055 p α - aux_sym_4055 p β := map_sub (aux_sym_7115 p).mapMatrix α β
theorem aux_eq_lem_14197 (α : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_4055 p α *ᵥ aux_sym_10311 p x = aux_sym_10311 p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (aux_sym_7115 p) α x i).symm
theorem aux_lem_9409 (p : ℕ) : Nonempty (auxDef_9580 p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem aux_injective_lem_396 : Function.Injective (aux_sym_7115 p) := fun _ _ h => (aux_lem_9409 p).elim fun q => Rat.cast_injective (congrFun h q)
theorem aux_lem_30062 : Function.Injective (aux_sym_4055 p : aux_sym_5046 n ℚ → _) := Matrix.map_injective aux_injective_lem_396
theorem aux_injective_lem_263 : Function.Injective (aux_sym_10311 p : aux_sym_3583 n ℚ → _) := fun _ _ h => funext fun i => aux_injective_lem_396 (congrFun h i)
theorem aux_eq_lem_7136 (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_5619 (A : aux_sym_5046 n ℤ) (k : ℕ) : aux_sym_3395 (A ^ k) = aux_sym_3395 A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def aux_sym_2031 (q : auxDef_9580 p) (r : ℝ) (a : aux_sym_5046 n (aux_sym_1633 p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : auxDef_9580 p} {r s : ℝ} {a b a' b' : aux_sym_5046 n (aux_sym_1633 p)} {M : ℕ}
theorem aux_sym_2031.mul (h : aux_sym_2031 q r a) (h' : aux_sym_2031 q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : aux_sym_2031 q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem aux_sym_2031.add (h : aux_sym_2031 q r a) (h' : aux_sym_2031 q r b) : aux_sym_2031 q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem aux_sym_2031.aux_sym_191 (h : aux_sym_2031 q r a) : aux_sym_2031 q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem aux_sym_2031.mono (h : aux_sym_2031 q r a) (e : r ≤ s) : aux_sym_2031 q s a := fun i j => (h i j).trans e
theorem aux_sym_2031.symm (h : aux_sym_2031 q r (a - b)) : aux_sym_2031 q r (b - a) := neg_sub a b ▸ h.aux_sym_191
theorem aux_sym_2031.trans (h : aux_sym_2031 q r (a - b)) (h' : aux_sym_2031 q r (b - b')) : aux_sym_2031 q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem aux_lem_23385 (A : aux_sym_5046 n ℤ) : aux_sym_2031 q 1 (aux_sym_4055 p (aux_sym_3395 A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem aux_lem_23791 : aux_sym_2031 q 1 (1 : aux_sym_5046 n (aux_sym_1633 p)) := by
  have := aux_lem_23385 (q := q) (1 : aux_sym_5046 n ℤ)
  rwa [aux_sym_3395, Matrix.map_one _ Int.cast_zero Int.cast_one, aux_eq_lem_7028] at this
theorem aux_sym_2031.aux_lem_3202 (h : aux_sym_2031 q 1 a) (h' : aux_sym_2031 q 1 b) : aux_sym_2031 q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem aux_sym_2031.pow (h : aux_sym_2031 q 1 a) (k : ℕ) : aux_sym_2031 q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ aux_lem_23791
  | succ k ih => exact pow_succ a k ▸ ih.aux_lem_3202 h
theorem aux_sym_2031.aux_sym_828 (h : aux_sym_2031 q r (a - a')) (h' : aux_sym_2031 q r (b - b')) (hr : 0 ≤ r) (ha : aux_sym_2031 q 1 a) (hb : aux_sym_2031 q 1 b') :
    aux_sym_2031 q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem aux_lem_8454 (hr : 0 ≤ r) : aux_sym_2031 q r (a - a) := fun i j => by simpa using hr
theorem aux_sym_2031.aux_lem_67 (h : aux_sym_2031 q r (a - a')) (hr : 0 ≤ r) (ha : aux_sym_2031 q 1 a) (ha' : aux_sym_2031 q 1 a') (k : ℕ) : aux_sym_2031 q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact aux_lem_8454 hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.aux_sym_828 h hr (ha.pow k) ha'
theorem aux_sym_2605 : normDef_41 M a b ↔ ∀ q : auxDef_9580 p, aux_sym_2031 q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem aux_sym_10707 (q : auxDef_9580 p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem aux_sym_7175 (q : auxDef_9580 p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (aux_sym_10707 q k)
theorem aux_sym_2031.aux_lem_16179 (h : aux_sym_2031 q r (a - b)) (hr : r ≤ 1) (hb : aux_sym_2031 q 1 b) : aux_sym_2031 q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem AuxNs6770.int {u : ℕ → aux_sym_5046 n ℤ} (h : AuxNs6770 u a) : aux_sym_2031 q 1 a :=
  (aux_sym_2605.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.aux_lem_16179 (aux_sym_10707 q 1) (aux_lem_23385 _)
theorem of_norm_lem_18 {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem aux_lem_29426 (S : Set (auxDef_9580 p)) (hM : 0 < M) {α : aux_sym_5046 n ℚ} (h : ∀ q ∈ S, aux_sym_2031 q ‖(M : ℚ_[q.1.1])‖ (aux_sym_4055 p α)) :
    ∃ (d : ℕ) (A : aux_sym_5046 n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • aux_sym_3395 A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine of_norm_lem_18 ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [aux_sym_3395, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem aux_lem_19064 {α β : aux_sym_5046 n ℚ} (hM : 0 < M) (h : normDef_41 M (aux_sym_4055 p α) (aux_sym_4055 p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := aux_lem_29426 Set.univ hM (α := α - β) fun q _ => aux_eq_lem_6723 α β ▸ aux_sym_2605.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem aux_sym_10535 (hp : p.Prime) (q : auxDef_9580 p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (aux_sym_10707 q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem of_prime_lem_86 (hp : p.Prime) {α β : aux_sym_5046 n ℚ} (h : Eqv p M α β) : normDef_41 M (aux_sym_4055 p α) (aux_sym_4055 p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [aux_sym_3395, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, aux_sym_10535 hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← aux_eq_lem_6723]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem aux_lem_5527 {A B : aux_sym_5046 n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : normDef_41 M (aux_sym_4055 p (aux_sym_3395 A)) (aux_sym_4055 p (aux_sym_3395 B))) : aux_sym_2711 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := aux_lem_19064 hM h
  have := congrFun (congrFun e i) j
  simp only [aux_sym_3395, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem eq_of_prime_lem_114 (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, AuxNs34 p M → normDef_41 M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((aux_sym_7175 q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end aux_sym_6671.aux_sym_4504
