module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22
public import Proofs.Derivation.DerivationKaehlerMvpoly6

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs23
open NumberField Module aux_sym_4157 Filter Matrix

theorem det_ne_zero_lem_39 {L : Type} [Field L] {s s' : ℕ} (P : Matrix (Fin s') (Fin s) L)
    (Q : Matrix (Fin s) (Fin s') L) (h : Q * P = 1) : ∃ σ : Fin s → Fin s', (P.submatrix σ id).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, h_step_26873, hli⟩ := exists_linearIndependent L (Set.range fun k => P k)
  have htop : Submodule.span L (Set.range fun k => P k) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have aux_sym_6589 : v = Matrix.vecMul (Matrix.vecMul v Q) P := by
      rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
    rw [aux_sym_6589, Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : (⊤ : Submodule L (Fin s → L)) ≤ Submodule.span L (Set.range ((↑) : b → Fin s → L)) := by
    rw [Subtype.range_coe, h_step_26873, htop]
  let B := Basis.mk hli hle
  let e : Fin s ≃ b := (B.indexEquiv (Pi.basisFun L (Fin s))).symm
  have hmem : ∀ k, ∃ i, P i = (e k : Fin s → L) := fun k => hbt (e k).2
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  have hrows : LinearIndependent L fun k => (P.submatrix σ id) k := by
    have : (fun k => (P.submatrix σ id) k) = fun k => ((e k : b) : Fin s → L) := by
      funext k; rw [← hσ k]; rfl
    rw [this]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero

theorem aux_eq_lem_265 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_eq_lem_262 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) :
    D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_4 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    D (x ^ n) / x ^ n = n * (D x / x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_265 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem aux_eq_lem_6 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, eq_of_derivation_lem_4 D hx]
    push_cast
    ring
  · rw [_root_.zpow_neg, zpow_natCast, aux_eq_lem_262 D (pow_ne_zero n hx), eq_of_derivation_lem_4 D hx]
    push_cast
    ring

theorem eq_of_derivation_lem_179 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {a g : K} (ha : a ≠ 0) (hg : g ≠ 0) (k : ℤ) :
    D (a / g ^ k) / (a / g ^ k) = D a / a - k * (D g / g) := by
  rw [show a / g ^ k = a * (g ^ k)⁻¹ from div_eq_mul_inv _ _, aux_eq_lem_265 D ha (inv_ne_zero (zpow_ne_zero k hg)), aux_eq_lem_262 D (zpow_ne_zero k hg),
    aux_eq_lem_6 D hg]
  ring

theorem eq_of_derivation_lem_730 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) {g : K} (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    D g / g = (1 + g) / g * (D (1 + g) / (1 + g)) := by
  rw [map_add, Derivation.map_one_eq_zero, zero_add]
  field_simp


theorem sum_eq_of_derivation_lem_32 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem sum_eq_lem_390 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
    (κ : IntermediateField ℚ K) (κ' : IntermediateField ℚ K') {s : ℕ} (T : Fin s → K)
    (hT : IsTranscendenceBasis κ T) (D : Fin s → Derivation ℚ K K) (h_step_38058 : ∀ a, ∀ x ∈ κ, D a x = 0)
    (h_step_16601 : ∀ a c, D a (T c) = if a = c then 1 else 0) (j : K →+* K') (hj : ∀ x ∈ κ, j x ∈ κ')
    (δ : Derivation ℚ K' K') (hδ : ∀ x ∈ κ', δ x = 0) (x : K) :
    δ (j x) = ∑ a, δ (j (T a)) * j (D a x) := by
  letI : Algebra K K' := j.toAlgebra
  let f : K →ₗ[ℚ] K' :=
    { toFun := fun y => δ (j y) - ∑ a, δ (j (T a)) * j (D a y)
      map_add' := fun y z => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun q y => by
        simp only [map_smul, map_rat_smul, RingHom.id_apply, mul_smul_comm, ← Finset.smul_sum, smul_sub] }
  let d : Derivation ℚ K K' := Derivation.mk' f fun y z => by
    show δ (j (y * z)) - ∑ a, δ (j (T a)) * j (D a (y * z)) =
      j y * (δ (j z) - ∑ a, δ (j (T a)) * j (D a z)) + j z * (δ (j y) - ∑ a, δ (j (T a)) * j (D a y))
    have h1 : ∀ a, δ (j (T a)) * j (D a (y * z)) =
        j y * (δ (j (T a)) * j (D a z)) + j z * (δ (j (T a)) * j (D a y)) := by
      intro a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_step_18868 : ∀ y ∈ κ, d y = 0 := by
    intro y hy
    show δ (j y) - ∑ a, δ (j (T a)) * j (D a y) = 0
    simp [hδ _ (hj y hy), h_step_38058 _ y hy]
  have aux_sym_4786 : ∀ c, d (T c) = 0 := by
    intro c
    show δ (j (T c)) - ∑ a, δ (j (T a)) * j (D a (T c)) = 0
    simp only [h_step_16601, apply_ite j, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  have hd : d = 0 := ext K κ K' (Fin s) T hT d h_step_18868 aux_sym_4786
  have := congrArg (fun d : Derivation ℚ K K' => d x) hd
  exact sub_eq_zero.1 this

theorem aux_eq_lem_40 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {K K' : Type} [Field K] [CharZero K] [Field K']
    [CharZero K'] (κ : IntermediateField ℚ K) (κ' : IntermediateField ℚ K') {s s' : ℕ} (T : Fin s → K)
    (hT : IsTranscendenceBasis κ T) (T' : Fin s' → K') (hT' : IsTranscendenceBasis κ' T')
    (D' : Fin s' → Derivation ℚ K' K') (h_step_35492 : ∀ b, ∀ x ∈ κ', D' b x = 0)
    (h_step_3280 : ∀ b c, D' b (T' c) = if b = c then 1 else 0) (j : K →+* K') (hj : ∀ x ∈ κ, j x ∈ κ')
    (hκ : ∀ y ∈ κ', ∃ x ∈ κ, j x = y) :
    ∃ N : Matrix (Fin s) (Fin s') K', N * Matrix.of (fun b a => D' b (j (T a))) = 1 := by
  classical
  let g : κ →+* κ' := (j.comp (algebraMap κ K)).codRestrict κ' fun x => hj x x.2
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hκ y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hcomp : (algebraMap κ' K').comp g = j.comp (algebraMap κ K) := by
    ext x
    rfl
  have hind : AlgebraicIndependent κ' (j ∘ T) := AlgebraicIndependent.ringHom_of_comp_eq g j hT.1 hg j.injective hcomp
  obtain ⟨t, hst, hbasis⟩ := exists_isTranscendenceBasis_superset (hind.to_subtype_range)
  obtain ⟨Δ, h_step_39194, h_step_42885⟩ := AuxNs5957.aux_lem_7385 K' κ' t ((↑) : t → K') hbasis
  let ta : Fin s → t := fun a => ⟨j (T a), hst ⟨a, rfl⟩⟩
  have aux_sym_4200 : ∀ δ : Derivation ℚ K' K', (∀ x ∈ κ', δ x = 0) → ∀ x, δ x = ∑ b, δ (T' b) * D' b x := by
    intro δ hδ x
    have h_step_18868 : ∀ y ∈ κ', (δ - ∑ b, δ (T' b) • D' b) y = 0 := by
      intro y hy
      simp [sum_eq_of_derivation_lem_32, hδ y hy, h_step_35492 _ y hy]
    have aux_sym_4786 : ∀ c, (δ - ∑ b, δ (T' b) • D' b) (T' c) = 0 := by
      intro c
      simp [sum_eq_of_derivation_lem_32, h_step_3280]
    have h0 := ext K' κ' K' (Fin s') T' hT' (δ - ∑ b, δ (T' b) • D' b) h_step_18868 aux_sym_4786
    have := congrArg (fun d : Derivation ℚ K' K' => d x) h0
    simpa [sub_eq_zero, sum_eq_of_derivation_lem_32] using this
  refine ⟨Matrix.of fun a b => Δ (ta a) (T' b), ?_⟩
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [← aux_sym_4200 (Δ (ta a)) (h_step_39194 (ta a)) (j (T c)), show j (T c) = ((ta c : t) : K') from rfl, h_step_42885]
  by_cases hac : a = c
  · subst hac
    simp
  · rw [if_neg, if_neg hac]
    intro h
    exact hac (hind.injective (congrArg Subtype.val h))

theorem aux_eq_lem_9136 (x : ℚ) : aux_sym_4157.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [aux_sym_4157.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl

theorem log_le_lem_236 (x : ℚ) : Real.log ((x.num.natAbs * x.den : ℕ) : ℝ) ≤ 2 * aux_sym_4157.ht x := by
  rw [aux_eq_lem_9136]
  have hd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  rcases eq_or_ne x.num.natAbs 0 with h0 | h0
  · have h_step_44196 : Real.log ((x.num.natAbs * x.den : ℕ) : ℝ) = 0 := by
      rw [h0, zero_mul, Nat.cast_zero, Real.log_zero]
    rw [h_step_44196]
    have : (1 : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by
      exact_mod_cast le_trans x.den_pos (le_max_right _ _)
    linarith [Real.log_nonneg this]
  have hn : (0 : ℝ) < x.num.natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [Nat.cast_mul, Real.log_mul hn.ne' hd.ne', two_mul]
  have h1 : ((x.num.natAbs : ℕ) : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h2 : ((x.den : ℕ) : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  linarith [Real.log_le_log hn h1, Real.log_le_log hd h2]

theorem aux_lem_21960 {n : ℕ} (hn : 0 < n) : aux_sym_4157.ht (n : ℚ) = Real.log n := by
  rw [aux_eq_lem_9136, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left hn]

theorem aux_le_lem_1537 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) :
    |padicValRat q x| ≤ (padicValNat q (x.num.natAbs * x.den) : ℤ) := by
  have hn : x.num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hx
  rw [padicValNat.mul hn x.den_nz, padicValRat, padicValInt, Nat.cast_add, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℤ) ≤ padicValNat q x.num.natAbs),
    (Nat.cast_nonneg _ : (0 : ℤ) ≤ padicValNat q x.den)]

theorem of_prime_lem_19 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) (h : padicValRat q x ≠ 0) :
    q ∣ x.num.natAbs * x.den := by
  have hn : x.num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.2 hx
  refine dvd_of_one_le_padicValNat ?_
  have := aux_le_lem_1537 q hx
  have h1 : 0 < |padicValRat q x| := abs_pos.2 h
  omega

theorem le_of_prime_lem_69 (q : ℕ) [Fact q.Prime] {a N : ℕ} (hN : N ≠ 0) (h : a ∣ N) :
    padicValNat q a ≤ padicValNat q N := by
  have ha : a ≠ 0 := fun h0 => hN (Nat.eq_zero_of_zero_dvd (h0 ▸ h))
  rw [← Nat.factorization_def a Fact.out, ← Nat.factorization_def N Fact.out]
  exact (Nat.factorization_le_iff_dvd ha hN).2 h q

theorem prod_eq_of_prime_lem (q : ℕ) [Fact q.Prime] (N : ℕ) :
    padicValNat q (∏ p ∈ N.primeFactors, p) = if q ∈ N.primeFactors then 1 else 0 := by
  have aux_sym_8036 : ∀ p ∈ N.primeFactors, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Nat.factorization_def _ Fact.out, Nat.factorization_prod aux_sym_8036, Finsupp.finset_sum_apply]
  rw [Finset.sum_congr rfl fun p hp => by rw [(Nat.prime_of_mem_primeFactors hp).factorization]]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem log_sum_le_lem_75 (N R : ℕ) :
    (R : ℝ) * ∑ p ∈ N.primeFactors with R < N.factorization p, Real.log p ≤ Real.log N := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.mul_sum]
  calc ∑ p ∈ N.primeFactors with R < N.factorization p, (R : ℝ) * Real.log p
      ≤ ∑ p ∈ N.primeFactors with R < N.factorization p, (N.factorization p : ℝ) * Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_filter.1 hp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp'.2.le)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp'.1).one_lt.le))
    _ ≤ ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

theorem eventually_eq_lem_33 (values : AuxNs370.AuxNs1781) {U : Ultrafilter ℕ} {J : ℕ → ℝ} (𝔸 : AuxNs6563 U J fun _ => ℚ)
    (z : 𝔸.L) (k : ℤ) : ∀ᶠ i in U, 𝔸.val i (z ^ k) = 𝔸.val i z ^ k := by
  obtain ⟨-, -, hinv, -, -, aux_sym_2720, -⟩ := values U J (fun _ => ℚ) 𝔸
  have aux_sym_5406 : ∀ n : ℕ, ∀ᶠ i in U, 𝔸.val i (z ^ n) = 𝔸.val i z ^ n := by
    intro n
    filter_upwards [aux_sym_2720 ℕ (Finset.range n) fun _ => z] with i hi
    simpa [Finset.prod_const, Finset.card_range] using hi.2
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using aux_sym_5406 n
  · filter_upwards [aux_sym_5406 n, hinv (z ^ n)] with i h1 h2
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, h2, h1]

theorem prod_ne_zero_lem_6 (N : ℕ) : ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) ≠ 0 := by
  have : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast this.ne'

theorem prod_eq_of_prime_lem_7 (q : ℕ) [Fact q.Prime] (N : ℕ) :
    padicValRat q ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) = if q ∈ N.primeFactors then 1 else 0 := by
  rw [padicValRat.of_nat, prod_eq_of_prime_lem]
  split_ifs <;> simp

theorem prod_iff_of_prime_lem (q : ℕ) [hq : Fact q.Prime] (N : ℕ) : q ∣ ∏ p ∈ N.primeFactors, p ↔ q ∈ N.primeFactors := by
  constructor
  · intro h
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.out.prime _).1 h
    rwa [(Nat.prime_dvd_prime_iff_eq hq.out (Nat.prime_of_mem_primeFactors hp)).1 hqp]
  · exact fun h => Finset.dvd_prod_of_mem _ h

theorem prod_eq_of_prime_lem_4 (q : ℕ) [hq : Fact q.Prime] {N : ℕ} (h_step_23624 : q ∈ N.primeFactors) :
    padicNorm q (1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) = 1 := by
  have h : (1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) = ((1 + ∏ p ∈ N.primeFactors, p : ℕ) : ℚ) := by push_cast; ring
  rw [h, padicNorm.nat_eq_one_iff]
  intro hdvd
  exact hq.out.not_dvd_one ((Nat.dvd_add_right ((prod_iff_of_prime_lem q N).2 h_step_23624)).1 (by simpa [add_comm] using hdvd))

theorem prod_le_of_prime_lem (q : ℕ) [hq : Fact q.Prime] {N : ℕ} (h_step_23624 : q ∈ N.primeFactors) :
    padicNorm q ((1 + ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) / ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ)) ≤ q := by
  rw [padicNorm.div, prod_eq_of_prime_lem_4 q h_step_23624, padicNorm.eq_zpow_of_nonzero (prod_ne_zero_lem_6 N),
    prod_eq_of_prime_lem_7, if_pos h_step_23624]
  simp

theorem prod_eq_of_prime_lem_3 (q : ℕ) [Fact q.Prime] {x : ℚ} (hx : x ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hdvd : x.num.natAbs * x.den ∣ N) :
    padicNorm q (x / ((∏ p ∈ N.primeFactors, p : ℕ) : ℚ) ^ padicValRat q x) = 1 := by
  have hu := prod_ne_zero_lem_6 N
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero hx (zpow_ne_zero _ hu)), padicValRat.div hx (zpow_ne_zero _ hu),
    padicValRat.zpow, prod_eq_of_prime_lem_7]
  by_cases hk : padicValRat q x = 0
  · simp [hk]
  · have hq : q ∈ N.primeFactors :=
      Nat.mem_primeFactors.2 ⟨Fact.out, (of_prime_lem_19 q hx hk).trans hdvd, hN⟩
    rw [if_pos hq, mul_one, sub_self, neg_zero, zpow_zero]

theorem aux_lem_7525 {Φ : Type} [Fintype Φ] (R : ℕ) (f : Φ → ℚ) : ∃ (u : ℕ) (B : Finset Nat.Primes), 0 < u ∧
    ((∀ φ, f φ ≠ 0) → Real.log u ≤ 2 * ∑ φ, ht (f φ) ∧ R * ∑ q ∈ B, Real.log (q : ℕ) ≤ 2 * ∑ φ, ht (f φ) ∧
      ∀ q ∉ B, (∀ φ, |padicValRat q (f φ)| ≤ R ∧ padicNorm q (f φ / (u : ℚ) ^ padicValRat q (f φ)) = 1) ∧
        ((∀ φ, padicValRat q (f φ) = 0) ∨ padicNorm q (1 + (u : ℚ)) = 1 ∧ padicNorm q ((1 + (u : ℚ)) / u) ≤ (q : ℕ))) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ φ, (f φ).num.natAbs * (f φ).den := ⟨_, rfl⟩
  have hu : 0 < ∏ p ∈ N.primeFactors, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine ⟨∏ p ∈ N.primeFactors, p, (N.primeFactors.filter fun p => R < N.factorization p).subtype Nat.Prime, hu,
    fun hf => ?_⟩
  have aux_sym_8036 : ∀ φ, (f φ).num.natAbs * (f φ).den ≠ 0 := fun φ =>
    mul_ne_zero (by simpa using Rat.num_ne_zero.2 (hf φ)) (f φ).den_nz
  have aux_sym_6804 : N ≠ 0 := hN ▸ Finset.prod_ne_zero_iff.2 fun φ _ => aux_sym_8036 φ
  have hdvd : ∀ φ, (f φ).num.natAbs * (f φ).den ∣ N := fun φ => hN ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ φ)
  have aux_sym_5417 : Real.log N ≤ 2 * ∑ φ, ht (f φ) := by
    rw [hN, Nat.cast_prod, Real.log_prod fun φ _ => Nat.cast_ne_zero.2 (aux_sym_8036 φ), Finset.mul_sum]
    exact Finset.sum_le_sum fun φ _ => log_le_lem_236 _
  refine ⟨(Real.log_le_log (Nat.cast_pos.2 hu)
    (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) (Nat.prod_primeFactors_dvd N)))).trans aux_sym_5417, ?_,
    fun q hq => ?_⟩
  · refine le_trans (le_of_eq (congrArg ((R : ℝ) * ·) ?_)) ((log_sum_le_lem_75 N R).trans aux_sym_5417)
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p) fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hR : padicValNat q N ≤ R := by
    by_contra h
    refine hq (Finset.mem_subtype.2 (Finset.mem_filter.2
      ⟨Nat.mem_primeFactors.2 ⟨q.2, dvd_of_one_le_padicValNat (by omega), aux_sym_6804⟩, ?_⟩))
    rw [Nat.factorization_def N q.2]
    omega
  refine ⟨fun φ => ⟨(aux_le_lem_1537 q (hf φ)).trans
    (Nat.cast_le.2 ((le_of_prime_lem_69 q aux_sym_6804 (hdvd φ)).trans hR)), prod_eq_of_prime_lem_3 q (hf φ) aux_sym_6804 (hdvd φ)⟩, ?_⟩
  by_cases hmem : (q : ℕ) ∈ N.primeFactors
  · exact .inr ⟨prod_eq_of_prime_lem_4 q hmem, prod_le_of_prime_lem q hmem⟩
  · refine .inl fun φ => by_contra fun h => hmem ?_
    exact Nat.mem_primeFactors.2 ⟨q.2, (of_prime_lem_19 q (hf φ) h).trans (hdvd φ), aux_sym_6804⟩

theorem of_exp_finset_lem_2 {Φ τ : Type} {E B : Finset Nat.Primes} {Λ : ℝ} {R : ℕ} {f : Φ → ℚ} {u : ℚ} {m : Φ → τ → ℚ}
    {m₁ : τ → ℚ} (arch : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (aux_sym_8494 : ∀ q : Nat.Primes, q ∈ E ∨ q ∈ B → ∀ φ a, padicNorm q (m φ a) ≤ 1)
    (unit : ∀ (q : Nat.Primes) φ (k : ℤ), |k| ≤ R → padicNorm q (f φ / u ^ k) = 1 → ∀ a,
      padicNorm q (m φ a - k * ((1 + u) / u * m₁ a)) ≤ 1)
    (one : ∀ q : Nat.Primes, padicNorm q (1 + u) = 1 → ∀ a, padicNorm q (m₁ a) ≤ 1)
    (good : ∀ q ∉ B, (∀ φ, |padicValRat q (f φ)| ≤ R ∧ padicNorm q (f φ / u ^ padicValRat q (f φ)) = 1) ∧
      ((∀ φ, padicValRat q (f φ) = 0) ∨ padicNorm q (1 + u) = 1 ∧ padicNorm q ((1 + u) / u) ≤ (q : ℕ))) :
    auxDef_7966 E Λ f m := by
  refine ⟨arch, fun q => ?_⟩
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have zero : padicNorm q 0 ≤ (q : ℕ) := by
    rw [padicNorm.zero]
    exact Nat.cast_nonneg _
  by_cases hq : q ∈ E ∨ q ∈ B
  · exact ⟨0, fun _ => rfl, fun _ => zero, fun φ a => by simpa using aux_sym_8494 q hq φ a⟩
  obtain ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩ := good q fun h => hq (.inr h)
  · refine ⟨0, fun _ => rfl, fun _ => zero, fun φ a => ?_⟩
    simpa [h₂ φ] using unit q φ _ (h₁ φ).1 (h₁ φ).2 a
  · refine ⟨fun a => (1 + u) / u * m₁ a, fun h => absurd (.inl h) hq, fun a => ?_,
      fun φ a => unit q φ _ (h₁ φ).1 (h₁ φ).2 a⟩
    rw [padicNorm.mul]
    exact (mul_le_mul h₃ (one q h₂ a) (padicNorm.nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)

theorem aux_lem_4669 (free : finsetDef_74) (𝒮 : AuxNs1802) (Y : AuxNs1544 𝒮) (S : Finset Y.K) (E : ℕ → Finset Nat.Primes)
    (η ε : ℝ) (hε : 0 < ε) (hE : ∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) :
    ∃ e : Matrix (Fin Y.s) (Fin Y.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ a, ∀ f ∈ S, f ≠ 0 →
      |(𝒮.𝔸.val i ((e *ᵥ Y.aux_sym_7139 Y.D f) a) : ℝ)| ≤ Real.exp ((η + ε) * 𝒮.J i) ∧
      ∀ q : Nat.Primes, q ∈ E i ∨ padicNorm q (𝒮.𝔸.val i (Y.ι f)) = 1 →
        padicNorm q (𝒮.𝔸.val i ((e *ᵥ Y.aux_sym_7139 Y.D f) a)) ≤ 1 := by
  classical
  have hT : ∀ i (c : ℤ), Y.T i ≠ c := fun i c h => by
    have := Y.dual i i
    rw [if_pos rfl, h, Derivation.map_intCast] at this
    exact zero_ne_one this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset Y.K, ∀ f, f ∈ Φ ↔
      (f ∈ S ∨ ∃ i, f = Y.T i ∨ f = 1 + Y.T i ∨ f = 1 + (Y.T i)⁻¹) ∧ f ≠ 0 :=
    ⟨(S ∪ Finset.univ.biUnion fun i => {Y.T i, 1 + Y.T i, 1 + (Y.T i)⁻¹}).filter (· ≠ 0), fun f => by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]⟩
  have level : Y.AuxNs2493 Φ := by
    refine ⟨fun f hf => ((hΦ f).1 hf).2, fun i => ⟨(hΦ _).2 ⟨.inr ⟨i, .inl rfl⟩, by simpa using hT i 0⟩,
      (hΦ _).2 ⟨.inr ⟨i, .inr (.inl rfl)⟩, fun h => hT i (-1) ?_⟩,
      (hΦ _).2 ⟨.inr ⟨i, .inr (.inr rfl)⟩, fun h => hT i (-1) ?_⟩⟩⟩
    · rw [Int.cast_neg, Int.cast_one]
      exact eq_neg_of_add_eq_zero_right h
    · rw [Int.cast_neg, Int.cast_one, ← inv_inv (Y.T i), eq_neg_of_add_eq_zero_right h, inv_neg, inv_one]
  obtain ⟨e, he, short⟩ := free ⟨𝒮.U, 𝒮.J, 𝒮.tendsto, 𝒮.𝔸, E, η, hE⟩
    ⟨Y.K, Y.ι, Y.κ, Y.mem_iff, Y.aux_sym_1139, Y.fg, Y.s, Y.T, Y.basis, Y.D, Y.vertical, Y.dual⟩ Φ level ε hε
  refine ⟨e, he, eventually_all.2 fun a => (short a).mono fun i hi f hf h0 => ⟨?_, fun q hq => ?_⟩⟩
  · exact hi none f ((hΦ f).2 ⟨.inl hf, h0⟩) fun _ h => nomatch h
  · have h : ((padicNorm q (𝒮.𝔸.val i ((e *ᵥ Y.aux_sym_7139 Y.D f) a)) : ℚ) : ℝ) ≤ 1 := by
      refine hi (some q) f ((hΦ f).2 ⟨.inl hf, h0⟩) fun q' h hq' => ?_
      obtain rfl := Option.some.inj h
      show ((padicNorm q (𝒮.𝔸.val i (Y.ι f)) : ℚ) : ℝ) = 1
      rw [hq.resolve_left hq', Rat.cast_one]
    exact_mod_cast h

theorem aux_lem_17797 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {𝒮 : AuxNs1802} (Y Z : AuxNs1544 𝒮) (j : Y.K →+* Z.K)
    (hj : ∀ x, Z.ι (j x) = Y.ι x) (e' : Matrix (Fin Z.s) (Fin Z.s) 𝒮.𝔸.L) (aux_sym_7719 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin Y.s) (Fin Y.s) 𝒮.𝔸.L) (σ : Fin Y.s → Fin Z.s), e.det ≠ 0 ∧
      ∀ f a, (e *ᵥ Y.aux_sym_7139 Y.D f) a = (e' *ᵥ Z.aux_sym_7139 Z.D (j f)) (σ a) := by
  have hκ : ∀ x ∈ Y.κ, j x ∈ Z.κ := fun x hx => (Z.mem_iff _).2 (by rw [hj]; exact (Y.mem_iff x).1 hx)
  have aux_sym_1139 : ∀ y ∈ Z.κ, ∃ x ∈ Y.κ, j x = y := fun y hy => by
    obtain ⟨x, hx⟩ := Y.aux_sym_1139 _ ((Z.mem_iff y).1 hy)
    exact ⟨x, (Y.mem_iff x).2 (by rw [hx]; exact (Z.mem_iff y).1 hy), Z.ι.injective ((hj x).trans hx)⟩
  obtain ⟨N, hN⟩ := aux_eq_lem_40 ext Y.κ Z.κ Y.T Y.basis Z.T Z.basis Z.D Z.vertical Z.dual j hκ aux_sym_1139
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin Z.s) (Fin Y.s) Z.K, c = Matrix.of fun b a => Z.D b (j (Y.T a)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ := det_ne_zero_lem_39 (e' * c.map Z.ι) (N.map Z.ι * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ aux_sym_7719.isUnit, ← Matrix.map_mul, hc, hN,
      Matrix.map_one _ (map_zero _) (map_one _)])
  refine ⟨_, σ, hσ, fun f a => ?_⟩
  have chain : Z.aux_sym_7139 Z.D (j f) = c.map Z.ι *ᵥ Y.aux_sym_7139 Y.D f := by
    funext b
    rw [AuxNs1544.aux_sym_7139, sum_eq_lem_390 ext Y.κ Z.κ Y.T Y.basis Y.D Y.vertical Y.dual j hκ (Z.D b) (Z.vertical b) f,
      Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc, map_mul, ← map_div₀, hj, hc]
    rfl
  rw [chain, Matrix.mulVec_mulVec]
  rfl

end aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs23

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340
open aux_sym_4157 Filter Matrix IntermediateFieldNumberFieldNs23

theorem aux_lem_27504 : auxDef_9373 := by
  intro values ext adjoin free 𝒮 Y Φ E η hΦ hη hE
  classical
  obtain ⟨hq, hneg, hinv, aux_sym_8036, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  choose C hC using fun f : Φ => 𝒮.𝔸.bounded (Y.ι f)
  obtain ⟨R, hR⟩ := exists_nat_gt (max 0 (4 * (∑ f, C f) / η))
  have h_step_12408 : (0 : ℝ) < R := (le_max_left _ _).trans_lt hR
  have h_step_20430 : 4 * ∑ f, C f ≤ R * η := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hR.le)
  choose u B hu hB using fun i => aux_lem_7525 R fun f : Φ => 𝒮.𝔸.val i (Y.ι f)
  have hB' := (eventually_all.2 fun f : Φ => aux_sym_8036 _ ((map_ne_zero Y.ι).2 (hΦ f f.2))).mono hB
  have hH : ∀ᶠ i in 𝒮.U, ∑ f : Φ, ht (𝒮.𝔸.val i (Y.ι f)) ≤ (∑ f, C f) * 𝒮.J i :=
    (eventually_all.2 hC).mono fun i hi => by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun f _ => hi f
  obtain ⟨y, hy⟩ := 𝒮.𝔸.complete (fun i => (u i : ℚ)) (2 * ∑ f, C f) (by
    filter_upwards [hB', hH] with i h₁ h₂
    rw [aux_lem_21960 (hu i)]
    linarith [h₁.1])
  obtain ⟨Z, j, g', hj, hg', -⟩ := adjoin 𝒮 Y Unit fun _ => y
  obtain ⟨g, hg⟩ : ∃ g : Z.K, Z.ι g = y := ⟨_, hg' ()⟩
  have aux_sym_3753 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (1 + y) = 1 + u i := by
    filter_upwards [𝒮.𝔸.val_add 1 y, 𝒮.𝔸.val_one, hy] with i h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have aux_sym_6647 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by simpa using hq 0
  have hg0 : g ≠ 0 := fun h => by
    obtain ⟨i, h₁, h₂⟩ := (hy.and aux_sym_6647).exists
    rw [← hg, h, map_zero, h₂] at h₁
    exact (hu i).ne (by exact_mod_cast h₁)
  have hg1 : 1 + g ≠ 0 := fun h => by
    obtain ⟨i, h₁, h₂⟩ := (aux_sym_3753.and aux_sym_6647).exists
    rw [← hg, ← map_one Z.ι, ← map_add, h, map_zero, h₂] at h₁
    have : (0 : ℚ) ≤ u i := Nat.cast_nonneg _
    linarith
  have aux_sym_4852 : ∀ f : Φ, j f ≠ 0 := fun f => (map_ne_zero j).2 (hΦ f f.2)
  obtain ⟨S, hS₁, hS⟩ : ∃ S : Finset Z.K, 1 + g ∈ S ∧ ∀ (f : Φ), ∀ k ∈ Finset.Icc (-(R : ℤ)) R, j f / g ^ k ∈ S :=
    ⟨insert (1 + g) ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun x : Φ × ℤ => j x.1 / g ^ x.2),
      Finset.mem_insert_self _ _, fun f k hk => Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩)⟩
  have h_step_11691 : ∀ f : Φ, j f ∈ S := fun f => by simpa using hS f 0 (by simp)
  obtain ⟨e', aux_sym_7719, short⟩ := aux_lem_4669 free 𝒮 Z S (fun i => E i ∪ B i) (η + η / 2) (η / 2) (half_pos hη) (by
    filter_upwards [hE, hB', hH, 𝒮.tendsto.eventually_ge_atTop 0] with i h₁ h₂ h₃ h₄
    have h₅ := Finset.sum_union_inter (s₁ := E i) (s₂ := B i) (f := fun q : Nat.Primes => Real.log (q : ℕ))
    have h₆ : 0 ≤ ∑ q ∈ E i ∩ B i, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h₇ : ∑ q ∈ B i, Real.log (q : ℕ) ≤ η / 2 * 𝒮.J i :=
      le_of_mul_le_mul_left (by nlinarith [h₂.2.1, mul_le_mul_of_nonneg_right h_step_20430 h₄]) h_step_12408
    linarith)
  obtain ⟨e, σ, he, hσ⟩ := aux_lem_17797 ext Y Z j hj e' aux_sym_7719
  obtain ⟨M, hM⟩ : ∃ M : Z.K → Fin Z.s → 𝒮.𝔸.L, ∀ f, M f = e' *ᵥ Z.aux_sym_7139 Z.D f := ⟨_, fun _ => rfl⟩
  simp only [← hM] at short hσ
  have split : ∀ (f : Φ) (k : ℤ) b, M (j f / g ^ k) b = M (j f) b + -(((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b)) := by
    intro f k b
    have h : Z.aux_sym_7139 Z.D (j f / g ^ k) =
        Z.aux_sym_7139 Z.D (j f) - (((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹)) • Z.aux_sym_7139 Z.D (1 + g) := by
      funext a
      rw [Pi.sub_apply, Pi.smul_apply, AuxNs1544.aux_sym_7139, AuxNs1544.aux_sym_7139, AuxNs1544.aux_sym_7139, eq_of_derivation_lem_179 _ (aux_sym_4852 f) hg0,
        eq_of_derivation_lem_730 _ hg0 hg1, map_sub, map_mul, map_mul, map_div₀ Z.ι (1 + g), map_add Z.ι, map_one, hg,
        map_intCast, Rat.cast_intCast, smul_eq_mul]
      ring
    rw [hM, hM, hM, h, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have aux_sym_5600 : ∀ᶠ i in 𝒮.U, ∀ f : Φ, ∀ k ∈ Finset.Icc (-(R : ℤ)) R,
      𝒮.𝔸.val i (Z.ι (j f / g ^ k)) = 𝒮.𝔸.val i (Y.ι f) / (u i : ℚ) ^ k ∧ ∀ b, 𝒮.𝔸.val i (M (j f / g ^ k) b) =
        𝒮.𝔸.val i (M (j f) b) - k * ((1 + (u i : ℚ)) / u i * 𝒮.𝔸.val i (M (1 + g) b)) := by
    refine eventually_all.2 fun f => (eventually_all_finset _).2 fun k _ => .and ?_ (eventually_all.2 fun b => ?_)
    · filter_upwards [𝒮.𝔸.val_mul (Y.ι f) (y ^ k)⁻¹, hinv (y ^ k), eventually_eq_lem_33 values 𝒮.𝔸 y k, hy]
        with i h₁ h₂ h₃ h₄
      rw [map_div₀, map_zpow₀, hj, hg, div_eq_mul_inv, h₁, h₂, h₃, h₄, div_eq_mul_inv]
    · filter_upwards [𝒮.𝔸.val_add (M (j f) b) (-(((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b))),
        hneg (((k : ℚ) : 𝒮.𝔸.L) * ((1 + y) * y⁻¹ * M (1 + g) b)),
        𝒮.𝔸.val_mul ((k : ℚ) : 𝒮.𝔸.L) ((1 + y) * y⁻¹ * M (1 + g) b), 𝒮.𝔸.val_mul ((1 + y) * y⁻¹) (M (1 + g) b),
        𝒮.𝔸.val_mul (1 + y) y⁻¹, hinv y, hq k, aux_sym_3753, hy] with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      rw [split, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Rat.cast_id]
      ring
  refine ⟨e, he, ?_⟩
  filter_upwards [short, aux_sym_5600, hB', aux_sym_3753] with i h₁ h₂ h₃ h₄
  simp only [hσ]
  refine of_exp_finset_lem_2 (B := B i) (R := R) (u := u i) (m₁ := fun a => 𝒮.𝔸.val i (M (1 + g) (σ a))) (fun f a => ?_)
    (fun q h f a => (h₁ _ _ (h_step_11691 f) (aux_sym_4852 f)).2 q (.inl (Finset.mem_union.2 h))) (fun q f k hk h a => ?_)
    (fun q h a => (h₁ _ _ hS₁ hg1).2 q (.inr ?_)) h₃.2.2
  · exact (h₁ _ _ (h_step_11691 f) (aux_sym_4852 f)).1.trans_eq (congrArg Real.exp (by ring))
  · have hk' := Finset.mem_Icc.2 (abs_le.1 hk)
    rw [← (h₂ f k hk').2]
    exact (h₁ _ _ (hS f k hk') (div_ne_zero (aux_sym_4852 f) (zpow_ne_zero _ hg0))).2 q (.inr (by rw [(h₂ f k hk').1, h]))
  · rw [map_add, map_one, hg, h₄, h]

end aux_sym_5167.V.aux_sym_6479.aux_sym_340
