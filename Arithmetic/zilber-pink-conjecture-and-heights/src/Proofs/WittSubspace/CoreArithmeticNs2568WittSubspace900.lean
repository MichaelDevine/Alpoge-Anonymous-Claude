import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 IsMatrixExistsPred156 IsMvpolyPolyEqZeroPred22)
open W (IsPolynomialRingsNeZeroPred)

theorem witt_subspace_prop_lem_900 {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {c c' : ℕ} {h : IsPolynomialRingsEqPred490 n K}
    (hc : c ≤ c') (hz : MatrixLinearNs2588 L c h) : MatrixLinearNs2588 L c' h := by
  unfold MatrixLinearNs2588 at *
  rw [eq_top_iff, ← hz]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem witt_subspace_le_of_submodule_lem_10 {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) :
    R.m ≤ n := by
  have li : LinearIndependent K R.z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (R.π i).mulVecLin hg
    rw [map_sum, map_zero] at h1
    simp only [map_smul, Matrix.mulVecLin_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(R.matrix_linear_iff_of_submodule_lem_24 j).2.2.1 i (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), (R.matrix_linear_iff_of_submodule_lem_24 i).2.1] at h1
    exact (smul_eq_zero.1 h1).resolve_right (R.matrix_linear_iff_of_submodule_lem_24 i).1
  have := li.fintype_card_le_finrank
  simpa using this

theorem card_le_lem_644 (s : Finset Prop) : s.card ≤ 2 := by
  classical
  have : s ⊆ {True, False} := fun p _ => by
    rcases Classical.propComplete p with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem witt_subspace_le_lem_234 (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (m : ℤ)))

theorem witt_subspace_le_lem_622 {l r : ℝ} (l1 : 1 < l) (abelianHeightsDef_526 : 0 < r) {c k : ℕ} (c2 : 2 ≤ c) (hk : 1 ≤ k)
    (hK : r ^ (2 * c ^ 2) * l ^ k ≤ 1) {a : ℕ} (ha : a = max 1 (k / (4 * c ^ 2))) :
    r * l ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l ^ a ≤ 1 ∧ 0 < a ∧ a ≤ k ∧ k < 4 * c ^ 2 * (a + 1) := by
  have m0 : 0 < 4 * c ^ 2 := by positivity
  have hdm := Nat.div_add_mod k (4 * c ^ 2)
  have absDef_164 := Nat.mod_lt k m0
  have matrix_linear_le_lem_2088 := Nat.div_le_self k (4 * c ^ 2)
  have a1 : 1 ≤ a := by rw [ha]; exact le_max_left _ _
  have abelian_heights_le_lem_112 : a ≤ k := by rw [ha]; exact max_le hk matrix_linear_le_lem_2088
  have ta : k / (4 * c ^ 2) ≤ a := by rw [ha]; exact le_max_right _ _
  have matrixLinearDef_800 : k < 4 * c ^ 2 * (a + 1) := by
    have : 4 * c ^ 2 * (k / (4 * c ^ 2)) ≤ 4 * c ^ 2 * a := Nat.mul_le_mul_left _ ta
    nlinarith
  have key : 2 * c ^ 2 * (2 * a - 2) < k := by
    rcases Nat.eq_zero_or_pos (k / (4 * c ^ 2)) with h0 | h0
    · have : a = 1 := by rw [ha, h0]; rfl
      subst this; simp; omega
    · have e : a = k / (4 * c ^ 2) := by rw [ha]; exact max_eq_right h0
      have hx : 2 * a - 2 + 2 = 2 * a := by omega
      have h5 : 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 4 * c ^ 2 * a := by
        calc 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 2 * c ^ 2 * (2 * a - 2 + 2) := by ring
          _ = 2 * c ^ 2 * (2 * a) := by rw [hx]
          _ = 4 * c ^ 2 * a := by ring
      rw [← e] at hdm
      omega
  have abs_exists_lem_148 : (1 : ℝ) < l ^ k := one_lt_pow₀ l1 (by omega)
  have IsMvpolyPolyCoeffEventuallyPred : 0 < r ^ (2 * c ^ 2) := pow_pos abelianHeightsDef_526 _
  have r1 : r < 1 := by
    by_contra h
    have : 1 ≤ r ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    nlinarith
  refine ⟨?_, ?_, a1, abelian_heights_le_lem_112, matrixLinearDef_800⟩
  · by_contra h
    have h2 : 1 ≤ (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    have h3 : l ^ (2 * c ^ 2 * (2 * a - 2)) < l ^ k := pow_lt_pow_right₀ l1 key
    have e : (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) = r ^ (2 * c ^ 2) * l ^ (2 * c ^ 2 * (2 * a - 2)) := by
      rw [mul_pow, ← pow_mul, mul_comm (2 * a - 2)]
    rw [e] at h2
    nlinarith [mul_lt_mul_of_pos_left h3 IsMvpolyPolyCoeffEventuallyPred]
  · have hc3 : 2 * c ^ 2 ≤ c ^ 3 := by
      calc 2 * c ^ 2 ≤ c * c ^ 2 := Nat.mul_le_mul_right _ c2
        _ = c ^ 3 := by ring
    have h4 : r ^ c ^ 3 ≤ r ^ (2 * c ^ 2) := pow_le_pow_of_le_one abelianHeightsDef_526.le r1.le hc3
    have h5 : l ^ a ≤ l ^ k := pow_le_pow_right₀ l1.le abelian_heights_le_lem_112
    calc r ^ c ^ 3 * l ^ a ≤ r ^ (2 * c ^ 2) * l ^ k := mul_le_mul h4 h5 (by positivity) IsMvpolyPolyCoeffEventuallyPred.le
      _ ≤ 1 := hK

theorem prime_norm_dvd_lem {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) (m : ℕ) : v.ν (m : ℂ) = ‖(m : ℚ_[l])‖ := by
  rw [← v.nm, map_natCast v.κ]

theorem padic_norm_prime_ne_zero_lem {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) {m : ℕ} (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  rw [prime_norm_dvd_lem, show (m : ℚ_[l]) = ((m : ℚ) : ℚ_[l]) from (Rat.cast_natCast m).symm,
    Padic.eq_padicNorm, (padicNorm.nat_eq_one_iff m).2 h]
  simp

theorem witt_subspace_eq_of_prime_lem_66 {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) {q : ℕ} (hq : q ≠ 0) :
    (v.ν (q : ℂ))⁻¹ = (l : ℝ) ^ (q.factorization l) := by
  rw [prime_norm_dvd_lem, show (q : ℚ_[l]) = ((q : ℚ) : ℚ_[l]) from (Rat.cast_natCast q).symm,
    Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), padicValRat.of_nat,
    ← Nat.factorization_def q Fact.out]
  push_cast
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]

theorem witt_subspace_not_of_matrix_prime_lem {D D' : PolynomialRingsNs280} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | IsMatrixExistsPred156 ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_le_hyp_7830 : l ∣ Q) (h_log_ne_zero_hyp : l ∣ N) : False := by
  obtain ⟨⟨hpos, j, hj⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hN
  obtain ⟨N', rfl⟩ := h_log_ne_zero_hyp
  obtain ⟨Q', rfl⟩ := h_le_hyp_7830
  have hN' : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hmem : IsMatrixExistsPred156 ψ (l * Q') N' := ⟨hN', j + 1, fun a b => by
    have h := hj a b
    have e : (((N' * (l * Q') ^ (j + 1) : ℕ) : ℂ) • ψ) a b =
        (Q' : ℂ) * ((((l * N') * (l * Q') ^ j : ℕ) : ℂ) • ψ) a b := by
      simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact (witt_subspace_le_lem_234 Q').mul h⟩
  have h1 : l * N' ≤ N' := artin_galois_exists_of_submodule_matrix_lem hmem
  have h2 : 2 * N' ≤ l * N' := Nat.mul_le_mul_right _ hl.two_le
  linarith

theorem witt_subspace_exists_of_matrix_prime_lem {D D' : PolynomialRingsNs280} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | IsMatrixExistsPred156 ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_le_hyp_7830 : ¬ l ∣ Q) (hA : 1 ≤ N.factorization l) :
    ∃ (m : ℕ) (a : Fin D'.n) (b : Fin D.n), ¬ l ∣ m ∧
      IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1 + 1) * ((m : ℂ) * ψ a b)) ∧
      ¬ IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1) * ((m : ℂ) * ψ a b)) := by
  obtain ⟨⟨hpos, j, hj⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := hN
  have hNM : l ^ N.factorization l * (N / l ^ N.factorization l) = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have h_log_le_hyp_124 : ¬ l ∣ N / l ^ N.factorization l := Nat.not_dvd_ordCompl hl hpos.ne'
  generalize N / l ^ N.factorization l = M at hNM h_log_le_hyp_124
  generalize combinatoricsGraphDef_90 : N.factorization l = A at hNM hA ⊢
  have prop_fld_1538 : 0 < M := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hNM; omega)
  have hll : l * l ^ (A - 1) = l ^ A := by rw [← pow_succ']; congr 1; omega
  have hlt : l ^ (A - 1) * M < N := by
    rw [← hNM, ← hll, mul_assoc]
    have : 0 < l ^ (A - 1) * M := Nat.mul_pos (pow_pos hl.pos _) prop_fld_1538
    nlinarith [hl.two_le]
  have hnot : ¬ ∀ a, MatrixLinearNs2716 ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a) := fun h =>
    absurd (artin_galois_exists_of_submodule_matrix_lem ⟨Nat.mul_pos (pow_pos hl.pos _) prop_fld_1538, j, h⟩) (not_le.2 hlt)
  obtain ⟨a, ha⟩ := not_forall.1 hnot
  obtain ⟨b, hb⟩ := not_forall.1 ha
  refine ⟨M * Q ^ j, a, b, fun h => ?_, ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · exact h_log_le_hyp_124 h
    · exact h_le_hyp_7830 (hl.dvd_of_dvd_pow h)
  · have h0 := hj a b
    have e : (((N * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1 + 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Nat.sub_add_cancel hA, Matrix.smul_apply, smul_eq_mul, ← hNM]; push_cast; ring
    rw [← e]; exact h0
  · intro h0
    have hb' : ¬ IsIntegral ℤ ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b) := hb
    apply hb'
    have e : (((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]; exact h0

theorem nat_deg_le_of_finrank_lem_2 {L L' : AlgClosureLoc10} (hL : FiniteDimensional ℚ L) (hL' : FiniteDimensional ℚ L') {c : ℕ}
    (hc : Module.finrank ℚ ↥(L ⊔ L') ≤ c) {z : ℂ} (hz : z ∈ L) : (minpoly ℚ z).natDegree ≤ c := by
  have hz' : z ∈ L ⊔ L' := (le_sup_left : L ≤ L ⊔ L') hz
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz'⟩ : ↥(L ⊔ L'))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(L ⊔ L') := minpoly.natDegree_le _
    _ ≤ c := hc

theorem prod_mem_lem_204 {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem prod_mem_lem_146 {q : ℕ} (hq : q ≠ 0) (S : Finset ℕ) : ∏ p ∈ S, p ^ q.factorization p ∣ q := by
  classical
  calc ∏ p ∈ S, p ^ q.factorization p ∣ ∏ p ∈ S ∪ q.primeFactors, p ^ q.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        refine (Finset.prod_subset Finset.subset_union_right fun x _ hx => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hx
        simp [hx]
    _ = q := prod_mem_lem_204 hq

theorem prod_le_lem_196 {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset ℕ) (a : ℕ → ℕ) (hS : S ⊆ N.primeFactors)
    (h1 : ∀ p ∈ N.primeFactors, p ∉ S → N.factorization p ≤ u * q.factorization p)
    (h2 : ∀ p ∈ S, N.factorization p ≤ u * q.factorization p + w * a p) :
    N ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
  classical
  calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (prod_mem_lem_204 hN).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p ^ q.factorization p) ^ u * (if p ∈ S then (p ^ a p) ^ w else 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have l1 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        split_ifs with hpS
        · rw [← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right l1 (by have := h2 p hpS; linarith [mul_comm (q.factorization p) u, mul_comm (a p) w])
        · rw [mul_one, ← pow_mul]
          exact Nat.pow_le_pow_right l1 (by have := h1 p hp hpS; linarith [mul_comm (q.factorization p) u])
    _ = (∏ p ∈ N.primeFactors, p ^ q.factorization p) ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, Finset.prod_pow]
    _ ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        gcongr
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (prod_mem_lem_146 hq _)

theorem prod_le_lem_136 {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset CoreArithmeticInjNs2) (a : CoreArithmeticInjNs2 → ℕ)
    (hS : ∀ l ∈ S, l.1 ∣ N) (h1 : ∀ l : CoreArithmeticInjNs2, l.1 ∣ N → l ∉ S → N.factorization l ≤ u * q.factorization l)
    (h2 : ∀ l ∈ S, N.factorization l ≤ u * q.factorization l + w * a l) :
    N ≤ q ^ u * (∏ l ∈ S, l.1 ^ a l) ^ w := by
  classical
  let e : CoreArithmeticInjNs2 ↪ ℕ := ⟨fun l => l.1, Subtype.val_injective⟩
  let a' : ℕ → ℕ := fun p => if h : p.Prime then a ⟨p, h⟩ else 0
  have ha' : ∀ l : CoreArithmeticInjNs2, a' l.1 = a l := fun l => by dsimp only [a']; rw [dif_pos l.2]; rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l ∈ S, l.1 ^ a l = ∏ p ∈ S.map e, p ^ a' p := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun l _ => by rw [← ha' l]; rfl
  rw [mvpoly_poly_tot_deg_le_lem_206]
  refine prod_le_lem_196 hN hq (S.map e) a' (fun p hp => ?_) (fun p hp hpS => ?_) (fun p hp => ?_)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    exact Nat.mem_primeFactors.2 ⟨l.2, hS l hl, hN⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    refine h1 ⟨p, hpr⟩ (Nat.dvd_of_mem_primeFactors hp) fun hl => hpS ?_
    exact Finset.mem_map.2 ⟨⟨p, hpr⟩, hl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    have := h2 l hl
    rw [show e l = l.1 from rfl, ha' l]
    exact this

theorem card_prod_exists_lem_6 {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (w : α → ℕ) (hS : S.Nonempty) :
    ∃ t ∈ S.image g, ∏ x ∈ S, w x ≤ (∏ x ∈ S with g x = t, w x) ^ (S.image g).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  obtain ⟨t, ht, hmax⟩ := (S.image g).exists_max_image (fun t => ∏ x ∈ S with g x = t, w x) (hS.image g)
  exact ⟨t, ht, Finset.prod_le_pow_card _ _ _ hmax⟩


theorem witt_subspace_eq_lem_632 (core_arithmetic_eq_lem_1192 : IsMvpolyPolyDerivIffPred2) (h_step_hyp_49562 : IsFinrankLogPrimeExistsPred) (hF : IsNormExistsPred60) : IsCoreArithmeticExistsPred42 := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := core_arithmetic_eq_lem_1192 D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.1
  have hN : IsLeast {N | IsMatrixExistsPred156 i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have val_fld_4070 : i.N ≠ 0 := hN.1.1.ne'
  have h_step_hyp_39566 : FiniteDimensional ℚ s.L := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.1
  have h_dvd_hyp_138 : FiniteDimensional ℚ s.L' := s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.2.2.1
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.IsMvpolyPolyCoeffNeZeroPred.2.2
  have h_eq_hyp_2194 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨h_step_hyp_19450, -, h_step_hyp_51410, h_exp_le_hyp_42, -⟩ := s.det_le_lem_16.1.mu
  let ContainsSpecialLinear : Finset CoreArithmeticInjNs2 := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : CoreArithmeticInjNs2, ∃ (v : CoreArithmeticNs226 l) (h x E F hw : IsPolynomialRingsEqPred490 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ ContainsSpecialLinear →
      (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 ∧ MatrixLinearNs1262 s.R (core_arithmetic_le_lem i.val_fld_846) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        ArtinGaloisNs1958 D.L v.toVal (core_arithmetic_le_lem i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ ContainsSpecialLinear
    swap
    · exact ⟨(h_step_hyp_49562 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Finset.mem_filter.1 hl
    have h_log_ne_zero_hyp : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 val_fld_1682)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => witt_subspace_not_of_matrix_prime_lem hN l.2 h h_log_ne_zero_hyp
    obtain ⟨m, j, k, hm, hint, h_step_hyp_38534⟩ := witt_subspace_exists_of_matrix_prime_lem hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (h_eq_hyp_2194 j k)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (h_step_hyp_49562 l).2.2 c (i.N.factorization l - 1) _ (nat_deg_le_of_finrank_lem_2 h_step_hyp_39566 h_dvd_hyp_138 IsPolyCoeffNatDegLePred6 hz) hint h_step_hyp_38534
    rw [map_mul, padic_norm_prime_ne_zero_lem v hm, one_mul, Nat.sub_add_cancel hA] at core_arithmetic_eq_lem_15176
    have hpd := s.pd v.toVal (by have := padic_norm_prime_ne_zero_lem v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := witt_subspace_eq_of_prime_lem_66 v hq.ne'
    have diff_det_eq_of_matrix_lem_6 : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have h_lt_hyp_1986 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have matrix_linear_eq_lem_9940 : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have h_eq_hyp_6070 : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ h_lt_hyp_1986 (not_lt.1 hh) _
      rw [matrix_linear_eq_lem_9940] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 polynomial_rings_mem_of_mvpoly_poly_lem_170
      linarith
    have hP := hC D.L D'.L ℂ (core_arithmetic_le_lem i.𝔱) (core_arithmetic_le_lem i.val_fld_846) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ h_step_hyp_19450 h_step_hyp_51410 h_exp_le_hyp_42 j k h_eq_hyp_6070
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have norm_le_lem_480 : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have matrix_linear_eq_lem_662 : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) h_lt_hyp_1986) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have core_arithmetic_eq_lem_23628 : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [matrix_linear_eq_lem_662, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 norm_le_lem_480
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [matrix_linear_eq_lem_9940, one_mul]
      exact le_of_mul_le_mul_right core_arithmetic_eq_lem_23628 hpos
    obtain ⟨c1, matrix_linear_eq_lem_12938, a0, abelian_heights_le_lem_112, matrixLinearDef_800⟩ := witt_subspace_le_lem_622 l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨diff_det_eq_of_matrix_lem_6, htp, ⟨hcop, a0, ?_, hr0, c1, matrix_linear_eq_lem_12938, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (abelian_heights_le_lem_112.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : CoreArithmeticInjNs2 → IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine prod_le_lem_136 val_fld_4070 hq.ne' ContainsSpecialLinear a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have val_fld_1682 : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, val_fld_4070⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨val_fld_1682, not_le.1 hh⟩)
  rcases ContainsSpecialLinear.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at supp_coeff_le_of_mvpoly_poly_lem_80
    exact supp_coeff_le_of_mvpoly_poly_lem_80.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, h_step_hyp_29824⟩ := card_prod_exists_lem_6 ContainsSpecialLinear ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have diff_det_eq_of_matrix_lem_6 := (hs l₀ hl₀).1
  have hsub : ContainsSpecialLinear.image ty ⊆ ContainsSpecialLinear.image h ×ˢ (ContainsSpecialLinear.image x ×ˢ (ContainsSpecialLinear.image E ×ˢ (ContainsSpecialLinear.image F ×ˢ
      (ContainsSpecialLinear.image hw ×ˢ ContainsSpecialLinear.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have h_eq_hyp_198 : (ContainsSpecialLinear.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image h)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.sum_prop_of_coeff_lem.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_ne_zero_hyp_1302 : (ContainsSpecialLinear.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image x)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨witt_subspace_prop_lem_900 c2 (hs l hl).2.1.ty.sum_prop_of_coeff_lem.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_step_hyp_10708 : (ContainsSpecialLinear.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image hw)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_le_hyp_14146 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using witt_subspace_le_of_submodule_lem_10 s.R)
  have hFE : (ContainsSpecialLinear.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_hyp_14146
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have h_mem_hyp_2840 : (ContainsSpecialLinear.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_hyp_14146
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (ContainsSpecialLinear.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul h_eq_hyp_198 (Nat.mul_le_mul h_ne_zero_hyp_1302 (Nat.mul_le_mul hFE (Nat.mul_le_mul h_mem_hyp_2840
      (Nat.mul_le_mul h_step_hyp_10708 (card_le_lem_644 _)))))
  have hmem : ∀ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l ∈ ContainsSpecialLinear ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at polynomial_rings_mem_of_mvpoly_poly_lem_170
    exact ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170.1, polynomial_rings_mem_of_mvpoly_poly_lem_170.2.2.2.2.1⟩
  let τ : CoreArithmeticNs1994 s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, ContainsSpecialLinear.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨h_log_le_hyp_1098, hh, h_weighted_homog_hyp_4⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902⟩, -⟩ := hs l h_log_le_hyp_1098
      refine ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, ?_⟩
      rw [← hh, ← h_weighted_homog_hyp_4]
      exact val_fld_5902⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear, l.1 ^ a l) ^ (8 * c ^ 2) := supp_coeff_le_of_mvpoly_poly_lem_80
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact h_step_hyp_29824.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))

end PureShimura.CoreArithmeticNs2568
