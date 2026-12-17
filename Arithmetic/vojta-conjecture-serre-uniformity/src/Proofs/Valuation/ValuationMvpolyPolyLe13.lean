module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly3

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace AuxNs3512.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem aux_sym_4613 {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem aux_sym_5023 {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem aux_lem_18091 {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (aux_sym_4613 (natCast_mem O n)) (by
    have := aux_sym_4613 h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem aux_sym_112 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨aux_lem_18091 (n := 2) (by simp) (complex_mem_lem_6 h).1, aux_lem_18091 (n := 3) (by simp) (complex_mem_lem_6 h).2.1,
    aux_lem_18091 (Fact.out : p.Prime).ne_zero (complex_mem_lem_6 h).2.2⟩
theorem aux_mem_lem_611 {P : aux_sym_2504} (c : P.c₄ ∈ O) : P.c₆ ∈ O := aux_sym_1474 (n := 2) (by simp) (by
  rw [← aux_eq_lem_540, aux_sym_3718]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem mem_of_zmod_complex_lem_2 (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : aux_sym_10519 τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : aux_sym_6141 p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := aux_eq_lem_2406 τ
  have c := aux_sym_1474 (n := 3) (by simp) (aux_sym_3718 P ▸ c)
  rw [aux_eq_lem_5414]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (aux_mem_lem_611 c)) (aux_sym_4521 h c ha)
theorem aux_sym_9543 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, aux_sym_112 h, mul_one]

theorem le_of_det_prime_lem (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : aux_sym_2504} (aux_sym_10046 : O.valuation P.c₄ = 1)
    (aux_sym_6327 : O.valuation P.c₆ = 1) {τ : ℍ} (hj : aux_sym_10519 τ ∈ O) {N : matrixZmodDef_42 p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (aux_sym_6141 p (N *ᵥ a) τ - aux_sym_6141 p a P.τ ^ l) ≤ ε) :
    O.valuation (aux_sym_10519 τ - aux_sym_10519 P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (aux_sym_4613 c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have aux_sym_4410 : aux_sym_10519 P.τ ∈ O := aux_sym_3718 P ▸ pow_mem (aux_sym_5023 aux_sym_10046.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, mem_of_zmod_complex_lem_2 h hj (nz ha)⟩ = f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), aux_sym_3505 p (f ⟨_, aux_sym_4410⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h1⟩)
      (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h2⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h3⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h4⟩) ∧ aux_sym_3505 p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h1⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h2⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h3⟩) (f ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨aux_sym_3505.map f (Subtype.ext (aux_sym_1168 _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := aux_sym_1168 τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact aux_sym_3505.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (aux_eq_lem_11082 r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := of_zmod_complex_lem_5 h (aux_sym_5023 aux_sym_10046.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (aux_sym_4613 (sub_mem (aux_sym_4521 h (aux_sym_5023 aux_sym_10046.le) (n 1 (by simp))) (aux_sym_4521 h (aux_sym_5023 aux_sym_10046.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, mem_of_zmod_complex_lem_2 h aux_sym_4410 (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, aux_sym_4410⟩ * (⟨_, aux_sym_4410⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (aux_sym_6141 p _ _ - aux_sym_6141 p _ _) * (aux_sym_10519 _ * (aux_sym_10519 _ - 1728))) = 1
    rw [aux_eq_lem_540, aux_sym_3718, aux_eq_lem_5414, aux_eq_lem_5414, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, aux_sym_112 h, aux_sym_10046, aux_sym_6327, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem aux_lem_8155 {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem aux_sym_288 {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (aux_sym_3389 : b ≠ 0) (ha : a ^ 3 = aux_sym_10519 τ) (hb : b ^ 2 = aux_sym_10519 τ - 1728) :
    ∃ Q : aux_sym_2504, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := aux_eq_lem_2406 τ
  rw [aux_eq_lem_540] at hb
  rw [aux_sym_3718] at ha
  have u := aux_sym_8046 P
  have aux_sym_755 : complexDef_157 P.τ = P.c₄ * P.u ^ 2 := by simp only [aux_sym_2504.c₄]; field_simp
  have aux_sym_8197 : complexDef_214 P.τ = P.c₆ * P.u ^ 3 := by simp only [aux_sym_2504.c₆]; field_simp
  have aux_sym_9071 : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have aux_sym_6223 : P.c₆ ≠ 0 := fun z => aux_sym_3389 (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.aux_sym_8326]; field_simp; grind
  · rw [aux_sym_2504.c₄, aux_sym_755]; field_simp; grind
  · rw [aux_sym_2504.c₆, aux_sym_8197]; field_simp; grind

theorem aux_eq_lem_8569 {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem aux_lem_16449 {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem aux_lem_3037 (h : (6 * p : ℂ)⁻¹ ∈ O) {P : aux_sym_2504} (aux_sym_10046 : O.valuation P.c₄ = 1) (aux_sym_6327 : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (aux_sym_10519 τ - aux_sym_10519 P.τ) < 1) : ∃ Q : aux_sym_2504, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (aux_sym_10519 τ - aux_sym_10519 P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (aux_sym_10519 τ - aux_sym_10519 P.τ) := by
  obtain ⟨a, ha, aux_sym_2268⟩ := aux_lem_8155 (n := 3) (by simp) (aux_sym_3718 P ▸ hj)
  obtain ⟨b, hb, nb⟩ := aux_lem_8155 (O := O) (n := 2) (c := P.c₆) (t := aux_sym_10519 τ - 1728) (by simp) (by
    rwa [← aux_eq_lem_540, sub_sub_sub_cancel_right])
  have aux_sym_692 := aux_eq_lem_8569 aux_sym_10046 aux_sym_2268
  have ub := aux_eq_lem_8569 aux_sym_6327 nb
  obtain ⟨Q, e, rfl, rfl⟩ := aux_sym_288 (fun z => by simp [z] at aux_sym_692) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, aux_sym_3718, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      aux_eq_lem_8569 (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, aux_sym_112 h, aux_sym_10046, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_692.le aux_sym_10046.le) aux_sym_10046.le)).trans_lt aux_sym_2268
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : aux_sym_10519 τ - aux_sym_10519 P.τ = _), ← hb, aux_eq_lem_540, sq_sub_sq, map_mul,
      aux_eq_lem_8569 (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, aux_sym_112 h, aux_sym_6327, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem aux_decl_367 (Φ : AuxNs3026) (hl : l.Prime) (aux_sym_10106 : ¬l ∣ 6 * p) (aux_sym_2124 : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : aux_sym_2504} (aux_sym_10046 : O.valuation P.c₄ = 1) (aux_sym_6327 : O.valuation P.c₆ = 1) (h_step_254 : O.valuation P'.c₄ = 1)
    (h_step_5904 : O.valuation P'.c₆ = 1) {M : matrixZmodDef_42 p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (aux_sym_6141 p (M *ᵥ a) P'.τ - aux_sym_6141 p a P.τ ^ l) < 1)
    (hj : O.valuation (aux_sym_10519 P'.τ - aux_sym_10519 P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (aux_sym_10519 (aux_sym_10341 l B P.τ) - aux_sym_10519 P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (aux_sym_10519 (aux_sym_10341 l B P.τ) - aux_sym_10519 P'.τ) < 1 ∧ ∃ (Q : aux_sym_2504) (X : aux_sym_10380), aux_sym_9908 X P.τ Q.τ ∧
        X.det = l ∧ aux_sym_27 p X = M ∧ aux_sym_10519 Q.τ = aux_sym_10519 (aux_sym_10341 l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (aux_sym_10519 Q.τ - aux_sym_10519 P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (aux_sym_10519 Q.τ - aux_sym_10519 P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ aux_sym_6141 p a Q.τ = aux_sym_6141 p b (aux_sym_10341 l B P.τ) := by
  have aux_sym_4410 : aux_sym_10519 P.τ ∈ O := aux_sym_3718 P ▸ pow_mem (aux_sym_5023 aux_sym_10046.le) 3
  have aux_sym_7933 : (l : ZMod p) ≠ 0 := fun z => aux_sym_10106 (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have h_step_10505 : ∀ B, (aux_sym_27 p (aux_sym_9933 l B)).det = l := fun B => by rw [H.aux_sym_615, (det_eq_of_option_lem hl.pos B P.τ).2]; simp
  have nz : ∀ {N : matrixZmodDef_42 p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ aux_sym_7933) z)
  have h_step_27093 := mem_of_prime_lem_48 Φ hl aux_sym_4410
  obtain ⟨u, hu, g⟩ := aux_sym_7162 (O := O) (fun B a => aux_sym_6141 p a P.τ ^ l - aux_sym_6141 p (aux_sym_27 p (aux_sym_9933 l B) *ᵥ a) (aux_sym_10341 l B P.τ))
    (univ.filter (· ≠ 0))
  have k := aux_sym_4613 (mvpoly_eval_mem_of_zmod_lem hl aux_sym_10106 (aux_sym_5023 aux_sym_10046.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * aux_sym_6141 p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (mem_of_zmod_complex_lem_2 h aux_sym_4410 (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (aux_sym_6141 p a P.τ ^ l - aux_sym_6141 p (aux_sym_27 p (aux_sym_9933 l B) *ᵥ a) (aux_sym_10341 l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, mvpolyMatrixZmodDef_4, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, aux_sym_6141, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (aux_sym_6141 p (aux_sym_27 p (aux_sym_9933 l B) *ᵥ a) (aux_sym_10341 l B P.τ) - aux_sym_6141 p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (aux_sym_10519 (aux_sym_10341 l B P.τ) - aux_sym_10519 P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (aux_sym_10519 P.τ ^ l)]
    exact Valuation.map_sub_le _ (le_of_det_prime_lem hl h aux_sym_10046 aux_sym_6327 (h_step_27093 B) (h_step_10505 B ▸ aux_sym_7933) (max_lt b aux_sym_2124) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt aux_sym_2124⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) aux_sym_2124)
  have aux_sym_6253 : IsUnit (aux_sym_27 p (aux_sym_9933 l B)).det := (h_step_10505 B ▸ aux_sym_7933).isUnit
  obtain ⟨γ, hγ⟩ := AuxNs345.zmod_eq_of_det_lem (Fact.out : p.Prime).pos (M := M * (aux_sym_27 p (aux_sym_9933 l B))⁻¹) (by
    rw [det_mul, hM, ← h_step_10505 B, ← det_mul, mul_nonsing_inv _ aux_sym_6253, det_one])
  have aux_sym_8077 : aux_sym_27 p γ.1 * aux_sym_27 p (aux_sym_9933 l B) = M := by rw [aux_sym_27, hγ, nonsing_inv_mul_cancel_right _ _ aux_sym_6253]
  have aux_sym_7117 := ((aux_lem_26786.1.2 (aux_sym_10341 l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, aux_sym_9620, aux_sym_3922⟩ := aux_lem_3037 h h_step_254 h_step_5904 (aux_sym_7117 ▸ t1)
  refine ⟨t1, Q, γ.1 * aux_sym_9933 l B, e ▸ H.aux_lem_18088 (H.aux_lem_30797 γ _) (det_eq_of_option_lem hl.pos B _).1,
    by rw [det_mul, γ.2, (det_eq_of_option_lem hl.pos B P.τ).2, one_mul], (H.aux_sym_6601 _ _ _).trans aux_sym_8077, e ▸ aux_sym_7117, e ▸ aux_sym_9620, e ▸ aux_sym_3922,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ aux_sym_7933).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : aux_sym_6141 p (M *ᵥ a) Q.τ = aux_sym_6141 p (aux_sym_27 p (aux_sym_9933 l B) *ᵥ a) (aux_sym_10341 l B P.τ) := by
    rw [aux_sym_6141, aux_sym_6141, e, ← aux_sym_8077, ← mulVec_mulVec, aux_lem_16417.2.1]
  refine ⟨?_, _, nz (h_step_10505 B) a0, ex⟩
  rw [aux_sym_7117] at aux_sym_9620 aux_sym_3922
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := aux_eq_lem_8569 h_step_254 (aux_sym_9620 ▸ t1)
  have h_step_16111 := aux_eq_lem_8569 h_step_5904 (aux_sym_3922 ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, aux_sym_9543 h, one_mul]
    exact (mul_le_of_le_one_left' (aux_sym_4613 (aux_sym_4521 h (aux_sym_5023 h_step_254.le) ha))).trans_lt (aux_lem_16449 u4.le h_step_5904.le (aux_sym_9620 ▸ t1) (aux_sym_3922 ▸ t1)))
  rw [← ex, aux_eq_lem_5414 Q, aux_eq_lem_5414 P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, aux_sym_9543 h, u4, h_step_16111, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end AuxNs3512.I
