import Proofs.MvPolynomial.MvpolyMatrixDet

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.aux_sym_7322
open MvPolynomial Finset

def aux_sym_8270 (s : ℕ) : ℕ := (s + 3) ^ 4

theorem aux_le_lem_7285 (s : ℕ) : s ≤ aux_sym_8270 s := le_trans (by omega) (Nat.le_self_pow (by norm_num) (s + 3))

theorem aux_le_lem_7261 (k s : ℕ) : s ≤ aux_sym_8270^[k] s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_le_lem_7285 _)

section AuxNs972
variable {r : ℕ} (c : Fin (r + 1) → ℤ)

def aux_sym_378 : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℤ := fun i => c i • X 0 + Fin.cases 0 (fun j => X j.succ) i

def aux_sym_76 : MvPolynomial (Fin (r + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin r) ℤ) :=
  (finSuccEquiv ℤ r).toAlgHom.comp (aeval (aux_sym_378 c))

theorem aux_eq_lem_11941 (i : Fin (r + 1)) :
    aux_sym_76 c (X i) = Polynomial.C (C (c i)) * Polynomial.X + Polynomial.C (Fin.cases 0 (fun j => X j) i) := by
  have : aux_sym_76 c (X i) = finSuccEquiv ℤ r (aux_sym_378 c i) := by simp [aux_sym_76]
  rw [this, aux_sym_378, map_add, map_zsmul, finSuccEquiv_X_zero]
  congr 1
  · simp
  · induction i using Fin.cases <;> simp [finSuccEquiv_X_succ]

theorem aux_sym_7181 {s L : ℕ} (hc : ∀ i, (c i).natAbs ≤ s + 1) {p : MvPolynomial (Fin (r + 1)) ℤ} (hp : aux_sym_1601 s L p) (k : ℕ) :
    aux_sym_1601 s (L * (s + 2) ^ s) ((aux_sym_76 c p).coeff k) := by
  refine (hp.aeval (g := aux_sym_378 c) (by omega) fun i => ?_).coeff k
  refine (((aux_sym_1601.X 0).smul (c i)).add (L' := 1) ?_).mono le_rfl (by have := hc i; omega)
  induction i using Fin.cases
  · exact aux_sym_1601.aux_sym_256 _ _
  · exact aux_sym_1601.X _

theorem aeval_eval_eq_of_mvpoly_lem_28 {K : Type} [CommRing K] (x : Fin r → K) (t : K) (p : MvPolynomial (Fin (r + 1)) ℤ) :
    ((aux_sym_76 c p).map (aeval x).toRingHom).eval t = aeval (fun i => c i * t + Fin.cases 0 x i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, aux_eq_lem_11941]
    induction i using Fin.cases <;> simp

theorem poly_coeff_le_of_finset_lem_3 {R ι : Type} [CommRing R] (S : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ S, f i).natDegree ≤ ∑ i ∈ S, d i ∧ (∏ i ∈ S, f i).coeff (∑ i ∈ S, d i) = ∏ i ∈ S, (f i).coeff (d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, Polynomial.coeff_mul_add_eq_of_natDegree_le (h a) ih.1, ih.2]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add (h a) ih.1), rfl⟩

theorem poly_coeff_le_lem_9 (m : Fin (r + 1) →₀ ℕ) (a : ℤ) : (aux_sym_76 c (monomial m a)).natDegree ≤ m.degree ∧
    (aux_sym_76 c (monomial m a)).coeff m.degree = C (eval c (monomial m a)) := by
  have h1 : ∀ i, (aux_sym_76 c (X i)).natDegree ≤ 1 := fun i => by rw [aux_eq_lem_11941]; exact Polynomial.natDegree_linear_le
  have h2 : ∀ i, (aux_sym_76 c (X i)).coeff 1 = C (c i) := fun i => by rw [aux_eq_lem_11941]; simp [Polynomial.coeff_C]
  have h := poly_coeff_le_of_finset_lem_3 m.support (fun i => aux_sym_76 c (X i) ^ m i) (fun i => m i * 1)
    fun i => Polynomial.natDegree_pow_le_of_le _ (h1 i)
  simp only [Polynomial.coeff_pow_of_natDegree_le (h1 _), h2] at h
  simp only [mul_one] at h
  have e : aux_sym_76 c (monomial m a) = Polynomial.C (C a) * ∏ i ∈ m.support, aux_sym_76 c (X i) ^ m i := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]; simp
  have aux_sym_7311 : m.degree = ∑ i ∈ m.support, m i := rfl
  rw [e, aux_sym_7311, Polynomial.coeff_C_mul, h.2]
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans h.1, ?_⟩
  simp [eval_monomial, Finsupp.prod]

theorem poly_coeff_le_of_mvpoly_lem_16 {e : ℕ} {p : MvPolynomial (Fin (r + 1)) ℤ} (hp : p.totalDegree ≤ e) :
    (aux_sym_76 c p).natDegree ≤ e ∧ (aux_sym_76 c p).coeff e = C (eval c (homogeneousComponent e p)) := by
  classical
  have hd : ∀ m ∈ p.support, m.degree ≤ e := fun m hm => (le_totalDegree hm).trans hp
  rw [homogeneousComponent_apply, sum_filter]
  constructor
  · rw [p.as_sum, map_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (poly_coeff_le_lem_9 c m _).1.trans (hd m hm)
  · conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [map_sum, map_sum]
    refine sum_congr rfl fun m hm => ?_
    split_ifs with h
    · rw [← h]; exact (poly_coeff_le_lem_9 c m _).2
    · rw [map_zero, map_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((poly_coeff_le_lem_9 c m _).1.trans_lt (lt_of_le_of_ne (hd m hm) h))

end AuxNs972

theorem aux_lem_1144 {r s : ℕ} {p : MvPolynomial (Fin (r + 1)) ℤ} (h0 : p ≠ 0) (hp : p.totalDegree ≤ s) :
    ∃ c : Fin (r + 1) → ℤ, (∀ i, 1 ≤ c i ∧ c i ≤ s + 1) ∧ eval c (homogeneousComponent p.totalDegree p) ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨m, hm, e⟩ := exists_mem_eq_sup p.support (support_nonempty.2 h0) fun m => m.sum fun _ e => e
  have := eq_zero_of_eval_zero_at_prod_finset (homogeneousComponent p.totalDegree p) (fun _ => Icc (1 : ℤ) (s + 1))
    (fun i => by
      have := (degreeOf_le_totalDegree _ i).trans (homogeneousComponent_isHomogeneous p.totalDegree p).totalDegree_le
      simp only [Int.card_Icc]; omega)
    fun x hx => hc x fun i => mem_Icc.1 (hx i)
  have h2 := coeff_homogeneousComponent p.totalDegree p m
  rw [this, if_pos (show m.degree = p.totalDegree from e.symm)] at h2
  exact mem_support_iff.1 hm h2.symm

theorem aux_lem_8004 {σ ι : Type} {d L : ℕ} {𝓔 : Set (MvPolynomial σ ℤ)} (h : ∀ E ∈ 𝓔, aux_sym_1601 d L E) (z : ι → σ → ℂ)
    (hz : ∀ i, ∃ E ∈ 𝓔, aeval (z i) E ≠ 0) (T : Finset ι) :
    ∃ G ∈ Submodule.span ℤ 𝓔, aux_sym_1601 d (T.card ^ 2 * L) G ∧ ∀ i ∈ T, aeval (z i) G ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, aux_sym_1601.aux_sym_256 _ _, by simp⟩
  | insert a T ha ih =>
    obtain ⟨G, hG, hs, hT⟩ := ih
    obtain ⟨E, hE, h_step_4308⟩ := hz a
    obtain ⟨u', hu', hb⟩ := exists_mem_notMem_of_card_lt_card
      (s := (insert a T).image fun i => -aeval (z i) G / aeval (z i) E)
      (t := (range (T.card + 2)).image (Nat.cast : ℕ → ℂ))
      (by rw [card_image_of_injective _ Nat.cast_injective, card_range]
          exact card_image_le.trans_lt (by rw [card_insert_of_notMem ha]; omega))
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hu'
    refine ⟨G + (u : ℤ) • E, Submodule.add_mem _ hG (Submodule.smul_mem _ _ (Submodule.subset_span hE)),
      (hs.add ((h E hE).smul u)).mono le_rfl ?_, fun i hi h0 => ?_⟩
    · rw [card_insert_of_notMem ha, ← add_mul]
      have := mem_range.1 hu
      exact Nat.mul_le_mul_right _ (by simp only [Int.natAbs_natCast]; nlinarith)
    · rw [map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast] at h0
      by_cases aux_sym_8999 : aeval (z i) E = 0
      · rcases mem_insert.1 hi with rfl | hi
        · exact h_step_4308 aux_sym_8999
        · exact hT i hi (by simpa [aux_sym_8999] using h0)
      · exact hb (mem_image.2 ⟨i, hi, by field_simp; linear_combination -h0⟩)

section Res
variable {K : Type} [Field K] (A : Subring K) (𝔞 : Submodule A K)

theorem mul_mem' {a z : K} (ha : a ∈ A) (hz : z ∈ 𝔞) : a * z ∈ 𝔞 := 𝔞.smul_mem ⟨a, ha⟩ hz

theorem eval_mem_of_poly_lem {π t : K} (hπ : π ∈ A) (ht : π * t ∈ A) (p : Polynomial A) {N : ℕ} (hp : p.natDegree ≤ N) :
    π ^ N * (p.map A.subtype).eval t ∈ A := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hp)), mul_sum]
  refine A.sum_mem fun i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have : π ^ (i + k) * ((p.map A.subtype).coeff i * t ^ i) = (p.coeff i : K) * π ^ k * (π * t) ^ i := by
    rw [Polynomial.coeff_map]; simp only [Subring.coe_subtype]; ring
  rw [this]
  exact A.mul_mem (A.mul_mem (p.coeff i).2 (A.pow_mem hπ _)) (A.pow_mem ht _)

theorem aux_lem_20832 {π u t : K} (hπ : π ∈ A) (ht : π * t ∈ A) (hu : u ∈ A) {f g : Polynomial K} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hn : n ≠ 0) (hfA : ∀ i, u * f.coeff i ∈ A)
    (hgA : ∀ i, u * g.coeff i ∈ A) (hft : f.eval t ∈ 𝔞) (hgt : g.eval t ∈ 𝔞) :
    (π * u) ^ (m + n) * f.resultant g m n ∈ 𝔞 := by
  have lift : ∀ f : Polynomial K, (∀ i, u * f.coeff i ∈ A) →
      ∃ f' : Polynomial A, f'.map A.subtype = Polynomial.C u * f ∧ f'.natDegree ≤ f.natDegree := fun f hfA => by
    obtain ⟨f', h1, h2⟩ := Polynomial.exists_natDegree_eq_of_mem_lifts (f := A.subtype) (p := Polynomial.C u * f)
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hfA i⟩, by simp⟩)
    exact ⟨f', h1, h2.trans_le (Polynomial.natDegree_C_mul_le _ _)⟩
  obtain ⟨f', f1, f2⟩ := lift f hfA
  obtain ⟨g', g1, g2⟩ := lift g hgA
  obtain ⟨p, q, hp, hq, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f' g' (f2.trans hf) (g2.trans hg) (.inr hn)
  have e2 := congrArg (fun P => (P.map A.subtype).eval t) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, f1, g1, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at e2
  rw [← Polynomial.resultant_map_map, f1, g1, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_C_mul_right] at e2
  have hp' := eval_mem_of_poly_lem A hπ ht p (N := m + n)
    ((Polynomial.natDegree_le_of_degree_le hp.le).trans (Nat.le_add_left _ _))
  have hq' := eval_mem_of_poly_lem A hπ ht q (N := m + n)
    ((Polynomial.natDegree_le_of_degree_le hq.le).trans (Nat.le_add_right _ _))
  have := 𝔞.add_mem (mul_mem' A 𝔞 (A.mul_mem hp' hu) hft) (mul_mem' A 𝔞 (A.mul_mem hq' hu) hgt)
  convert this using 1
  rw [mul_pow, pow_add u]
  linear_combination -π ^ (m + n) * e2

end Res

theorem aux_sym_5539 {r s e L : ℕ} (he : e ≤ s) {f g : Polynomial (MvPolynomial (Fin r) ℤ)}
    (hL : L ≤ 2 ^ (s + 3) ^ 2) (hf : ∀ k, aux_sym_1601 s L (f.coeff k)) (hg : ∀ k, aux_sym_1601 s L (g.coeff k)) :
    aux_sym_1601 (aux_sym_8270 s) (2 ^ aux_sym_8270 s) (f.resultant g e s) := by
  have := aux_sym_1601.det (A := f.sylvester g e s) (d := s) (L := L) fun i j => by
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
      Fin.addCases_right] <;> split_ifs
    exacts [hg _, aux_sym_1601.aux_sym_256 _ _, hf _, aux_sym_1601.aux_sym_256 _ _]
  rw [Fintype.card_fin] at this
  refine this.mono (by unfold aux_sym_8270; nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 4)]) ?_
  calc (e + s).factorial * L ^ (e + s) ≤ (2 ^ (e + s)) ^ (e + s) * (2 ^ (s + 3) ^ 2) ^ (e + s) :=
        Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
          (Nat.pow_le_pow_left hL _)
    _ ≤ 2 ^ aux_sym_8270 s := by
        rw [← mul_pow, ← pow_add, ← pow_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc (e + s + (s + 3) ^ 2) * (e + s) ≤ (s + s + (s + 3) ^ 2) * (s + s) := by gcongr
          _ ≤ aux_sym_8270 s := by unfold aux_sym_8270; nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 4), Nat.zero_le (s ^ 2)]

theorem aux_sym_216 {K : Type} [Field K] [CharZero K] (A : Subring K) (r : ℕ) : ∀ (s : ℕ) (𝓔 : Set (MvPolynomial (Fin r) ℤ)),
    1 ≤ s → (∀ E ∈ 𝓔, aux_sym_1601 s (2 ^ s) E) → (∀ z : Fin r → ℂ, ∃ E ∈ 𝓔, aeval z E ≠ 0) →
    ∃ (a : ℤ) (D : ℕ), a ≠ 0 ∧ a.natAbs ≤ 2 ^ aux_sym_8270^[2 * r] s ∧ D ≤ aux_sym_8270^[2 * r] s ∧
      ∀ (π : K) (x : Fin r → K) (𝔞 : Submodule A K), π ∈ A → (∀ i, π * x i ∈ A) → (∀ E ∈ 𝓔, aeval x E ∈ 𝔞) →
        π ^ D * a ∈ 𝔞 := by
  induction r with
  | zero =>
    intro s 𝓔 _ h hz
    obtain ⟨E, hE, h0⟩ := hz 0
    have e := eq_C_of_isEmpty E
    have a0 : E.coeff 0 ≠ 0 := fun h' => h0 (by rw [e, h']; simp)
    refine ⟨E.coeff 0, 0, a0, le_trans ?_ (h E hE).2, Nat.zero_le _, fun π x 𝔞 _ _ hx => ?_⟩
    · exact single_le_sum (f := fun m => (E.coeff m).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 a0)
    · have := hx E hE
      rw [e] at this
      simpa using this
  | succ r ih =>
    intro s 𝓔 hs h hz
    obtain ⟨E, hE, h0⟩ := hz 0
    have he : E.totalDegree ≤ s := (h E hE).1
    obtain ⟨c, hc, htop⟩ := aux_lem_1144 (p := E) (by rintro rfl; simp at h0) he
    set e := E.totalDegree
    have hc' : ∀ i, (c i).natAbs ≤ s + 1 := fun i => by have := hc i; omega
    have h_step_47734 : aux_sym_1601 s (s ^ 2 * 2 ^ s) E := (h E hE).mono le_rfl (Nat.le_mul_of_pos_left _ (by positivity))
    have hL : s ^ 2 * 2 ^ s * (s + 2) ^ s ≤ 2 ^ (s + 3) ^ 2 :=
      calc _ ≤ (2 ^ s) ^ 2 * 2 ^ s * (2 ^ (s + 2)) ^ s := by gcongr <;> exact Nat.lt_two_pow_self.le
        _ ≤ _ := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    obtain ⟨a, D, a0, ha, hD, H⟩ := ih (aux_sym_8270 s)
      {R | ∃ G ∈ Submodule.span ℤ 𝓔, aux_sym_1601 s (s ^ 2 * 2 ^ s) G ∧ R = (aux_sym_76 c E).resultant (aux_sym_76 c G) e s}
      (hs.trans (aux_le_lem_7285 s))
      (by rintro _ ⟨G, -, hG, rfl⟩; exact aux_sym_5539 he hL (aux_sym_7181 c hc' h_step_47734) (aux_sym_7181 c hc' hG))
      (fun z => by
        classical
        set f := (aux_sym_76 c E).map (aeval z).toRingHom with hf
        have f1 : f.coeff e ≠ 0 := by
          rw [hf, Polynomial.coeff_map, (poly_coeff_le_of_mvpoly_lem_16 c le_rfl).2]; simpa using htop
        have f2 : f.natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_map_le.trans (poly_coeff_le_of_mvpoly_lem_16 c le_rfl).1) f1
        have aux_sym_1305 : f ≠ 0 := by rintro h'; simp [h'] at f1
        obtain ⟨G, hG, h_step_22058, hT⟩ := aux_lem_8004 h (fun (t : ℂ) i => c i * t + Fin.cases 0 z i) (fun t => hz _)
          f.roots.toFinset
        have hcard : f.roots.toFinset.card ≤ s :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans (f2.le.trans he))
        refine ⟨_, ⟨G, hG, h_step_22058.mono le_rfl (by gcongr), rfl⟩, ?_⟩
        set g := (aux_sym_76 c G).map (aeval z).toRingHom with hg
        have g2 : g.natDegree ≤ s := Polynomial.natDegree_map_le.trans (poly_coeff_le_of_mvpoly_lem_16 c h_step_22058.1).1
        have aux_sym_1175 : IsCoprime f g := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ f g).2 fun t => by
          by_contra hh
          push Not at hh
          simp only [Polynomial.coe_aeval_eq_eval] at hh
          exact hT t (Multiset.mem_toFinset.2 ((Polynomial.mem_roots aux_sym_1305).2 hh.1)) (by rw [← aeval_eval_eq_of_mvpoly_lem_28]; exact hh.2)
        have := Polynomial.resultant_ne_zero f g aux_sym_1175
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le g2
        have aux_sym_7858 := Polynomial.resultant_map_map (aux_sym_76 c E) (aux_sym_76 c G) e s (aeval z).toRingHom
        rw [← hf, ← hg] at aux_sym_7858
        show (aeval z).toRingHom _ ≠ 0
        rw [← aux_sym_7858, hk, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
        exact mul_ne_zero (pow_ne_zero _ f1) (f2 ▸ this))
    set N := (s + 1) * (e + s) with hN
    have aux_sym_6565 : aux_sym_8270^[2 * (r + 1)] s = aux_sym_8270 (aux_sym_8270^[2 * r] (aux_sym_8270 s)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply]
    set k := aux_sym_8270^[2 * r] (aux_sym_8270 s)
    have hk : aux_sym_8270 s ≤ k := aux_le_lem_7261 _ _
    have h_step_35146 : N ≤ k := le_trans (by unfold aux_sym_8270; nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 4)]) hk
    have hsk : s ≤ k := (aux_le_lem_7285 s).trans hk
    have c0 : c 0 ≠ 0 := by have := hc 0; omega
    refine ⟨c 0 ^ (N + D) * a, N + D, mul_ne_zero (pow_ne_zero _ c0) a0, ?_, ?_, fun π x 𝔞 hπ hx aux_sym_6589 => ?_⟩
    · rw [aux_sym_6565, Int.natAbs_mul, Int.natAbs_pow]
      calc _ ≤ (2 ^ s) ^ (N + D) * 2 ^ k := by gcongr; exact (hc' 0).trans Nat.lt_two_pow_self
        _ ≤ _ := by
          rw [← pow_mul, ← pow_add]
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc s * (N + D) + k ≤ k * (k + k) + k := by gcongr
            _ ≤ aux_sym_8270 k := by unfold aux_sym_8270; nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4)]
    · rw [aux_sym_6565]; unfold aux_sym_8270; nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 2)]
    · have h_step_5013 : (c 0 : K) ≠ 0 := by exact_mod_cast c0
      set t := x 0 / c 0 with ht
      set x' : Fin r → K := fun i => x    i.succ - c i.succ * t with hx'
      have hπ' : c 0 * π ∈ A := A.mul_mem (intCast_mem A _) hπ
      have ht' : c 0 * π * t ∈ A := by    convert hx 0 using 1; rw [ht]; field_simp
      have hxA : ∀ i, c 0 * π * x' i ∈ A := fun i => by
        convert A.sub_mem (A.mul_mem (intCast_mem A (c 0)) (hx i.succ)) (A.mul_mem (intCast_mem A (c i.succ)) ht') using 1
        rw [hx']; ring
      have aux_sym_2202 : (fun i => c i * t + Fin.cases 0 x' i) = x := by
        funext i
        induction i using Fin.cases
        · simp only [Fin.cases_zero, ht]; field_simp; ring
        · simp [hx']
      have := H (c 0 * π) x' (𝔞.comap (LinearMap.mulLeft A ((c 0 * π) ^ N))) hπ' hxA (by
        rintro _ ⟨G, hG, h_step_22058, rfl⟩
        have h_step_22868 : aeval x G ∈ 𝔞 := by
          refine Submodule.span_induction (p := fun G _ => aeval x G ∈ 𝔞) aux_sym_6589 (by simp) ?_ ?_ hG
          · intro a b _ _ ha hb; rw [map_add]; exact 𝔞.add_mem ha hb
          · intro a b _ hb; rw [map_zsmul, zsmul_eq_mul]; exact mul_mem' A 𝔞 (intCast_mem A _) hb
        have co : ∀ p, aux_sym_1601 s (s ^ 2 * 2 ^ s) p → ∀ i, (c 0 * π) ^ s * ((aux_sym_76 c p).map (aeval x').toRingHom).coeff i ∈ A :=
          fun p hp i => by
            rw [Polynomial.coeff_map]; exact aeval_mem_lem_14 A hπ' hxA (aux_sym_7181 c hc' hp i).1
        have := aux_lem_20832 A 𝔞 hπ' ht' (A.pow_mem hπ' s) (m := e) (n := s)
          (Polynomial.natDegree_map_le.trans (poly_coeff_le_of_mvpoly_lem_16 c le_rfl).1)
          (Polynomial.natDegree_map_le.trans (poly_coeff_le_of_mvpoly_lem_16 c h_step_22058.1).1) (by omega) (co E h_step_47734) (co G h_step_22058)
          (by rw [aeval_eval_eq_of_mvpoly_lem_28, aux_sym_2202]; exact aux_sym_6589 E hE) (by rw [aeval_eval_eq_of_mvpoly_lem_28, aux_sym_2202]; exact h_step_22868)
        rw [Polynomial.resultant_map_map, ← pow_succ', ← pow_mul] at this
        exact this)
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
      convert this using 1
      push_cast; ring

def aux_sym_2926 (r s : ℕ) : ℕ := aux_sym_8270^[2 * (r + 1)] (s + 1) + 1

theorem aux_sym_6307 {σ : Type} [Fintype σ] (s : ℕ) (𝓔 : Set (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ)
    (h : ∀ E ∈ 𝓔, aux_sym_1601 s (2 ^ s) E) (hf : aux_sym_1601 s (2 ^ s) f)
    (hz : ∀ z : σ → ℂ, (∀ E ∈ 𝓔, aeval z E = 0) → aeval z f = 0) :
    ∃ a : ℤ, a ≠ 0 ∧ a.natAbs ≤ 2 ^ aux_sym_2926 (Fintype.card σ) s ∧
      ∀ (x : σ → ℤ) (q : ℤ), (∀ E ∈ 𝓔, q ∣ aeval x E) → q ∣ a * aeval x f ^ aux_sym_2926 (Fintype.card σ) s := by
  classical
  let e := Fintype.equivFin σ
  let ρ : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial (Fin (Fintype.card σ + 1)) ℤ := aeval fun i => X (e i).succ
  have hρ : ∀ p, aux_sym_1601 s (2 ^ s) p → aux_sym_1601 s (2 ^ s) (ρ p) := fun p hp =>
    (hp.aeval (M := 1) le_rfl fun i => aux_sym_1601.X (e i).succ).mono le_rfl (by simp)
  have ev : ∀ {K : Type} [CommRing K] (y : Fin (Fintype.card σ + 1) → K) (p),
      aeval y (ρ p) = aeval (fun i => y (e i).succ) p := fun y p => by
    rw [← AlgHom.comp_apply, comp_aeval]; simp
  obtain ⟨a, D, a0, ha, hD, H⟩ := aux_sym_216 (Int.castRingHom ℚ).range _ (s + 1) (insert (1 - X 0 * ρ f) (ρ '' 𝓔)) (by omega)
    (by
      rintro _ (rfl | ⟨E, hE, rfl⟩)
      · refine ((aux_sym_1601.aux_sym_62.mono (Nat.zero_le _) le_rfl).aux_sym_60 ((aux_sym_1601.X 0).mul (hρ f hf))).mono (by omega) ?_
        have := Nat.one_le_two_pow (n := s)
        rw [pow_succ]; omega
      · exact (hρ E (h E hE)).mono (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun y => by
      by_contra hh
      push Not at hh
      have h1 := hh _ (Set.mem_insert _ _)
      rw [map_sub, map_mul, ev, hz _ fun E hE => by rw [← ev]; exact hh _ (Set.mem_insert_of_mem _ ⟨E, hE, rfl⟩)] at h1
      simp at h1)
  refine ⟨a, a0, ha.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)), fun x q hx => ?_⟩
  by_cases aux_sym_1305 : aeval x f = 0
  · simp [aux_sym_1305, aux_sym_2926]
  have cast : ∀ p : MvPolynomial σ ℤ, aeval (fun i => (x i : ℚ)) p = ((aeval x p : ℤ) : ℚ) := fun p =>
    aeval_algebraMap_apply ℚ x p
  have h_step_9921 : ((aeval x f : ℤ) : ℚ) ≠ 0 := by exact_mod_cast aux_sym_1305
  have := H (aeval x f : ℤ) (Fin.cases ((aeval x f : ℤ) : ℚ)⁻¹ fun j => x (e.symm j)) (Submodule.span _ {(q : ℚ)})
    (intCast_mem _ _)
    (fun i => by
      induction i using Fin.cases
      · simp only [Fin.cases_zero, mul_inv_cancel₀ h_step_9921]; exact one_mem _
      · exact mul_mem (intCast_mem _ _) (intCast_mem _ _))
    (by
      rintro _ (rfl | ⟨E, hE, rfl⟩)
      · rw [map_sub, map_mul, ev]
        simp only [Fin.cases_succ, Equiv.symm_apply_apply, cast, aeval_X, Fin.cases_zero, inv_mul_cancel₀ h_step_9921, map_one,
          sub_self, Submodule.zero_mem]
      · obtain ⟨b, hb⟩ := hx E hE
        rw [ev]
        simp only [Fin.cases_succ, Equiv.symm_apply_apply, cast, hb]
        exact Submodule.mem_span_singleton.2 ⟨⟨b, intCast_mem _ _⟩, by simp [Subring.smul_def, mul_comm]⟩)
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := Submodule.mem_span_singleton.1 this
  have hb' : b * q = aeval x f ^ D * a := by
    simp only [Subring.smul_def, smul_eq_mul, eq_intCast] at hb
    exact_mod_cast hb
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hD.trans (Nat.le_succ _) : D ≤ aux_sym_2926 (Fintype.card σ) s)
  exact ⟨b * aeval x f ^ j, by rw [hj, pow_add]; linear_combination -aeval x f ^ j * hb'⟩

end aux_sym_3620.aux_sym_7322
