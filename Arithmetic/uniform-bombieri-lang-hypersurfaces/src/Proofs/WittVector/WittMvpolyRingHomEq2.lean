import Proofs.WittVector.WittPrimeFinsetEqZero

noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section aux_sym_2811

theorem eq_of_witt_lem_16 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : aux_sym_3628 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : AuxStruct4 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : aux_sym_384 (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem aux_lem_29088 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} (z : aux_sym_3628 p ι' K)
    (R : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) (P : AuxStruct4 K dep) :
    ev K h_step_5712 z (ev K dep R P) = ev K dep (aux_sym_3628.map (ev K h_step_5712 z).toRingHom R) P := by
  change (ev K h_step_5712 z).comp (aeval fun v : aux_sym_384 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, aux_sym_3628.map, WittVector.map_coeff]
  rfl

end aux_sym_2811

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

def auxDef_2949 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K) : aux_sym_3628 p (auxDef_1121 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ aux_sym_6459 n k τ v) * x v

theorem coeff_eq_lem_47 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K) (v : auxDef_1121 ι φ s) (j : ℕ) :
    (auxDef_2949 n k τ c x v).coeff j = c⁻¹ ^ (aux_sym_6459 n k τ v * p ^ j) * (x v).coeff j := by
  rw [auxDef_2949, aux_sym_6310.witt_coeff_eq_lem_31, ← pow_mul]

theorem aux_lem_23930 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K)
    (b : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (r : K) :
    ev K (fun _ : auxDef_1121 ι φ s => n) (auxDef_2949 n k τ c x) (monomial b r) =
      c⁻¹ ^ aux_sym_6278 p n k τ b * ev K (fun _ : auxDef_1121 ι φ s => n) x (monomial b r) := by
  simp only [ev, aeval_monomial, coeff_eq_lem_47, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (aux_sym_6459 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c⁻¹ ^ aux_sym_6278 p n k τ b := by
    simp only [aux_sym_6278, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

theorem finsupp_eq_lem_17 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n)) (m : ℕ) :
    aux_sym_6278 p n k τ (a + Finsupp.single (aux_decl_148 n hn) m) = aux_sym_6278 p n k τ a + m := by
  rw [aux_sym_6278, aux_sym_6278, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp [aux_decl_148, aux_sym_6459, aux_sym_6521]

theorem aux_lem_3129 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (c : K) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K)
    (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) (hF : ∀ a ∈ F.support, aux_sym_6278 p n k τ a ≤ N) :
    ev K (fun _ : auxDef_1121 ι φ s => n) (auxDef_2949 n k τ c x) (aux_sym_10033 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K (fun _ : auxDef_1121 ι φ s => n) x (aux_sym_10033 p K n k hn τ N F) := by
  simp only [aux_sym_10033, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aux_lem_23930, finsupp_eq_lem_17, Nat.add_sub_cancel' (hF a ha)]

theorem eq_of_coeff_lem_2 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K)
    (hx : (x aux_sym_6521).coeff 0 = 1) (F : AuxStruct4 K (fun _ : auxDef_1121 ι φ s => n)) :
    ev K (fun _ : auxDef_1121 ι φ s => n) x (aux_sym_10033 p K n k hn τ N F) = ev K (fun _ : auxDef_1121 ι φ s => n) x F := by
  conv_rhs => rw [F.as_sum]
  simp only [aux_sym_10033, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial (a + Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) (F.coeff a) =
      monomial a (F.coeff a) * monomial (Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) 1 by
    rw [monomial_mul, mul_one], map_mul]
  have h1 : ev K (fun _ : auxDef_1121 ι φ s => n) x (monomial (Finsupp.single (aux_decl_148 n hn) (N - aux_sym_6278 p n k τ a)) (1 : K)) = 1 := by
    simp only [ev, aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    show ((x aux_sym_6521).coeff 0) ^ (N - aux_sym_6278 p n k τ a) = 1
    rw [hx, one_pow]
  rw [h1, mul_one]

theorem witt_eq_zero_of_coeff_lem [CharP K p] {n : ℕ} (x : aux_sym_3628 p (auxDef_1121 ι φ s) K) (hx : (x aux_sym_6521).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : auxDef_1121 ι φ s => n) x).toRingHom
        (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x aux_sym_6521) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : auxDef_1121 ι φ s => n) x).toRingHom
        (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x aux_sym_6521).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : auxDef_1121 ι φ s => n) x).toRingHom (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [wittDef_24, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittDef_24, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [wittDef_24, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, witt_eq_zero_lem]

theorem witt_eq_of_coeff_lem_8 [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : aux_sym_3628 p (auxDef_1121 ι φ s) K)
    (hx : (x aux_sym_6521).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : auxDef_1121 ι φ s => n) x).toRingHom
        (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) * aux_sym_9925 (ι := ι) (φ := φ) (s := s) p K n (aux_sym_10288 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x aux_sym_6521) ^ aux_sym_10288 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := witt_eq_zero_of_coeff_lem (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((aux_sym_10288 n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : auxDef_1121 ι φ s => n) x).toRingHom
        (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [aux_sym_9925, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact finset_sum_eq_lem_97 hmn _

end scale

section transfer
variable {ι φ : Type} {s : ℕ}

theorem aux_le_lem_9888 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (E : ℕ) (a : aux_sym_87 (fun _ : auxDef_1121 ι φ s => n))
    (h : aux_sym_377 p (aux_sym_2376 n k τ) a ≤ E) : aux_sym_6278 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : auxDef_1121 ι φ s, aux_sym_2376 n k τ t = (aux_sym_6459 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [aux_sym_2376, aux_sym_6459]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (aux_sym_6278 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * aux_sym_377 p (aux_sym_2376 (m + 1) k τ) a := by
    simp only [aux_sym_6278, aux_sym_377, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, aux_sym_3308]
    field_simp
    ring
  have h' : (aux_sym_6278 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : aux_sym_6278 p (m + 1) k τ a ≤ p ^ m * E)


theorem aux_sym_5082 : mvpolyPrimeDef_27 := by
  intro ι φ _ _ n s k hn J z u τ q p _ _ E P hP z' hrep aux_sym_6647
  have ht : (q : ℤ) ^ aux_sym_6111 n k q J * z' aux_sym_6521 ≡ 1 [ZMOD (p : ℤ) ^ n] := hrep aux_sym_6521
  have hl : ∀ l, (q : ℤ) ^ (aux_sym_6111 n k q J * aux_sym_10288 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
    fun l => hrep (Sum.inl l)
  set c : aux_sym_1256.aux_sym_7932 p := ((z' aux_sym_6521 : ℤ) : aux_sym_1256.aux_sym_7932 p) with h_step_47321
  have hc : c ≠ 0 := by
    intro h0
    have hpz : (p : ℤ) ∣ z' aux_sym_6521 := (CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p _).mp h0
    have h1 : (p : ℤ) ∣ 1 - (q : ℤ) ^ aux_sym_6111 n k q J * z' aux_sym_6521 :=
      (dvd_pow_self (p : ℤ) hn.ne').trans (Int.modEq_iff_dvd.mp ht)
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_add h1 (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ aux_sym_6111 n k q J))
      simpa using this
    have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h3)
  set x : aux_sym_3628 p (auxDef_1121 ι φ s) (aux_sym_1256.aux_sym_7932 p) := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z' with h_step_5469
  have hx0 : (x aux_sym_6521).coeff 0 = c := by
    have h := map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) (z' aux_sym_6521)
    simp only [h_step_5469, wittDef_21, h_step_47321]
    exact h
  set x' := auxDef_2949 n k τ c x with h_step_35762
  have hx' : (x' aux_sym_6521).coeff 0 = 1 := by
    rw [h_step_35762, coeff_eq_lem_47, hx0]
    simp [aux_sym_6459, aux_sym_6521, hc]
  have hF : ∀ a ∈ (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P).support, aux_sym_6278 p n k τ a ≤ p ^ (n - 1) * E :=
    fun a ha => aux_le_lem_9888 hn k τ E a (((Finsupp.mem_supported (aux_sym_1256.aux_sym_7932 p) _).mp hP) ha)
  have hF0 : ev (aux_sym_1256.aux_sym_7932 p) _ x' (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P) = 0 := by
    rw [← eq_of_coeff_lem_2 hn k τ (p ^ (n - 1) * E) x' hx', h_step_35762, aux_lem_3129 hn k τ _ c x _ hF]
    have h0 : ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * E)
        (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 := aux_sym_6647
    rw [h0, mul_zero]
  rw [show ev (aux_sym_1256.aux_sym_7932 p) _ x' (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) _ x').toRingHom
        (fun l => aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl l) *
          aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l))) P from aux_lem_29088 x' _ P] at hF0
  rw [eq_of_witt_lem_16 (w := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := witt_eq_of_coeff_lem_8 k τ x' hx' l
  have aux_sym_3024 : z' (Sum.inl l) ≡ z l * z' aux_sym_6521 ^ aux_sym_10288 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 := (hl l).symm.mul_right (z' aux_sym_6521 ^ aux_sym_10288 n k τ l)
    have h2 := (ht.pow (aux_sym_10288 n k τ l)).mul_left (z' (Sum.inl l))
    rw [show (q : ℤ) ^ (aux_sym_6111 n k q J * aux_sym_10288 n k τ l) * z' (Sum.inl l) * z' aux_sym_6521 ^ aux_sym_10288 n k τ l =
      z' (Sum.inl l) * ((q : ℤ) ^ aux_sym_6111 n k q J * z' aux_sym_6521) ^ aux_sym_10288 n k τ l by rw [pow_mul]; ring] at h1
    rw [one_pow, mul_one] at h2
    exact h2.symm.trans h1.symm
  have hcong : WittVector.truncate n ((z' (Sum.inl l) : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) =
      WittVector.truncate n ((z l : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) *
        WittVector.truncate n ((z' aux_sym_6521 : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ aux_sym_10288 n k τ l := by
    rw [witt_eq_lem_3 n aux_sym_3024]
    push_cast
    rw [map_mul, map_pow]
  have hxl : WittVector.truncate n (x' (Sum.inl l)) = WittVector.truncate n ((z l : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) *
      WittVector.truncate n (x' aux_sym_6521) ^ aux_sym_10288 n k τ l := by
    have e1 : x' (Sum.inl l) = WittVector.teichmuller p c⁻¹ ^ aux_sym_10288 n k τ l *
        ((z' (Sum.inl l) : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ aux_sym_10288 n k τ l) * ((z' (Sum.inl l) : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) = _
      rw [map_pow]
    have e2 : x' aux_sym_6521 = WittVector.teichmuller p c⁻¹ * ((z' aux_sym_6521 : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
      show WittVector.teichmuller p (c⁻¹ ^ 1) * ((z' aux_sym_6521 : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)) = _
      rw [pow_one]
    rw [e1, e2, map_mul, map_mul, map_pow, hcong]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end transfer

end aux_sym_5167.E.AuxNs5223
