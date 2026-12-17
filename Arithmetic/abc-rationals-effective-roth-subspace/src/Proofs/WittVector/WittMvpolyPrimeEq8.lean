import Proofs.WittVector.WittMvpolySubmodule93
import Proofs.WittVector.WittPrimeFinsetEqZero2
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι φ : Type} {s : ℕ}

section aux_sym_2811

variable {p : ℕ} [Fact p.Prime]

private theorem eq_of_witt_lem_16 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : aux_sym_3628 p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : AuxStruct4 K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem aux_lem_29088 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {h_step_5712 : ι' → ℕ}
    (z : aux_sym_3628 p ι' K) (R : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) (P : AuxStruct4 K dep) :
    ev K h_step_5712 z (ev K dep R P) = ev K dep (aux_sym_3628.map (ev K h_step_5712 z).toRingHom R) P := by
  change (ev K h_step_5712 z).comp (aeval fun v : aux_sym_384 dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, aux_sym_3628.map, WittVector.map_coeff]
  rfl

end aux_sym_2811

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def auxDef_12585 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : aux_sym_3628 p (auxDef_6520 ι φ s) K) :
    aux_sym_3628 p (auxDef_6520 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ aux_sym_10334 n k τ v) * x v

private theorem coeff_eq_lem_135 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : aux_sym_3628 p (auxDef_6520 ι φ s) K)
    (v : auxDef_6520 ι φ s) (j : ℕ) :
    (auxDef_12585 n k τ c x v).coeff j = c⁻¹ ^ (aux_sym_10334 n k τ v * p ^ j) * (x v).coeff j := by
  rw [auxDef_12585, aux_sym_6310.witt_coeff_eq_lem_31, ← pow_mul]

private theorem aux_lem_21939 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : aux_sym_3628 p (auxDef_6520 ι φ s) K) (b : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n)) (r : K) :
    ev K _ (auxDef_12585 n k τ c x) (monomial b r) =
      c⁻¹ ^ auxDef_3497 p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, coeff_eq_lem_135, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (aux_sym_10334 n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ auxDef_3497 p n k τ b := by
    simp only [auxDef_3497, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem aux_lem_26074 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : aux_sym_3628 p (auxDef_6520 ι φ s) K) (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n))
    (hF : ∀ a ∈ F.support, auxDef_3497 p n k τ a ≤ N) :
    ev K _ (auxDef_12585 n k τ c x) (coeffFinsuppSumDef p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (coeffFinsuppSumDef p K n k hn τ N F) := by
  rw [coeffFinsuppSumDef, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : auxDef_3497 p n k τ (a + Finsupp.single (auxDef_10509 n hn) (N -
      auxDef_3497 p n k τ a)) = N := by
    rw [auxDef_3497, map_add, ← auxDef_3497, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [aux_lem_21939, hw]

omit [Fact p.Prime] in
private theorem eq_of_coeff_lem_14 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : aux_sym_3628 p (auxDef_6520 ι φ s) K) (hx : (x auxDef_3010).coeff 0 = 1)
    (F : AuxStruct4 K (fun _ : auxDef_6520 ι φ s => n)) :
    ev K _ x (coeffFinsuppSumDef p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [coeffFinsuppSumDef, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x auxDef_3010).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section aux_decl_826

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_eq_zero_of_coeff_lem_3 {n : ℕ} (x : aux_sym_3628 p (auxDef_6520 ι φ s) K)
    (hx : (x auxDef_3010).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x auxDef_3010) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x auxDef_3010).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [wittDef_9, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittDef_9, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [wittDef_9, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, witt_eq_zero_lem]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem witt_eq_of_coeff_lem_11 {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : aux_sym_3628 p (auxDef_6520 ι φ s) K) (hx : (x auxDef_3010).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) K (Sum.inl l) *
          wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p K n (aux_sym_5226 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x auxDef_3010) ^ aux_sym_5226 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := witt_eq_zero_of_coeff_lem_3 (n := n) x hx
  refine ⟨_, ?_, h1 ▸ finset_sum_eq_lem_97 hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [wittFinsetSumDef, map_sum, map_mul, map_intCast, map_pow]

end aux_decl_826

private theorem le_of_prime_lem_58 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : aux_sym_87 (fun _ : auxDef_6520 ι φ s => n))
    (h : aux_sym_377 p (aux_sym_7156 n k τ) a ≤ E) : auxDef_3497 p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (auxDef_3497 p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * aux_sym_377 p (aux_sym_7156 n k τ) a := by
    simp only [auxDef_3497, aux_sym_377, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [aux_sym_7156, aux_sym_10334, aux_sym_3308]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem eq_zero_of_mvpoly_prime_lem {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)}
    (hP : aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_7156 (s := s) n k τ) E)
    {z' : auxDef_6520 ι φ s → ℤ}
    (hz' : auxDef_1642 q ((p : ℤ) ^ n) (mvpolyEvalDef_49 n k q J z u) (mvpolyDef_246 n k q J τ z u) z')
    (h0 : ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z')
      (auxDef_6793 (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ E (aux_sym_9237 (s := s) p
        (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P = 0 := by
  set K := aux_sym_1256.aux_sym_7932 p
  set I := aux_sym_454 n k q J
  have ht : (q : ℤ) ^ I * z' auxDef_3010 ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' auxDef_3010
  set c : K := (z' auxDef_3010 : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := wittDef_21 p K z'
  set x' := auxDef_12585 n k τ c x
  have hx' : (x' auxDef_3010).coeff 0 = 1 := by
    have hx0 : (x auxDef_3010).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' auxDef_3010)
    rw [coeff_eq_lem_135, hx0]
    simp [aux_sym_10334, auxDef_3010, hc]
  have hF0 : ev K _ x' (aux_sym_9237 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← eq_of_coeff_lem_14 hn k τ (p ^ (n - 1) * E) x' hx',
      aux_lem_26074 hn k τ _ c x (aux_sym_9237 p K n k τ P) fun a ha =>
        le_of_prime_lem_58 hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [aux_sym_9237, aux_lem_29088, eq_of_witt_lem_16 (w := wittDef_21 p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := witt_eq_of_coeff_lem_11 k τ x' hx' l
  have aux_sym_3024 : z' (Sum.inl l) ≡ z l * z' auxDef_3010 ^ aux_sym_5226 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * aux_sym_5226 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ aux_sym_5226 n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' auxDef_3010) ^ aux_sym_5226 n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * aux_sym_5226 n k τ l) * z' (Sum.inl l) *
          z' auxDef_3010 ^ aux_sym_5226 n k τ l := by ring
      _ ≡ z l * z' auxDef_3010 ^ aux_sym_5226 n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' auxDef_3010) ^ aux_sym_5226 n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ aux_sym_5226 n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' auxDef_3010 : WittVector p K)) ^ aux_sym_5226 n k τ l
    rw [map_mul, map_mul, witt_eq_lem_3 n aux_sym_3024, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end aux_sym_4781.AuxNs1107
