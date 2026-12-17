module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldDerivationNs35
open aux_sym_5167.aux_sym_10678.AuxNs6472 MvPolynomial

section House
variable {X s : ℕ}

theorem aux_le_lem_1327 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem aux_lem_13898 (hX : 2 ≤ X) (b : ℕ) : AuxNs211 X b (0 : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [aux_le_lem_1327 hX hr]) b

theorem aux_lem_4770 (hX : 2 ≤ X) (b : ℕ) : AuxNs211 X b (1 : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [aux_le_lem_1327 hX hr])

theorem aux_lem_18637 (hX : 2 ≤ X) (n : ℕ) : AuxNs211 X n (n : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (aux_le_lem_1327 hX hr) n

theorem aux_lem_342 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : AuxNs211 X b (c : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

variable (hH : auxDef_4380) (hX : 2 ≤ X)
include hH hX

theorem aux_lem_21221 {a b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X a y) (hab : a ≤ b) : AuxNs211 X b y :=
  (hH s X a b y y hX).1 h hab

theorem aux_lem_17714 {b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X b y) : AuxNs211 X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem aux_lem_25441 {a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') :
    AuxNs211 X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem aux_lem_9339 {a b : ℕ} {y y' : auxDef_9537 s} (h : AuxNs211 X a y) (h' : AuxNs211 X b y') :
    AuxNs211 X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem aux_lem_26649 {b : ℕ} {P : mvpolyDef_89 s} (h : aux_sym_270 X b P) : AuxNs211 X b (ringHomDef P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem aux_lem_144 {b : ℕ} {y : auxDef_9537 s} (h : AuxNs211 X b y) (k : ℕ) : AuxNs211 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using aux_lem_4770 (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_9339 hH hX ih h

theorem sum_lem_210 {ι : Type*} (t : Finset ι) (g : ι → auxDef_9537 s) {a : ℕ} (h : ∀ i ∈ t, AuxNs211 X a (g i)) :
    AuxNs211 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_13898 (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := aux_lem_25441 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact aux_lem_21221 hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : intermediateFieldDef_17 s}

theorem aux_lem_12207 (hX : 2 ≤ X) {b : ℕ} (y : auxDef_9537 s) (hy : (y : auxDef_5737 s) ∈ K) (h : AuxNs211 X b y) :
    aux_sym_907 X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, aux_lem_4770 hX b, one_ne_zero, by simp⟩

theorem aux_lem_4932 (hX : 2 ≤ X) (b : ℕ) : aux_sym_907 X b (0 : K) :=
  ⟨0, 1, by simp, by simp, aux_lem_13898 hX b, aux_lem_4770 hX b, one_ne_zero,
    by simp⟩

theorem aux_lem_24765 (hX : 2 ≤ X) (b : ℕ) : aux_sym_907 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, aux_lem_4770 hX b, aux_lem_4770 hX b, one_ne_zero,
    by simp⟩

theorem aux_lem_30684 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : aux_sym_907 X b (c : K) :=
  ⟨(c : auxDef_9537 s), 1, by simp, by simp, aux_lem_342 c hc,
    aux_lem_4770 hX b, one_ne_zero, by simp⟩

variable (hH : auxDef_4380) (hX : 2 ≤ X)
include hH hX

theorem aux_lem_26520 {a b : ℕ} {f : K} (h : aux_sym_907 X a f) (hab : a ≤ b) : aux_sym_907 X b f := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  exact ⟨y, z, hy, hz, aux_lem_21221 hH hX h_step_8828 hab, aux_lem_21221 hH hX h_step_44395 hab, h_step_18726, he⟩

theorem aux_lem_14512 {b : ℕ} {f : K} (h : aux_sym_907 X b f) : aux_sym_907 X b (-f) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, aux_lem_17714 hH hX h_step_8828, h_step_44395, h_step_18726, ?_⟩
  push_cast
  linear_combination -he

theorem aux_lem_21047 {a c : ℕ} {f g : K} (h : aux_sym_907 X a f) (h' : aux_sym_907 X c g) : aux_sym_907 X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  obtain ⟨y', z', hy', hz', h_step_4772, h_step_12074, h_step_19906, aux_sym_7719⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    aux_lem_9339 hH hX h_step_8828 h_step_4772, aux_lem_9339 hH hX h_step_44395 h_step_12074, mul_ne_zero h_step_18726 h_step_19906, ?_⟩
  push_cast
  linear_combination ((g : auxDef_5737 s) * (z' : auxDef_5737 s)) * he + (y : auxDef_5737 s) * aux_sym_7719

theorem aux_lem_26949 {a c : ℕ} {f g : K} (h : aux_sym_907 X a f) (h' : aux_sym_907 X c g) : aux_sym_907 X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  obtain ⟨y', z', hy', hz', h_step_4772, h_step_12074, h_step_19906, aux_sym_7719⟩ := h'
  have h1 : AuxNs211 X (a + c) (y * z') := aux_lem_9339 hH hX h_step_8828 h_step_12074
  have h2 : AuxNs211 X (a + c) (y' * z) := by rw [add_comm]; exact aux_lem_9339 hH hX h_step_4772 h_step_44395
  have h3 := aux_lem_25441 hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, aux_lem_21221 hH hX (aux_lem_9339 hH hX h_step_44395 h_step_12074) (by omega),
    mul_ne_zero h_step_18726 h_step_19906, ?_⟩
  push_cast
  linear_combination (z' : auxDef_5737 s) * he + (z : auxDef_5737 s) * aux_sym_7719

omit hH in
theorem aux_lem_25119 {b : ℕ} {f : K} (h : aux_sym_907 X b f) : aux_sym_907 X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact aux_lem_4932 hX b
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  have hf' : (f : auxDef_5737 s) ≠ 0 := by simpa using hf
  have hz' : (z : auxDef_5737 s) ≠ 0 := by simpa using h_step_18726
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, h_step_44395, h_step_8828, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem card_sum_mem_of_finset_lem_6 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, aux_sym_907 X a (g i)) :
    aux_sym_907 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_4932 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := aux_lem_26949 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact aux_lem_26520 hH hX this (le_of_eq (by ring))

theorem card_prod_mem_of_finset_lem_5 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, aux_sym_907 X a (g i)) :
    aux_sym_907 X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_24765 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := aux_lem_21047 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact aux_lem_26520 hH hX this (le_of_eq (by ring))

theorem aux_lem_15588 {a : ℕ} {f : K} (h : aux_sym_907 X a f) (k : ℕ) : aux_sym_907 X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using aux_lem_24765 (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_21047 hH hX ih h

theorem aux_lem_24606 {a : ℕ} {f : K} (h : aux_sym_907 X a f) (u : ℤˣ) : aux_sym_907 X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using aux_lem_14512 hH hX h

end Fraction

section Deriv
variable {s : ℕ}

abbrev ringHomAlgHomDef_67 (K : intermediateFieldDef_17 s) : mvpolyDef_89 s →+* K :=
  (algebraMap (localizationDef_13 s) K).comp (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))

theorem aux_eq_lem_12441 (K : intermediateFieldDef_17 s) (c : mvpolyDef_89 s) :
    ((ringHomAlgHomDef_67 K c : K) : auxDef_5737 s) = ((ringHomDef c : auxDef_9537 s) : auxDef_5737 s) := rfl

theorem mvpoly_eq_lem_53 (aux_sym_8794 : AuxNs159) {K : intermediateFieldDef_17 s} (𝒟 : AuxNs2465 K) (i : Fin s) (c : mvpolyDef_89 s) :
    𝒟.D i (ringHomAlgHomDef_67 K c) = ringHomAlgHomDef_67 K (pderiv i c) := by
  have hψ : ∀ c : mvpolyDef_89 s, aeval (mvpolyAlgHomDef_19 K) c = ringHomAlgHomDef_67 K c := by
    intro c
    have : (aeval (mvpolyAlgHomDef_19 K) : mvpolyDef_89 s →ₐ[ℤ] K).toRingHom = ringHomAlgHomDef_67 K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (mvpolyAlgHomDef_19 K) : mvpolyDef_89 s →ₐ[ℤ] K).toRingHom.comp C) ((ringHomAlgHomDef_67 K).comp C)) r
      · show aeval (mvpolyAlgHomDef_19 K) (MvPolynomial.X j) = ringHomAlgHomDef_67 K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, aux_sym_8794 K (Fin s) (𝒟.D i) (mvpolyAlgHomDef_19 K) c]
  simp [𝒟.coord]

def auxDef_8690 (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem of_finrank_lem_14 (hH : auxDef_4380) (hS : mvpolyAevalDef_75) (hM : polyTraceFinrankDef) (aux_sym_8794 : AuxNs159)
    {X b N : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} [FiniteDimensional (localizationDef_13 s) K] (𝒟 : AuxNs2465 K) (i : Fin s)
    (hN : Module.finrank (localizationDef_13 s) K ≤ N) (y : auxDef_9537 s) (hy : (y : auxDef_5737 s) ∈ K) (h_step_8828 : AuxNs211 X b y) :
    aux_sym_907 X (auxDef_8690 N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨aux_sym_4595, aux_sym_8921, -⟩ := hM X b N s K y hy hX hN h_step_8828
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (mvpolyDef_89 s) y := ⟨_, rfl⟩
  rw [← hm] at aux_sym_4595 aux_sym_8921
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at aux_sym_8921
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at aux_sym_4595
  obtain ⟨Y, h_step_43800⟩ : ∃ Y : K, (Y : auxDef_5737 s) = y := ⟨⟨y, hy⟩, rfl⟩
  have h_step_5948 : (⟨y, hy⟩ : K) = Y := Subtype.ext h_step_43800.symm
  rw [h_step_5948]
  have hv1 : ∀ c : mvpolyDef_89 s, K.val (ringHomAlgHomDef_67 K c) = (auxDef_9537 s).val (ringHomDef c) := fun _ => rfl
  have aux_sym_3543 : K.val Y = (auxDef_9537 s).val y := h_step_43800
  have hint : IsIntegral (mvpolyDef_89 s) y := integralClosure.isIntegral y
  have aux_sym_5102 : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (mvpolyDef_89 s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have aux_sym_2511 : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have h_step_12817 : IsIntegral (mvpolyDef_89 s) (y : auxDef_5737 s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) h_step_12817
    have heq : minpoly (mvpolyDef_89 s) (y : auxDef_5737 s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (localizationDef_13 s) (y : auxDef_5737 s)).Separable :=
      (minpoly.irreducible h_step_12817.tower_top).separable
    have aux_sym_8036 := hsep.aeval_derivative_ne_zero (minpoly.aeval (localizationDef_13 s) (y : auxDef_5737 s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at aux_sym_8036
    intro h0
    apply aux_sym_8036
    have := Polynomial.aeval_algebraMap_apply (auxDef_5737 s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have h_step_1239 : ∑ k ∈ Finset.range (n + 1), ringHomAlgHomDef_67 K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (auxDef_9537 s).val aux_sym_5102
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, aux_sym_3543]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), ringHomAlgHomDef_67 K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), ringHomAlgHomDef_67 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * ringHomAlgHomDef_67 K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, mvpoly_eq_lem_53 aux_sym_8794]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h_step_1239, map_zero] at hD
  have h_step_37578 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, ringHomDef (m.coeff (k + 1)) * ((k + 1 : ℕ) : auxDef_9537 s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)),
      map_natCast (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)), map_one (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)), Nat.cast_succ]
  have hA : (auxDef_9537 s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), ringHomAlgHomDef_67 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [h_step_37578, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, aux_sym_3543]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : auxDef_9537 s, B = ∑ k ∈ Finset.range (n + 1), ringHomDef (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (auxDef_9537 s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * ringHomAlgHomDef_67 K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, aux_sym_3543]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have h_step_10372 : AuxNs211 X (auxDef_8690 N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [h_step_37578]
    have h_step_12338 : ∀ k ∈ Finset.range n,
        AuxNs211 X (e + N + N * b) (ringHomDef (m.coeff (k + 1)) * ((k + 1 : ℕ) : auxDef_9537 s) * y ^ k) := by
      intro k aux_sym_11025
      have h_step_47642 : k + 1 ≤ N := by have := Finset.mem_range.mp aux_sym_11025; omega
      have h1 := aux_lem_26649 hH hX (aux_sym_4595.2 (k + 1))
      have h2 : AuxNs211 X N ((k + 1 : ℕ) : auxDef_9537 s) := aux_lem_21221 hH hX (aux_lem_18637 hX (k + 1)) h_step_47642
      have h3 : AuxNs211 X (N * b) (y ^ k) :=
        aux_lem_21221 hH hX (aux_lem_144 hH hX h_step_8828 k) (Nat.mul_le_mul_right b (by omega))
      exact aux_lem_9339 hH hX (aux_lem_9339 hH hX h1 h2) h3
    have := sum_lem_210 hH hX _ _ h_step_12338
    refine aux_lem_21221 hH hX this ?_
    rw [Finset.card_range, auxDef_8690, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_step_38876 : AuxNs211 X (auxDef_8690 N b s) (-B) := by
    refine aux_lem_17714 hH hX ?_
    rw [hB]
    have h_step_12338 : ∀ k ∈ Finset.range (n + 1),
        AuxNs211 X (2 * e + N * b) (ringHomDef (pderiv i (m.coeff k)) * y ^ k) := by
      intro k aux_sym_11025
      have h1 := aux_lem_26649 hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (aux_sym_4595.2 k))
      have h3 : AuxNs211 X (N * b) (y ^ k) :=
        aux_lem_21221 hH hX (aux_lem_144 hH hX h_step_8828 k) (Nat.mul_le_mul_right b (hk k aux_sym_11025))
      exact aux_lem_9339 hH hX h1 h3
    have := sum_lem_210 hH hX _ _ h_step_12338
    refine aux_lem_21221 hH hX this ?_
    rw [Finset.card_range, auxDef_8690, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, h_step_38876, h_step_10372, aux_sym_2511, ?_⟩
  · show (auxDef_9537 s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (auxDef_9537 s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (auxDef_9537 s).val _ = (auxDef_9537 s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def auxDef_8585 (b : ℕ) : ℕ := 4 * b + 2 * auxDef_8690 b b b + 1

theorem of_finrank_lem_9 (hH : auxDef_4380) (hS : mvpolyAevalDef_75) (hM : polyTraceFinrankDef) (aux_sym_8794 : AuxNs159)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} [FiniteDimensional (localizationDef_13 s) K] (𝒟 : AuxNs2465 K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (localizationDef_13 s) K ≤ b) {f : K} (h : aux_sym_907 X b f) :
    aux_sym_907 X (auxDef_8585 b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, he⟩ := h
  have hz' : (z : auxDef_5737 s) ≠ 0 := by simpa using h_step_18726
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : auxDef_5737 s) = (y : auxDef_5737 s) * (z : auxDef_5737 s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := aux_lem_12207 (K := K) hX y hy h_step_8828
  have h_step_12450 := aux_lem_25119 hX (aux_lem_12207 (K := K) hX z hz h_step_44395)
  have h_step_3358 := of_finrank_lem_14 hH hS hM aux_sym_8794 hX 𝒟 i hK y hy h_step_8828
  have aux_sym_8274 := of_finrank_lem_14 hH hS hM aux_sym_8794 hX 𝒟 i hK z hz h_step_44395
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := aux_lem_21047 hH hX hY (aux_lem_21047 hH hX (aux_lem_14512 hH hX (aux_lem_15588 hH hX h_step_12450 2)) aux_sym_8274)
  have t2 := aux_lem_21047 hH hX h_step_12450 h_step_3358
  refine aux_lem_26520 hH hX (aux_lem_26949 hH hX t1 t2) ?_
  have : auxDef_8690 b b s ≤ auxDef_8690 b b b := by unfold auxDef_8690; gcongr
  rw [auxDef_8585]
  omega

end Deriv

section AuxNs5739
variable {s : ℕ}

def auxDef_7262 (b : ℕ) : ℕ := b.factorial * (b * auxDef_8585 b + 1)

theorem det_of_finrank_lem (hH : auxDef_4380) (hS : mvpolyAevalDef_75) (hM : polyTraceFinrankDef) (aux_sym_8794 : AuxNs159)
    {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} [FiniteDimensional (localizationDef_13 s) K] (𝒟 : AuxNs2465 K)
    (hs : s ≤ b) (hK : Module.finrank (localizationDef_13 s) K ≤ b) (v : Fin s → K) (aux_sym_6589 : ∀ a, aux_sym_907 X b (v a)) :
    aux_sym_907 X (auxDef_7262 b) (𝒟.det v) := by
  classical
  rw [AuxNs2465.det, Matrix.det_apply]
  have h_step_12338 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      aux_sym_907 X (b * auxDef_8585 b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine aux_lem_24606 hH hX ?_ _
    have := card_prod_mem_of_finset_lem_5 hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := auxDef_8585 b) (fun i _ => by simpa using of_finrank_lem_9 hH hS hM aux_sym_8794 hX 𝒟 i hs hK (aux_sym_6589 (σ i)))
    refine aux_lem_26520 hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := card_sum_mem_of_finset_lem_6 hH hX _ _ h_step_12338
  refine aux_lem_26520 hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, auxDef_7262]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def auxDef_11547 (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem aeval_of_mvpoly_card_lem_2 (hH : auxDef_4380) {X b : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (aux_sym_6589 : ∀ i, aux_sym_907 X b (v i))
    (hP : aux_sym_270 X b P) : aux_sym_907 X (auxDef_11547 b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have aux_sym_8921 : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (aux_sym_8921 d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have h_step_12338 : ∀ d ∈ P.support,
      aux_sym_907 X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : aux_sym_907 X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine aux_lem_30684 hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : aux_sym_907 X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := card_prod_mem_of_finset_lem_5 hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => aux_lem_26520 hH hX (aux_lem_15588 hH hX (aux_sym_6589 i) (d i)) (Nat.mul_le_mul_right b (aux_sym_8921 d hd i)))
      refine aux_lem_26520 hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact aux_lem_21047 hH hX hc hm
  have := card_sum_mem_of_finset_lem_6 hH hX _ _ h_step_12338
  refine aux_lem_26520 hH hX this ?_
  rw [auxDef_11547]
  exact Nat.mul_le_mul hcard le_rfl

def auxDef_532 (b : ℕ) : ℕ := auxDef_8585 b + auxDef_7262 b + auxDef_11547 b

end AuxNs5739

end aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldDerivationNs35

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_lem_28724 : auxDef_11403 := by
  intro hS hH hM aux_sym_8794
  refine ⟨IntermediateFieldDerivationNs35.auxDef_532, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ IntermediateFieldDerivationNs35.auxDef_532 b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨IntermediateFieldDerivationNs35.aux_lem_25119 hX hf, fun i => ?_⟩, fun v aux_sym_6589 => ?_, fun ι _ v P hι aux_sym_6589 hP => ?_⟩
  · exact IntermediateFieldDerivationNs35.aux_lem_26520 hH hX (IntermediateFieldDerivationNs35.of_finrank_lem_9 hH hS hM aux_sym_8794 hX 𝒟 i hs hK hf)
      (hle (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega))
  · exact IntermediateFieldDerivationNs35.aux_lem_26520 hH hX (IntermediateFieldDerivationNs35.det_of_finrank_lem hH hS hM aux_sym_8794 hX 𝒟 hs hK v aux_sym_6589)
      (hle (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega))
  · exact IntermediateFieldDerivationNs35.aux_lem_26520 hH hX (IntermediateFieldDerivationNs35.aeval_of_mvpoly_card_lem_2 hH hX v P hι aux_sym_6589 hP)
      (hle (by unfold IntermediateFieldDerivationNs35.auxDef_532; omega))

end aux_sym_5167.aux_sym_10678.AuxNs6472
