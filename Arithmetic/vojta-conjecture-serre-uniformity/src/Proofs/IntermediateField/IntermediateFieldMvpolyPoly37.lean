module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq23
public import Proofs.MvPolynomial.MvpolyPolyRingHom9

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279
open MvPolynomial IntermediateField

def auxDef_11136 (b : ℕ) : ℕ := b + b * (b + 1)

def auxDef_3549 (b : ℕ) : ℕ := auxDef_11136 b + b * auxDef_11136 b + 1

def auxDef_3870 (b : ℕ) : ℕ := (b * b + 1) * auxDef_3549 b + (b * b + 1) + 1

def auxDef_1392 (b : ℕ) : ℕ := auxDef_11136 b * b + b + auxDef_3549 b

def auxDef_12750 (b : ℕ) : ℕ :=
  b * (b * b * (auxDef_1392 b + auxDef_3870 b) + b * b) + 3 * b + (auxDef_11136 b * b + b)

theorem aux_le_lem_5232 (b : ℕ) : auxDef_11136 b ≤ auxDef_3549 b :=
  (Nat.le_add_right (auxDef_11136 b) (b * auxDef_11136 b)).trans (Nat.le_succ _)

theorem aux_le_lem_3431 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := aux_le_lem_3431 hX b
    rw [pow_succ]; nlinarith

theorem aux_le_lem_10153 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (aux_le_lem_3431 hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem sum_le_lem_346 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast aux_le_lem_3431 hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have aux_sym_8090 : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans aux_sym_8090)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem aux_le_lem_6318 {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem poly_le_lem_54 {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem coeff_sum_lt_lem_2 {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem eval_eq_zero_of_ring_hom_lem_2 {s : ℕ} (χ : auxDef_9537 s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp ringHomDef = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : auxDef_9537 s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvpolyDef_89 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem aux_nonempty_lem_87 (hSC : mvpolyAevalDef_75) (h_step_52281 : auxDef_4380) (h_step_5293 : AuxNs6889) (h_step_51876 : polyCoeffDef_7)
    (h_step_18731 : AuxNs4139) (h_step_30116 : polyTraceFinrankDef) {G : ℕ → ℕ} (hG : ∀ b, auxDef_12750 b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : AuxNs343 X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : mvpolyDef_257 X b S.aux_sym_313) : Nonempty (AuxNs343 X (G b) s (r + 1) a) := by
  obtain ⟨H, h_step_8519, hHs, h_step_42719⟩ := hrel
  have hb : 1 ≤ b := by omega
  have aux_sym_8090 : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have h_step_4260 := hG b
  have h_step_13057 : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans h_step_4260
  have h_step_15275 : auxDef_11136 b * b + b ≤ G b := (Nat.le_add_left _ _).trans h_step_4260
  have hbound : ∀ β, β ≤ auxDef_1392 b + auxDef_3870 b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul aux_sym_8090 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h_step_4260)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := mvpoly_ne_zero_lem_26 H h_step_8519
  have aux_sym_7719 : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h_step_20078, h_step_15050⟩ := poly_le_lem_97 hSC e H hX aux_sym_7719 hHs
  have h_step_25217 := aeval_eval_eq_lem_8 e H S.aux_sym_313
  rw [h_step_42719] at h_step_25217
  set t' : Fin s → ℚ := fun i => S.aux_sym_313 i.succ - e i * S.aux_sym_313 0 with ht'
  have h_step_12462 : h₀.natAbs ≤ X ^ auxDef_11136 b := by
    have h := h_step_20078.2 (aux_sym_4519 e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact le_of_mvpoly_lem_30 h
  have hD : 1 ≤ (aux_sym_4519 e H).natDegree := by
    by_contra h0
    have h_step_51736 : (aux_sym_4519 e H).natDegree = 0 := by omega
    have hc0 : (aux_sym_4519 e H).coeff 0 = C h₀ := by rw [← h_step_51736, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h_step_51736, hc0, Polynomial.eval₂_C] at h_step_25217
    simp at h_step_25217
    exact hh₀ h_step_25217
  obtain ⟨χ, h_step_48470⟩ := h_step_5293 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp ringHomDef = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp ringHomDef).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h_step_48470]
  have h_step_18218 : ∀ P : mvpolyDef_89 s, χ (ringHomDef P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have h_step_24300 : ∀ c : ℤ, χ (ringHomDef (C c)) = (c : ℂ) := fun c => by rw [h_step_18218]; simp
  have h_step_31340 : aux_sym_4519 e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (aux_sym_4519 e H)).map ringHomDef).Monic :=
    (Polynomial.monic_integralNormalization h_step_31340).map _
  have h_step_34218 : (χ.comp ringHomDef) (aux_sym_4519 e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, h_step_24300]
  have aux_sym_5102 : (((Polynomial.integralNormalization (aux_sym_4519 e H)).map ringHomDef).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.aux_sym_313 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← h_step_34218,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, h_step_25217, map_zero,
      mul_zero]
  obtain ⟨τ, h_step_23174, h_step_5687⟩ := h_step_18731 s _ χ _ hqm aux_sym_5102
  have h_step_8829 : AuxNs211 X (auxDef_3549 b) τ := by
    refine h_step_51876 X (auxDef_11136 b + b * auxDef_11136 b) s _ τ hX hqm (fun j => ?_) h_step_23174
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact aux_lem_21221 h_step_52281 hX (aux_lem_4770 h_step_52281 hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine aux_lem_21221 h_step_52281 hX (aux_lem_9339 h_step_52281 hX (aux_lem_20114 h_step_52281 hX (h_step_20078.2 j))
        (aux_lem_144 h_step_52281 hX (aux_lem_20114 h_step_52281 hX (mvpoly_lem_218 (σ := Fin s) h_step_12462)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h_step_32603 : (((Polynomial.integralNormalization (aux_sym_4519 e H)).map ringHomDef).map (auxDef_9537 s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((poly_le_lem_54 _).trans h_step_15050))
  have aux_sym_1515 : ∀ y : auxDef_9537 s, (auxDef_9537 s).val.toRingHom y = (y : auxDef_5737 s) := fun _ => rfl
  obtain ⟨h_step_17062, -, h_step_20004, h_step_24848, h_step_24262⟩ := intermediate_field_finrank_le_of_poly_lem (⊥ : IntermediateField (localizationDef_13 s) (auxDef_5737 s)) b
    (τ : auxDef_5737 s) _ (hqm.map _) h_step_32603
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, aux_sym_1515, alg_hom_lem_35]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map h_step_23174)
  rw [IntermediateField.finrank_bot, one_mul] at h_step_24262
  have h_step_3851 : AuxNs211 X (auxDef_1392 b) (ringHomDef (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    aux_lem_9339 h_step_52281 hX (aux_lem_20114 h_step_52281 hX (mvpoly_lem_218 (aux_le_lem_6318 hX h_step_12462 S.fld_286.2 (by omega)))) h_step_8829
  have h_step_2329 : ((ringHomDef (C (h₀ ^ (b - 1) * S.scale)) * τ : auxDef_9537 s) : auxDef_5737 s) ∈ h_step_17062 := by
    have hc : ((ringHomDef (C (h₀ ^ (b - 1) * S.scale)) : auxDef_9537 s) : auxDef_5737 s) ∈ h_step_17062 := by
      rw [alg_hom_lem_35]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc h_step_20004
  have aux_sym_5406 : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have h_step_27630 : χ (ringHomDef (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.aux_sym_313 0) := by
    rw [map_mul, h_step_24300, h_step_5687, map_mul, map_mul, map_pow, map_intCast, map_intCast, aux_sym_5406]
    push_cast; ring
  have aux_sym_4336 : ∀ j : Fin r, ∃ y : auxDef_9537 s, AuxNs211 X (auxDef_3870 b) y ∧
      (∃ E : IntermediateField (localizationDef_13 s) (auxDef_5737 s), (y : auxDef_5737 s) ∈ E ∧ FiniteDimensional (localizationDef_13 s) E ∧
        Module.finrank (localizationDef_13 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨h_step_24035, hMs, h_step_14710⟩ := S.poly_fld_5 j
    generalize S.eqn j = M at h_step_24035 hMs h_step_14710
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at h_step_14710 ⊢
    have h_step_10932 : M.eval₂ (aeval S.aux_sym_313).toRingHom (S.scale * u) = 0 := h_step_14710
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_24035.coeff_natDegree, map_one, one_mul] at h_step_10932
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_step_10932
    have hz : ∀ k : ℕ, ∃ z : auxDef_9537 s,
        AuxNs211 X ((b * (M.natDegree - k) + 1) * auxDef_3549 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : auxDef_5737 s) ∈ (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ ∧
        ∀ (χ' : auxDef_9537 s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (aux_sym_4519 e (M.coeff k)).eval₂ (χ'.comp ringHomDef) c := by
      intro k
      obtain ⟨h_step_32101, h_step_45902⟩ := poly_le_lem_97 hSC e (M.coeff k) hX aux_sym_7719 (hMs.2 k)
      refine ring_hom_complex_eq_of_poly_lem h_step_52281 hX _ (h_step_32101.mono hX1 le_rfl (aux_le_lem_5232 b)) ?_ h₀
        (h_step_12462.trans (Nat.pow_le_pow_right hX1 (aux_le_lem_5232 b))) τ h_step_8829
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact h_step_45902.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', h_step_24035.coeff_natDegree]; simp [aux_sym_4519]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [aux_sym_4519]
    choose z h_step_44395 h_step_43403 h_step_13314 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h_step_10932 h_step_44395 h_step_13314 hnb
    have h_step_34084 : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.aux_sym_313 (M.coeff k)) := by
      intro k
      rw [h_step_13314 k χ _ h_step_5687, hχ, ← Polynomial.hom_eval₂, ht', aeval_eval_eq_lem_8, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.aux_sym_313 (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.aux_sym_313 (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.aux_sym_313 (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, h_step_10932, mul_zero]
    set Q : Polynomial (auxDef_9537 s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have aux_sym_9943 : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := coeff_sum_lt_lem_2 n z
    have h_step_21559 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [aux_sym_9943, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h_step_30683 : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_step_21559 (by rw [aux_sym_9943, ite_eq_left rfl])
    have h_step_28980 : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, h_step_34084]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, h_step_21355, h_step_2605⟩ := h_step_18731 s Q χ _ h_step_30683 h_step_28980
    refine ⟨y, ?_, ?_, h_step_2605⟩
    · refine h_step_51876 X ((b * b + 1) * auxDef_3549 b + (b * b + 1)) s Q y hX h_step_30683 (fun k => ?_) h_step_21355
      rw [aux_sym_9943]
      split_ifs with h1 h2
      · exact aux_lem_21221 h_step_52281 hX (aux_lem_4770 h_step_52281 hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact aux_lem_21221 h_step_52281 hX (h_step_44395 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact aux_lem_13898 h_step_52281 hX _
    · have hle : (localizationDef_13 s)⟮(τ : auxDef_5737 s)⟯ ≤ h_step_17062 := IntermediateField.adjoin_simple_le_iff.mpr h_step_20004
      obtain ⟨E, -, h_step_40408, h_step_48788, hE⟩ := intermediate_field_finrank_le_of_poly_lem h_step_17062 n (y : auxDef_5737 s) (Q.map (auxDef_9537 s).val.toRingHom)
        (h_step_30683.map _) (le_trans (by apply Polynomial.natDegree_map_le) h_step_21559)
        (fun k => by
          rw [Polynomial.coeff_map, aux_sym_9943]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [aux_sym_1515]; exact hle (h_step_43403 k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map h_step_21355)
      exact ⟨E, h_step_40408, h_step_48788, hE.trans (Nat.mul_le_mul h_step_24262 hnb)⟩
  choose aux_sym_886 h_step_49053 h_step_18718 h_step_540 using aux_sym_4336
  have h_step_8983 : (fun j : Fin s => ∑ l, (((matrixDef_287 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [eq_of_matrix_lem_328, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have h_step_45088 : ∑ l, (((matrixDef_287 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.aux_sym_313 0 := by
    simp only [of_matrix_lem_80, Fin.cons_zero]; rfl
  have h_step_38510 : ∀ j : Fin r, ∑ l, (((matrixDef_287 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [of_matrix_lem_80, Fin.cons_succ]
  refine ⟨{
    left := matrixDef_287 (r := r) e * S.left
    right := S.right * matrixDef_325 (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    fld_286 := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.fld_286.1,
      (aux_le_lem_6318 hX h_step_12462 S.fld_286.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h_step_15275)⟩
    eqn := Fin.cons (minpoly (mvpolyDef_89 s) (ringHomDef (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (mvpolyDef_89 s) (aux_sym_886 j)
    poly_fld_5 := fun i => ?_ }⟩
  · show matrixDef_287 (r := r) e * S.left * (S.right * matrixDef_325 (r := r) e) = 1
    calc matrixDef_287 (r := r) e * S.left * (S.right * matrixDef_325 (r := r) e) = matrixDef_287 (r := r) e * (S.left * S.right) * matrixDef_325 (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, aux_eq_lem_2151]
  · show S.right * matrixDef_325 (r := r) e * (matrixDef_287 (r := r) e * S.left) = 1
    calc S.right * matrixDef_325 (r := r) e * (matrixDef_287 (r := r) e * S.left) = S.right * (matrixDef_325 (r := r) e * matrixDef_287 (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [aux_eq_lem_2504, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [eq_of_matrix_lem_328]
      exact (aux_le_lem_10153 hX (aux_sym_7719 i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [of_matrix_lem_80]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [eq_of_matrix_lem_215]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [sum_of_matrix_lem_7]
        exact (sum_le_lem_346 hX (by omega) aux_sym_7719 (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 h_step_13057)
      · rw [eq_of_matrix_lem_393]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@h_step_30116 X (auxDef_1392 b) (b * b) s h_step_17062 h_step_24848 _ h_step_2329 hX (h_step_24262.trans (Nat.le_mul_of_pos_left b hb))
          h_step_3851).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [h_step_8983, h_step_45088, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.aux_sym_313 0 =
          (h₀ : ℚ) ^ b * S.scale * S.aux_sym_313 0 by push_cast; ring]
        exact eval_eq_zero_of_ring_hom_lem_2 χ t' hχ _ _ h_step_27630
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, h_step_40408, h_step_48788, hE⟩ := h_step_18718 j
        exact (@h_step_30116 X (auxDef_3870 b) (b * b) s E h_step_48788 _ h_step_40408 hX hE (h_step_49053 j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [h_step_8983, h_step_38510, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact eval_eq_zero_of_ring_hom_lem_2 χ t' hχ _ _ (h_step_540 j)

end aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279

namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open AuxNs279

theorem aux_lem_1003 : auxDef_8681 := by
  intro hSC h_step_52281 h_step_5293 h_step_51876 _ h_step_18731 _ h_step_30116
  exact ⟨auxDef_12750, fun G _ hG X b s r d a S hd hX hdb hrel =>
    aux_nonempty_lem_87 hSC h_step_52281 h_step_5293 h_step_51876 h_step_18731 h_step_30116 hG S hd hX hdb hrel⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
