import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldDerivationMvpoly12
import Proofs.NumberField.NumberFieldPlaceMvpolyLe3
import Proofs.MvPolynomial.MvpolyRingHomAlgHom7
import Proofs.NumberField.NumberFieldPlaceMvpolyLe13
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq10
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq17
import Proofs.General.AuxLemmas480
import Proofs.General.AuxLemmas247
import Proofs.NumberField.NumberFieldMvpolyPolyEq
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly23
import Proofs.General.AuxLemmas339
import Proofs.General.AuxLemmas330
import Proofs.General.AuxLemmas50
import Proofs.Derivation.DerivationMvpolyMatrixLe6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3648

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

theorem aeval_le_lem_7 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem aux_eq_lem_12274 (h_step_4991 : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (P : aux_sym_703) :
    bind₁ (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) P) = P :=
  (h_step_4991 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem aux_eq_lem_3596 (h_step_4991 : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (P : aux_sym_703) :
    bind₁ (aux_sym_4519 j c) (bind₁ (auxDef_696 j c) P) = P :=
  (h_step_4991 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem aeval_eq_lem_132 (h_step_4991 : mvpolyDef_115) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : aux_sym_703) :
    aeval (fun i => aeval η (auxDef_696 j c i)) (bind₁ (aux_sym_4519 j c) P) = aeval η P := by
  have h := aeval_bind₁ η (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) P)
  rw [aux_eq_lem_12274 h_step_4991] at h
  exact h.symm

theorem aeval_eq_lem_101 {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : aux_sym_703) :
    aeval η (bind₁ (auxDef_696 j c) P) = aeval (fun i => aeval η (auxDef_696 j c i)) P :=
  aeval_bind₁ η (auxDef_696 j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → aux_sym_703} {η : Fin 10 → aux_sym_9700} (hG : mvpolyAevalDef_89 z δ ξ m η)
    (P : aux_sym_703) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem aeval_eval_eq_of_poly_lem_4 {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial aux_sym_703) (u : aux_sym_703) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem aux_lem_15212 {R : Type} [CommRing R] (aux_sym_8204 : Polynomial aux_sym_703) (η : Fin 10 → R) (U V : aux_sym_703) :
    aux_decl_932 aux_sym_8204 η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1),
        aux_sym_8204.coeff n * U ^ n * V ^ (aux_sym_8204.natDegree - n)) := by
  simp [aux_decl_932, ev, map_sum, map_mul, map_pow]

theorem aux_lem_20806 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (auxDef_2825 y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem aux_eq_lem_5414 {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → aux_sym_703} (hLP : mvpolyDef_206 δ lam mu)
    (ξ x : Fin 10 → F) (aux_sym_6910 : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext aux_sym_6910] at h
  exact h.symm

theorem aux_lem_28924 {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → aux_sym_703)
    (aux_sym_6910 : ∀ i, aeval ξ (lam i) = x i) (P : aux_sym_703) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext aux_sym_6910]

theorem aeval_eq_lem_137 {F : Type} [Field F] (y q : Fin 5 → F) : aeval (auxDef_2825 y q) auxDef_1531 = q 0 - y 0 := by
  simp only [auxDef_1531, mvpolyDef_290, auxDef_2734, map_sub, aeval_X, auxDef_2825, Fin.append_left, Fin.append_right]

theorem aeval_eq_lem_112 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (lam : Fin 10 → aux_sym_703) (η : Fin 10 → aux_sym_9700) :
    mvpolyDef_114 lam η = aeval η (bind₁ lam auxDef_1531) := by
  simp [mvpolyDef_114, mvpolyAevalDef_71, auxDef_2285, auxDef_1531, mvpolyDef_290, auxDef_2734]

theorem of_number_field_lem_86 {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.AuxNs3273 y M) : Core.AuxNs3273 y M' := by
  intro i hi
  obtain ⟨G, hG, aux_sym_8921, hD⟩ := hL i hi
  exact ⟨G, hG, aux_sym_8921.trans h, hD⟩

theorem aux_subset_lem_101 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (aux_sym_4519 j c i).vars ⊆ {i, j} := by
  unfold aux_sym_4519
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : aux_sym_703) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem aux_subset_lem_10 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (auxDef_696 j c i).vars ⊆ {i, j} := by
  unfold auxDef_696
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : aux_sym_703).vars ⊆ (X i : aux_sym_703).vars ∪ (C (c i : ℤ) * X j : aux_sym_703).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : aux_sym_703) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem aux_subset_lem_167 (f : Fin 10 → aux_sym_703) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : aux_sym_703) (hP : P.vars ⊆ aux_sym_5967 z) :
    (bind₁ f P).vars ⊆ aux_sym_5967 z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [aux_sym_5967, hj]

theorem poly_coeff_lem_20 (lam : Fin 10 → aux_sym_703) (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703) :
    (polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β').coeff 0 =
      C (((T' + μ).factorial ^ aux_sym_8204.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff) := by
  unfold polyFinsetCoeffDef_11
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range aux_sym_8204.natDegree,
      (Polynomial.C (aux_sym_8204.coeff (aux_sym_8204.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (aux_sym_8204.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem aux_le_lem_8905 (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.aux_sym_2850 K := by
  unfold Core.aux_sym_2850
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem aux_le_lem_1592 (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem le_of_log_lem_57 (I H d aux_sym_10459 : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (aux_sym_1930 : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < aux_sym_10459) : I ≤ H / d / aux_sym_10459 + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr aux_sym_1930
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_le_lem_871 E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have aux_sym_10106 : 0 ≤ H / d / aux_sym_10459 := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end aux_sym_8266.X.AuxNs3648

namespace aux_sym_8266.X

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E Height

attribute [local irreducible] aux_sym_8266.Core.aux_sym_2850

theorem aux_lem_18160 (h_step_39845 : mvpolyDef_305) (h_step_32038 : mvpolyAevalDef_26) (h_step_28195 : derivationMvpolyDef_9) (h_step_42028 : mvpolyAevalDef_57) (h_step_41777 : numberFieldDerivationMvpolyDef_4) (h_step_20085 : aux_sym_6671)
    (h_step_49174 : numberFieldMvpolyPolyDef_3) (h_step_27758 : derivationMvpolyAevalDef_5) (h_step_4923 : aux_sym_8266.M.derivationAevalDef_4) (h_step_35330 : aux_sym_8266.M.aux_sym_9823) (h_step_38661 : aux_sym_8266.M.AuxNs693)
    (hX1 : aux_sym_8729) (hX2 : aux_sym_5471) (h_step_31342 : aux_sym_5185) (h_step_12567 : numberFieldAevalEvalDef) (h_step_539 : numberFieldPolyAevalDef) (h_step_10508 : numberFieldMvpolyPolyDef_18) : aux_sym_6276 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m h_step_42362 h_step_44582 hS h_step_17875 hlm hm
  classical
  have h_step_4991 := aux_sym_8266.E.aux_lem_17788
  have h_step_33167 := aux_sym_8266.X.aux_lem_3092
  have hδ : 1024 ≤ δ := hK.trans h_step_42362
  have hK1 : 1 ≤ K := by omega
  have h_step_22929 : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.aux_sym_2850 K := fun e he =>
    AuxNs3648.aux_le_lem_8905 K δ e hK1 h_step_44582 he
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h_step_47362 : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => AuxNs3648.aux_le_lem_1592 δ a (by omega)
  have h_step_21006 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_30515 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h_step_8519 : 0 ≤ Height.logHeight (Core.aux_sym_3542 y q) := logHeight_nonneg _
  have h_step_4490 : ∀ i, ξ i = aeval (auxDef_2825 y q) (mu i) := AuxNs3648.aux_eq_lem_5414 hS.2.1 ξ (auxDef_2825 y q) hS.2.2.1
  have h_step_11752 : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [h_step_4490 i]
    exact AuxNs3648.aeval_le_lem_7 w _ (AuxNs3648.aux_lem_20806 w y q hy' hq') _
  have h_step_5565 : aeval ξ (bind₁ lam auxDef_1531) = q 0 - y 0 := by
    rw [AuxNs3648.aux_lem_28924 ξ (auxDef_2825 y q) lam hS.2.2.1, AuxNs3648.aeval_eq_lem_137]
  obtain ⟨aux_sym_9700, _, _, η, hη⟩ := h_step_39845 F (auxDef_2825 y q) z δ ξ lam mu m hδ hS
  obtain ⟨h_step_11444, h_step_52363, h_step_52032, h_step_44911, h_step_52748, -⟩ := h_step_42028 F y q hy hq ht z δ ξ lam mu m hδ hS h_step_17875 aux_sym_9700 η hη
  have h_step_35907 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ aux_sym_9700 aux_sym_9700, AuxNs1177 z η d i :=
    h_step_28195 F aux_sym_9700 z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700 := fun i =>
    if h : i.val < z then (h_step_35907 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → AuxNs1177 z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (h_step_35907 i h).exists.choose_spec
  by_cases h_step_49023 : ∀ i : Fin 10, i.val < z → d i (auxDef_2285 lam η 0) = 0
  · left
    have h := h_step_41777 F y q z δ ξ lam mu m aux_sym_9700 η d hδ hS hη hd h_step_49023
    have hΘ : aux_sym_318 δ ≤ Core.aux_sym_2850 K := by
      unfold aux_sym_318
      exact h_step_22929 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at h_step_49023
  obtain ⟨i0, aux_sym_8999, h_step_48709⟩ := h_step_49023
  have h_step_31806 : z ≤ 10 := hS.1
  have aux_sym_10234 : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, aux_sym_6804, h_step_52726, h_step_16341, h_step_30653⟩ := h_step_49174 F y q ht z δ ξ lam mu m hδ hS aux_sym_9700 η hη
  have h_step_41804 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← h_step_5565, AuxNs3648.aeval_eval_eq_of_poly_lem_4]
    apply AuxNs3648.transfer hη
    rw [← AuxNs3648.aeval_eval_eq_of_poly_lem_4, ← AuxNs3648.aeval_eq_lem_112]
    exact h_step_30653

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with h_step_23536
    have aux_sym_1930 : n0 ≠ 0 := by
      intro h
      apply aux_sym_6804
      rw [hC, h, map_zero]
    have hI := h_step_33167 F S ξ (q 0 - y 0) N n0 aux_sym_1930 hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨h_step_11752 w' hy' hq', ht', ?_⟩
      rw [h_step_41804]
      simp only [Core.numberFieldDef_19, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (h_step_16341 0).2.2
      rw [hC, AuxNs4928.mvpoly_eq_lem_60] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact AuxNs3648.le_of_log_lem_57 _ _ _ _ n0 (δ ^ 312) (Core.aux_sym_2850 K) hI hn (h_step_22929 312 (by norm_num)) aux_sym_1930
      h_step_8519 h_step_21006 h_step_30515

  have h_step_39290 : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, h_step_15223, -, h_step_12904, h_step_9990⟩ := h_step_27758 F z δ ξ m aux_sym_9700 η hη w hw (auxDef_2285 lam η 0) d hd
    ⟨i0, aux_sym_8999, h_step_48709⟩ (N.coeff 0) (h_step_16341 0).1 h_step_39290
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (h_step_15223 i).trans (by have := (h_step_16341 0).2.1; omega)
  let h_step_22741 := aevalDef_35 w c1 ξ
  let aux_sym_5328 := auxDef_9619 w c1 lam
  let aux_sym_2328 := auxDef_7708 w c1 mu
  let m1 := auxDef_9619 w c1 m
  let h_step_17050 : Fin 10 → aux_sym_9700 := fun i => aeval η (auxDef_696 w c1 i)
  have hS1 : auxDef_13735 (auxDef_2825 y q) z δ h_step_22741 aux_sym_5328 aux_sym_2328 m1 :=
    (h_step_20085 F (auxDef_2825 y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have aux_sym_2961 : ∀ i, aeval h_step_22741 (aux_sym_5328 i) = auxDef_2825 y q i := hS1.2.2.1
  have h_step_21851 : mvpolyAevalDef_89 z δ h_step_22741 m1 h_step_17050 := h_step_32038 F aux_sym_9700 z δ ξ m η w c1 hwz hη
  have h_step_2205 : ∀ P : aux_sym_703, aeval h_step_17050 (bind₁ (aux_sym_4519 w c1) P) = aeval η P := fun P =>
    AuxNs3648.aeval_eq_lem_132 h_step_4991 η w c1 P
  have h_step_6997 : ∀ P : aux_sym_703, aeval h_step_22741 (bind₁ (aux_sym_4519 w c1) P) = aeval ξ P := fun P =>
    AuxNs3648.aeval_eq_lem_132 h_step_4991 ξ w c1 P
  have hy1 : auxDef_2285 aux_sym_5328 h_step_17050 = auxDef_2285 lam η := funext fun i => h_step_2205 _
  have aux_sym_1386 : mvpolyAevalDef_71 aux_sym_5328 h_step_17050 = mvpolyAevalDef_71 lam η := funext fun i => h_step_2205 _
  have aux_sym_799 : mvpolyDef_114 aux_sym_5328 h_step_17050 = mvpolyDef_114 lam η := by simp only [mvpolyDef_114, hy1, aux_sym_1386]
  have h_step_7485 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ aux_sym_9700 aux_sym_9700, AuxNs1177 z h_step_17050 d i :=
    h_step_28195 F aux_sym_9700 z δ h_step_22741 m1 h_step_17050 h_step_21851
  let d1 : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700 := fun i =>
    if h : i.val < z then (h_step_7485 i h).exists.choose else 0
  have aux_sym_1538 : ∀ i : Fin 10, i.val < z → AuxNs1177 z h_step_17050 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (h_step_7485 i h).exists.choose_spec
  have h_step_17877 : d1 w (auxDef_2285 aux_sym_5328 h_step_17050 0) ≠ 0 := by
    rw [hy1]
    exact h_step_9990 (d1 w) (aux_sym_1538 w hwz)
  by_cases aux_sym_3246 : ∀ i : Fin 10, i.val < z → aux_sym_8266.M.aux_decl_582 (d1 i) (auxDef_2285 aux_sym_5328 h_step_17050) 0
  · right; left
    exact AuxNs3648.of_number_field_lem_86 y _ _ (h_step_22929 14 (by norm_num))
      (h_step_35330 F y q hy hq ht z δ h_step_22741 aux_sym_5328 aux_sym_2328 m1 hδ aux_sym_10234 hS1 aux_sym_9700 h_step_17050 d1 h_step_21851 (by rw [hy1]; exact h_step_11444)
        aux_sym_1538 w hw h_step_17877 aux_sym_3246)
  push Not at aux_sym_3246
  obtain ⟨aux_sym_7635, hi1, h_step_48941⟩ := aux_sym_3246
  obtain ⟨n, hn, -⟩ := h_step_4923 aux_sym_9700 (d1 aux_sym_7635) (auxDef_2285 aux_sym_5328 h_step_17050) (by rw [hy1]; exact h_step_44911)
  obtain ⟨n', hn', -⟩ := h_step_4923 aux_sym_9700 (d1 aux_sym_7635) (mvpolyAevalDef_71 aux_sym_5328 h_step_17050) (by rw [aux_sym_1386]; exact h_step_52748)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact h_step_48941 hn
  have h_step_9632 := h_step_38661 F y q hy hq ht z δ h_step_22741 aux_sym_5328 aux_sym_2328 m1 hδ aux_sym_10234 hS1 aux_sym_9700 h_step_17050 d1 h_step_21851
    ⟨by rw [hy1]; exact h_step_11444, by rw [aux_sym_1386]; exact h_step_52363⟩ aux_sym_1538 w hw h_step_17877 aux_sym_7635 hi1 n n' hn hn' hnn
  let aux_sym_6794 : aux_sym_703 →+* aux_sym_703 := (bind₁ (aux_sym_4519 w c1)).toRingHom
  let N' := N.map aux_sym_6794
  have h_step_42975 : ∀ i, N'.coeff i = bind₁ (aux_sym_4519 w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have aux_sym_4735 := fun H => h_step_4991 10 w c1 (δ ^ 14 + 1) hc1 H
  have h_step_37321 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [h_step_42975, (aux_sym_4735 _).1]
    exact (h_step_16341 i).2.1
  have h_step_22526 : ∀ i, aux_sym_1060 (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [h_step_42975]
    calc _ ≤ aux_sym_1060 (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (aux_sym_4735 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (h_step_16341 i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (h_step_16341 i).2.1
  have h_step_3239 : ∀ i, (N'.coeff i).vars ⊆ aux_sym_5967 z := fun i => by
    rw [h_step_42975]
    exact AuxNs3648.aux_subset_lem_167 _ z w hwz (AuxNs3648.aux_subset_lem_101 w c1) _ (h_step_16341 i).1
  have h_step_51766 : AuxNs5705 w (N'.coeff 0) := by
    rw [h_step_42975]
    exact h_step_12904
  have h_step_39137 : N'.natDegree ≤ auxDef_13698 δ := Polynomial.natDegree_map_le.trans h_step_52726
  have h_step_3042 : (N'.map (ev h_step_22741)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev h_step_22741).comp aux_sym_6794 = ev ξ := RingHom.ext fun P => h_step_6997 P
    rw [this]
    exact h_step_41804
  have h_step_13226 : mvpolyDef_114 aux_sym_5328 h_step_17050 ≠ 0 := by
    rw [aux_sym_799]
    exact h_step_52032
  obtain ⟨c, hc, aux_sym_10642, h_step_35430⟩ := hX1 F z δ h_step_22741 aux_sym_5328 m1 hδ aux_sym_9700 h_step_17050 h_step_21851 w hw (N'.coeff 0) h_step_51766
    (h_step_37321 0) h_step_13226 h_step_9632
  obtain ⟨aux_sym_8204, h_step_22719, hPdeg, h_step_9857, h_step_53092, hcop⟩ := hX2 F y q z δ h_step_22741 aux_sym_5328 aux_sym_2328 m1 hδ hS1 aux_sym_9700 h_step_17050 h_step_21851
    w hw (N'.coeff 0) h_step_51766 (h_step_37321 0) c hc h_step_13226 aux_sym_10642 (fun nu π hp h0 => (h_step_35430 nu π hp h0).2)
  have h_step_3431 : aux_sym_8204.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg aux_sym_8204.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have h_step_43779 : aux_sym_1060 aux_sym_8204.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => aux_sym_1060 (aux_sym_8204.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ aux_sym_8204.natDegree)).trans h_step_9857
  obtain ⟨α, β', h_step_7199, h_step_52520, h_step_49532, h_step_18439, h_step_7792, h_step_21679, h_step_42888, h_step_26521, h_step_29713, h_step_1842⟩ :=
    h_step_31342 z δ w hw hδ (N'.coeff 0) aux_sym_8204.leadingCoeff h_step_51766 (h_step_37321 0) (h_step_22526 0) (h_step_22719 _) h_step_3431
      h_step_43779 hcop
  have h_step_41692 : aux_decl_932 aux_sym_8204 h_step_22741 ((q 0 - y 0) ^ auxDef_7947 δ) (aeval (auxDef_2825 y q) (sumDef_144 (auxDef_7947 δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ auxDef_7947 δ = aeval h_step_22741 ((bind₁ aux_sym_5328 auxDef_1531) ^ auxDef_7947 δ) := by
      rw [map_pow, AuxNs3648.aux_lem_28924 h_step_22741 _ aux_sym_5328 aux_sym_2961, AuxNs3648.aeval_eq_lem_137]
    have e2 : aeval (auxDef_2825 y q) (sumDef_144 (auxDef_7947 δ) c) = aeval h_step_22741 (bind₁ aux_sym_5328 (sumDef_144 (auxDef_7947 δ) c)) :=
      (AuxNs3648.aux_lem_28924 h_step_22741 _ aux_sym_5328 aux_sym_2961 _).symm
    rw [e1, e2, AuxNs3648.aux_lem_15212]
    apply AuxNs3648.transfer h_step_21851
    rw [← AuxNs3648.aux_lem_15212, map_pow, ← AuxNs3648.aeval_eq_lem_112]
    exact h_step_53092

  have h_step_15178 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (h_step_22741 i) ≤ 1 := by
    intro w' hy' hq' i
    exact AuxNs3648.aeval_le_lem_7 w' ξ (h_step_11752 w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.aux_sym_2850 K, Core.AuxNs272 w' y q T) → ∀ T', 1 ≤ T' →
      T' + auxDef_7947 δ ≤ Core.aux_sym_2850 K → ∀ w' ∈ S,
      Core.numberFieldDef_19 w' (((polyFinsetCoeffDef_11 aux_sym_5328 (auxDef_7947 δ) T' c N' aux_sym_8204 α β').map (ev h_step_22741)).eval (q 0 - y 0)) ≤
        Core.numberFieldDef_19 w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' h_step_9608 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact h_step_539 F w' y q h_step_22741 aux_sym_5328 aux_sym_2961 (h_step_15178 w' hy' hq') (auxDef_7947 δ) T' c N' aux_sym_8204 α β' ht h_step_3042 h_step_41692
      (h_step_12567 F w' y q (auxDef_7947 δ) T' c hT' ht (hSt w' hw' _ h_step_9608))
  have h_step_20875 : 1 + auxDef_7947 δ ≤ δ ^ 29 := by
    unfold auxDef_7947
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := h_step_47362 28
    omega
  have h_step_13531 : aux_sym_8204.natDegree ≤ δ ^ 43 := by
    have := hPdeg aux_sym_8204.natDegree le_rfl
    omega
  by_cases h_step_5615 : (α * N'.coeff 0 + β' * aux_sym_8204.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp h_step_5615
    set nb : ℤ := (α * N'.coeff 0 + β' * aux_sym_8204.leadingCoeff).coeff 0 with h_step_72
    have hnb : nb ≠ 0 := by
      intro h
      apply h_step_49532
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + auxDef_7947 δ).factorial ^ aux_sym_8204.natDegree : ℕ) : ℤ) * nb with h_step_23536
    have aux_sym_1930 : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have h_step_36023 : (polyFinsetCoeffDef_11 aux_sym_5328 (auxDef_7947 δ) 1 c N' aux_sym_8204 α β').coeff 0 = C n0 := by
      rw [AuxNs3648.poly_coeff_lem_20, hC, h_step_23536, map_mul]
    have aux_sym_9572 : 1 + auxDef_7947 δ ≤ Core.aux_sym_2850 K := h_step_20875.trans (h_step_22929 29 (by norm_num))
    have hI := h_step_33167 F S h_step_22741 (q 0 - y 0) (polyFinsetCoeffDef_11 aux_sym_5328 (auxDef_7947 δ) 1 c N' aux_sym_8204 α β') n0 aux_sym_1930 h_step_36023
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨h_step_15178 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl aux_sym_9572 w' hw'
        rwa [pow_one] at h)
    have h_step_44529 : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := h_step_1842
      rw [hC, AuxNs4928.mvpoly_eq_lem_60] at h
      exact h
    have h_step_34820 : (1 + auxDef_7947 δ).factorial ≤ 2 ^ ((1 + auxDef_7947 δ) * (1 + auxDef_7947 δ)) := by
      calc (1 + auxDef_7947 δ).factorial ≤ (1 + auxDef_7947 δ) ^ (1 + auxDef_7947 δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + auxDef_7947 δ)) ^ (1 + auxDef_7947 δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + auxDef_7947 δ) * (1 + auxDef_7947 δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + auxDef_7947 δ) * (1 + auxDef_7947 δ) * aux_sym_8204.natDegree + δ ^ 1530 ≤ Core.aux_sym_2850 K := by
      have h1 : (1 + auxDef_7947 δ) * (1 + auxDef_7947 δ) * aux_sym_8204.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul h_step_20875 h_step_20875) h_step_13531
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact aux_sym_5406 _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := h_step_47362 1530
      exact le_trans (by omega) (h_step_22929 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + auxDef_7947 δ) * (1 + auxDef_7947 δ) * aux_sym_8204.natDegree + δ ^ 1530) := by
      rw [h_step_23536, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h_step_34820 _) h_step_44529
    rw [← Finset.sum_div] at hI ⊢
    exact AuxNs3648.le_of_log_lem_57 _ _ _ _ n0 _ (Core.aux_sym_2850 K) hI hn hE aux_sym_1930 h_step_8519 h_step_21006 h_step_30515
  have h_step_7092 : 0 < (α * N'.coeff 0 + β' * aux_sym_8204.leadingCoeff).totalDegree := Nat.pos_of_ne_zero h_step_5615
  obtain ⟨T', aux_sym_1531, hD0, hT', h_step_20667, aux_sym_4831, h_step_13544, h_step_15110, h_step_33608, h_step_37224, h_step_52286⟩ :=
    h_step_10508 F y q z δ K h_step_22741 aux_sym_5328 aux_sym_2328 m1 hK h_step_42362 hS1 w hw c1 hc1 c N' aux_sym_8204 α β' hc h_step_51766 h_step_39137
      (fun i => ⟨h_step_3239 i, h_step_37321 i, h_step_22526 i⟩) h_step_22719 hPdeg h_step_9857 h_step_7199 h_step_52520 h_step_7792 h_step_21679 h_step_26521 h_step_29713
      h_step_18439 h_step_7092 h_step_42888 h_step_3042
  right; right
  intro S hSt
  have h_step_47592 : (bind₁ (auxDef_696 w c1) aux_sym_4831).totalDegree ≤ aux_sym_1531 := by
    rw [(aux_sym_4735 aux_sym_4831).2.1]
    exact h_step_33608
  have h_step_43128 : bind₁ (auxDef_696 w c1) aux_sym_4831 ≠ 0 := by
    intro h
    apply h_step_13544
    rw [← AuxNs3648.aux_eq_lem_3596 h_step_4991 w c1 aux_sym_4831, h, map_zero]
  have h_step_35796 : (bind₁ (auxDef_696 w c1) aux_sym_4831).vars ⊆ aux_sym_5967 z :=
    AuxNs3648.aux_subset_lem_167 _ z w hwz (AuxNs3648.aux_subset_lem_10 w c1) _ h_step_15110
  have aux_sym_1515 : aeval ξ (bind₁ (auxDef_696 w c1) aux_sym_4831) = aeval h_step_22741 aux_sym_4831 := AuxNs3648.aeval_eq_lem_101 ξ w c1 aux_sym_4831
  have aux_sym_8036 : aeval ξ (bind₁ (auxDef_696 w c1) aux_sym_4831) ≠ 0 := h_step_17875 _ h_step_43128 h_step_35796 h_step_37224
  have h_step_50869 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_step_9608 : T' + auxDef_7947 δ ≤ Core.aux_sym_2850 K := by
    have h1 : auxDef_7947 δ ≤ δ ^ 673 := by
      unfold auxDef_7947
      exact aux_sym_5406 _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := h_step_47362 673
    exact le_trans (by omega) (h_step_22929 674 (by norm_num))
  have h_step_2522 : ∀ w' ∈ S, Core.numberFieldDef_19 w' (aeval ξ (bind₁ (auxDef_696 w c1) aux_sym_4831)) ≤
      Core.numberFieldDef_19 w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [aux_sym_1515]
    exact h_step_52286 w' (h_step_15178 w' hy' hq') (hR S hSt T' h_step_50869 h_step_9608 w' hw')
  have h5 := aux_lem_22446 F y q ξ δ lam mu hS.2.1 hS.2.2.1 K aux_sym_1531 T' _ S hK1 h_step_42362 hD0 hT' h_step_47592 h_step_37224
    aux_sym_8036 h_step_2522
  have h_step_8675 : 2 * aux_sym_318 δ ≤ Core.aux_sym_2850 K := by
    unfold aux_sym_318
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := h_step_47362 20000
    exact h.trans (h_step_22929 20001 (by norm_num))
  have h_step_35027 : 2 * (aux_sym_318 δ : ℝ) ≤ (Core.aux_sym_2850 K : ℝ) := by exact_mod_cast h_step_8675
  linarith


theorem aux_lem_5030 (h_step_38661 : aux_sym_8266.M.AuxNs693) (hX2 : aux_sym_5471) (h_step_10508 : numberFieldMvpolyPolyDef_18) : aux_sym_6276 :=
  aux_lem_18160 aux_sym_8266.E.aux_lem_19436 aux_sym_8266.E.aux_lem_26525 aux_sym_8266.E.aux_lem_26865 aux_sym_8266.E.aux_lem_27170 aux_sym_8266.E.aux_lem_24465
    aux_sym_8266.X.aux_lem_17302 aux_sym_8266.X.aux_lem_4171 aux_sym_8266.X.aux_lem_26689 aux_sym_8266.M.aux_lem_15849 aux_sym_8266.M.aux_lem_10836 h_step_38661
    aux_sym_8266.X.aux_lem_7309 hX2 aux_sym_8266.X.aux_lem_6195 aux_sym_8266.X.aux_lem_1785 aux_sym_8266.X.aux_lem_25808 h_step_10508

end aux_sym_8266.X
