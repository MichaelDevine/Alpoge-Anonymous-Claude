import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.General.AuxLemmas480
import Proofs.MvPolynomial.MvpolyPolyRingHomLt
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly46
import Proofs.MvPolynomial.MvpolyPolyFinsetEq
import Proofs.MvPolynomial.MvpolyFinsetCardLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3452

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

theorem aux_lem_32154 (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((auxDef_13698 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      auxDef_3150 z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have aux_sym_5488 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_step_26893 : 1 ≤ d := by omega
  have hk : auxDef_13698 d ≤ d ^ 14 := by
    unfold auxDef_13698 aux_sym_7793
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h_step_54714 : auxDef_13698 d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold auxDef_13698 aux_sym_7793
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have h_step_45654 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have h_step_42554 : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have h_step_36383 : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have h_step_3933 : auxDef_11546 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold auxDef_11546
    have h1 : (auxDef_13698 d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left h_step_54714 z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : auxDef_13698 d + 1 ≤ d ^ 14 := by
      unfold auxDef_13698 aux_sym_7793
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_step_36383 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have aux_sym_10106 : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right h_step_26893 (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : auxDef_3150 z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold auxDef_3150
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * auxDef_13698 d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right h_step_26893 (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul h_step_3933 (Nat.add_le_add h1 h_step_3933)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := aux_le_lem_3496 aux_sym_5488 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (aux_le_lem_3496 (h_step_36383.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have aux_sym_514 : auxDef_13698 d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := aux_le_lem_3496 aux_sym_5488 14
    have : auxDef_13698 d + 1 ≤ 2 ^ (d * 14) := by
      have h_step_8262 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : auxDef_13698 d < d ^ 14 := by
        unfold auxDef_13698 aux_sym_7793
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact aux_le_lem_7627 this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((auxDef_13698 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        auxDef_3150 z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul aux_sym_514 (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right h_step_26893 (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right h_step_26893 (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right h_step_26893 (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem aux_le_lem_332 (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + auxDef_13698 d ≤ d ^ 43 := by
  have hk : auxDef_13698 d ≤ d ^ 14 := by
    unfold auxDef_13698 aux_sym_7793
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem aeval_eq_lem_81 {aux_sym_9700 : Type} [Field aux_sym_9700] (lam : Fin 10 → aux_sym_703) (η : Fin 10 → aux_sym_9700) :
    aeval η (bind₁ lam auxDef_1531) = mvpolyDef_114 lam η := by
  rw [aeval_bind₁]
  simp [auxDef_1531, mvpolyDef_290, auxDef_2734, mvpolyDef_114, mvpolyAevalDef_71, auxDef_2285]

theorem aux_le_lem_6893 {aux_sym_9700 : Type} [Field aux_sym_9700] (v : AddValuation aux_sym_9700 (WithTop ℤ)) (a b : aux_sym_9700)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨aux_sym_1352, aux_sym_8713⟩ := aux_sym_8266.G.IntermediateFieldDerivationNs33.aux_sym_12 v hb
  have aux_sym_8036 : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := aux_sym_8266.G.IntermediateFieldDerivationNs33.aux_sym_12 v aux_sym_8036
  have ha : v a = ((m + aux_sym_1352 : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, aux_sym_8713]; rfl
  rw [hm] at h
  rw [aux_sym_8713, ha] at hab
  have h1 : aux_sym_1352 ≤ m + aux_sym_1352 := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem eq_zero_of_ring_hom_lem_9 {M aux_sym_9700 : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field aux_sym_9700] (E : M →+* aux_sym_9700) (x : M) (hx : x ≠ 0) (h_step_9502 : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx h_step_9502
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, h_step_52888⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, h_step_52888⟩

theorem aux_eq_lem_12461 {aux_sym_9700 : Type} [Field aux_sym_9700] (a u v : aux_sym_9700) (aux_sym_6589 : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end aux_sym_8266.X.AuxNs3452

namespace aux_sym_8266.X

open MvPolynomial aux_sym_8266.G aux_sym_8266.E aux_sym_8266.X.AuxNs3452

theorem aux_lem_11579 : aux_sym_8266.X.aux_sym_5471 := by
  intro F _ _ y q z δ ξ lam mu m hδ hS aux_sym_9700 _ _ η hG w hw aux_sym_3759 h_step_38770 h_step_55743 c hc ht aux_sym_6589 aux_sym_1515
  classical
  obtain ⟨hz, hLP, -, h_step_4223, -⟩ := hS
  obtain ⟨-, hAI, -, h_step_11881, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ aux_sym_1060 (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, h_step_51652, h_step_35170, h_step_48820⟩ := mvpoly_le_lem_354 δ c hδ hc lam hl
  obtain ⟨b, h_step_8747, hb, A, -, hrel⟩ := aux_sym_8266.E.aux_lem_8771 z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (auxDef_1531 ^ auxDef_7947 δ)) (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) h_step_4223 hud h_step_35170 h_step_51652 h_step_48820
  have h_step_44746 : ∑ i : Fin (auxDef_13698 δ + 1), aeval η (b i) * (mvpolyDef_114 lam η ^ auxDef_7947 δ) ^ (auxDef_13698 δ - i.val) *
      (aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, aeval_eq_lem_81] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [h_step_11881 j (Finset.mem_filter.1 hj).2, mul_zero]
  have h_step_23559 : ∀ i, ∃ b' : MvPolynomial (aux_sym_8288 z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using h_step_23559
  set aux_sym_10153 := mvpolyDef_114 lam η ^ auxDef_7947 δ with h_step_22072
  set aux_sym_4028 := aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)) with h_step_51869
  have h_step_23450 : ∀ i, (aux_sym_3101 z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_sym_3101, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (aux_sym_8288 z) ℤ := fun n =>
    if h : n ≤ auxDef_13698 δ then b' ⟨auxDef_13698 δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (aux_sym_8288 z) ℤ) :=
    ∑ n ∈ Finset.range (auxDef_13698 δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have h_step_23348 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have h_step_7436 : ∀ i : Fin (auxDef_13698 δ + 1), B' (auxDef_13698 δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have h_step_30991 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_8747
    intro h
    have h1 := h_step_23348 (auxDef_13698 δ - i.val)
    rw [h, Polynomial.coeff_zero, h_step_7436] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have h_step_39682 : aux_sym_4028 ^ auxDef_13698 δ * (χ.map (aux_sym_3101 z η).toRingHom).eval (aux_sym_10153 / aux_sym_4028) =
      ∑ n ∈ Finset.range (auxDef_13698 δ + 1), (aux_sym_3101 z η).toRingHom (B' n) * aux_sym_10153 ^ n * aux_sym_4028 ^ (auxDef_13698 δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact aux_eq_lem_12461 _ aux_sym_10153 aux_sym_4028 aux_sym_6589 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h_step_10244 : ∑ n ∈ Finset.range (auxDef_13698 δ + 1),
      (aux_sym_3101 z η).toRingHom (B' n) * aux_sym_10153 ^ n * aux_sym_4028 ^ (auxDef_13698 δ - n) =
      ∑ i : Fin (auxDef_13698 δ + 1), aeval η (b i) * aux_sym_10153 ^ (auxDef_13698 δ - i.val) * aux_sym_4028 ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show auxDef_13698 δ + 1 - 1 - i.val = auxDef_13698 δ - i.val by omega, h_step_7436, h_step_23450,
      show auxDef_13698 δ - (auxDef_13698 δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (aux_sym_3101 z η).toRingHom).eval (aux_sym_10153 / aux_sym_4028) = 0 := by
    have h := h_step_39682.trans (h_step_10244.trans h_step_44746)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ aux_sym_6589)
  obtain ⟨P, hPirr, h_step_55125, h_step_28059⟩ := eq_zero_of_ring_hom_lem_9
    ((Polynomial.evalRingHom (aux_sym_10153 / aux_sym_4028)).comp (Polynomial.mapRingHom (aux_sym_3101 z η).toRingHom)) χ h_step_30991
    (by simpa using hχφ)
  have h_step_34380 : (P.map (aux_sym_3101 z η).toRingHom).eval (aux_sym_10153 / aux_sym_4028) = 0 := by simpa using h_step_28059
  have h_step_20251 := aux_injective_lem_293 z η hAI
  have h_step_38688 : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at h_step_34380
    have h2 : P.coeff 0 = 0 := h_step_20251 (by rw [map_zero (aux_sym_3101 z η)]; exact h_step_34380)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let aux_sym_1450 : MvPolynomial (aux_sym_8288 z) ℤ →+* aux_sym_703 := (rename (Subtype.val : aux_sym_8288 z → Fin 10)).toRingHom
  have h_step_25996 : Function.Injective aux_sym_1450 := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, aux_sym_1450 p = rename Subtype.val p := fun p => rfl
  set aux_sym_8204 := P.map aux_sym_1450 with h_step_17772
  have h_step_14407 : ∀ n, aux_sym_8204.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [h_step_17772, Polynomial.coeff_map]; rfl
  have h_step_11692 : aux_sym_8204.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective h_step_25996 P
  set f := (finSuccEquiv ℤ 10).symm aux_sym_8204 with h_step_21895
  set h_step_37312 := (finSuccEquiv ℤ 10).symm (χ.map aux_sym_1450) with h_step_35799
  have hff : finSuccEquiv ℤ 10 f = aux_sym_8204 := AlgEquiv.apply_symm_apply _ _
  have h_step_28283 : finSuccEquiv ℤ 10 h_step_37312 = χ.map aux_sym_1450 := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ h_step_37312 := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd aux_sym_1450 h_step_55125)
  have h_step_2544 : h_step_37312 ≠ 0 := by
    intro h
    apply h_step_30991
    apply Polynomial.map_injective aux_sym_1450 h_step_25996
    rw [Polynomial.map_zero, ← h_step_28283, h, map_zero]
  have h_step_15854 : ∀ n, (χ.map aux_sym_1450).coeff n =
      if h : n ≤ auxDef_13698 δ then b ⟨auxDef_13698 δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, h_step_23348]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero aux_sym_1450
  have h_step_55680 : h_step_37312.totalDegree ≤ δ ^ 43 := by
    apply mvpoly_le_of_coeff_lem_2 h_step_37312
    intro i hi
    rw [h_step_28283, h_step_15854] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨auxDef_13698 δ - i, by omega⟩).2.1
      have := aux_le_lem_332 δ hδ
      omega
    · exact absurd rfl hi
  have aux_sym_9153 := aux_sym_8266.G.aux_lem_4804 (δ ^ 43) f h_step_37312 h_step_2544 hdvd h_step_55680
  have h_step_38486 : ∀ n, aux_sym_1060 ((χ.map aux_sym_1450).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * auxDef_3150 z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [h_step_15854]
    split_ifs with h
    · refine (card_le_of_coeff_lem _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact aux_le_lem_8643 _ _ (hb _).2.1
    · simp [aux_sym_1060]
  have h_step_37897 : (χ.map aux_sym_1450).natDegree ≤ auxDef_13698 δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [h_step_15854, dif_neg (by omega)]
  have h_step_19089 : aux_sym_1060 h_step_37312 ≤ (auxDef_13698 δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * auxDef_3150 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [poly_finset_eq_of_mvpoly_lem_2 h_step_37312, h_step_28283]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map aux_sym_1450).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * auxDef_3150 z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => h_step_38486 n
      _ = ((χ.map aux_sym_1450).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * auxDef_3150 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have aux_sym_706 : f ≠ 0 := fun h => h_step_2544 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have h_step_9345 : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => h_step_2544 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain aux_sym_706 hg0
    rw [← hg] at this
    omega
  obtain ⟨h_step_1023, h_step_45803⟩ := exists_rename_eq_of_vars_subset_range aux_sym_3759 (Subtype.val : aux_sym_8288 z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := h_step_38770.1.1 hj
      simp only [aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700),
      aux_sym_8266.G.algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) v π → 0 < v (aux_sym_3101 z η h_step_1023) → 0 ≤ v (aux_sym_10153 / aux_sym_4028) := by
    intro v π hvp hpos
    have e : aux_sym_3101 z η h_step_1023 = aeval η aux_sym_3759 := by rw [← h_step_45803, aux_sym_3101, aeval_rename]; rfl
    rw [e] at hpos
    exact aux_le_lem_6893 v aux_sym_10153 aux_sym_4028 aux_sym_6589 (aux_sym_1515 v π hvp hpos)
  have hcop := mvpoly_of_poly_eval_lem z η w hw hAI hfin P hPirr h_step_38688 (aux_sym_10153 / aux_sym_4028) h_step_34380 h_step_1023 hN'
  refine ⟨aux_sym_8204, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [h_step_14407] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [aux_sym_5967, j.2]
  · intro n hn
    by_cases hc0 : aux_sym_8204.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : aux_sym_8204.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← poly_finset_eq_of_mvpoly_lem_2 f]
    refine aux_sym_9153.trans ((Nat.mul_le_mul_left _ h_step_19089).trans (aux_lem_32154 δ z hδ hz))
  · unfold aux_decl_932
    rw [h_step_11692]
    have h1 : aux_sym_4028 ^ P.natDegree * (P.map (aux_sym_3101 z η).toRingHom).eval (aux_sym_10153 / aux_sym_4028) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (aux_sym_8204.coeff n) * aux_sym_10153 ^ n * aux_sym_4028 ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [aux_eq_lem_12461 _ aux_sym_10153 aux_sym_4028 aux_sym_6589 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), h_step_14407]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_sym_3101, aeval_rename]
      rfl
    rw [← h1, h_step_34380, mul_zero]
  · rw [← h_step_45803, h_step_17772, Polynomial.leadingCoeff_map_of_injective h_step_25996]
    exact hcop

end aux_sym_8266.X
