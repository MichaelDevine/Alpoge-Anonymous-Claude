import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs1321

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

noncomputable section

theorem eq_of_complex_lem_947 {l : ℂ} (Λ : AuxNs420 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_18 z (Fin.castAdd 4 i) = Λ.aux_decl_281 i (z i) := by
  rw [AuxNs420.aux_sym_18, Fin.addCases_left]

theorem eq_of_complex_lem_159 {l : ℂ} (Λ : AuxNs420 l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_18 z (Fin.natAdd 4 i) = Λ.complexDef_3 i (z i) := by
  rw [AuxNs420.aux_sym_18, Fin.addCases_right]

theorem eval_of_complex_lem_2 (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (aux_sym_1134 L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [aux_sym_1134, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem poly_of_complex_lem_5 (L : PeriodPair) (c : ℂ) : (aux_sym_1134 L c).Monic := by
  unfold aux_sym_1134
  monicity!

theorem poly_le_of_complex_lem_6 (L : PeriodPair) (c : ℂ) : (aux_sym_1134 L c).natDegree ≤ 3 := by
  unfold aux_sym_1134
  compute_degree

theorem of_poly_complex_lem_26 (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 aux_sym_1252 : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval aux_sym_1252 = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ aux_sym_1252) (h23 : r2 ≠ aux_sym_1252) : P.Separable := by
  have aux_sym_8036 : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {aux_sym_1252} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {aux_sym_1252} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots aux_sym_8036]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {aux_sym_1252} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits aux_sym_8036 (IsAlgClosed.splits P), ← heq]
  exact hnd

def aux_sym_8482 (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem aux_lem_11376 (L : PeriodPair) (a b : ℚ) :
    aux_sym_8482 L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem aux_lem_496 (L : PeriodPair) (a b a' b' : ℚ) :
    aux_sym_8482 L a b - aux_sym_8482 L a' b' = aux_sym_8482 L (a - a') (b - b') := by
  simp only [aux_sym_8482]
  push_cast
  ring

theorem aux_eq_zero_lem_606 (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (aux_sym_8482 L a b) = 0 := by
  have h2 : aux_sym_8482 L (2 * a) (2 * b) ∈ L.lattice := (aux_lem_11376 L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (aux_sym_8482 L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (aux_sym_8482 L a b) ⟨_, h2⟩
  have e : aux_sym_8482 L a b - aux_sym_8482 L (2 * a) (2 * b) = -aux_sym_8482 L a b := by
    simp only [aux_sym_8482]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (aux_sym_8482 L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem of_complex_lem_516 (hinj : weierstrassComplexDef_14) (L : PeriodPair) (c : ℂ) : (aux_sym_1134 L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (aux_sym_1134 L c).eval (PeriodPair.weierstrassP L (aux_sym_8482 L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [eval_of_complex_lem_2 L c _ (fun h => hn ((aux_lem_11376 L a b).1 h)), aux_eq_zero_lem_606 L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (aux_sym_8482 L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (aux_sym_8482 L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (aux_sym_8482 L a b) (aux_sym_8482 L a' b') (fun h => hn ((aux_lem_11376 L a b).1 h))
      (fun h => hn' ((aux_lem_11376 L a' b').1 h)) (by linear_combination heq)
      (by rw [aux_eq_zero_lem_606 L a b ha hb, aux_eq_zero_lem_606 L a' b' ha' hb'])
    rw [aux_lem_496, aux_lem_11376] at h
    exact hd h
  exact of_poly_complex_lem_26 _ (poly_of_complex_lem_5 L c) (poly_le_of_complex_lem_6 L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem eq_of_complex_lem_927 {l : ℂ} (Λ : AuxNs420 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 v (aux_sym_1878 i) = v i • (2 * aux_sym_5721 i) := by
  simp only [AuxNs420.aux_sym_3308, AuxNs420.aux_sym_2286, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_1878,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem poly_aeval_eq_of_complex_lem_6 {l : ℂ} (Λ : AuxNs420 l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 v (aux_sym_5721 i) = v i • Polynomial.aeval (aux_sym_1878 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) := by
  simp only [AuxNs420.aux_sym_3308, AuxNs420.aux_sym_2286, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, aux_sym_5721,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end aux_sym_8266.aux_sym_6392.AuxNs1321

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs1321 aux_sym_8266.aux_sym_6392.Z

theorem aux_lem_27066 : aux_sym_8266.aux_sym_6392.Z.auxDef_10614 := by
  intro l Λ z hz b hb
  have hle : aux_decl_554 Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.aux_sym_18 z)).toRingHom := by
    rw [aux_decl_554, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.aux_sym_7739 i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [aux_sym_1878, aux_sym_5721, MvPolynomial.aeval_X, eq_of_complex_lem_947, eq_of_complex_lem_159, Polynomial.coe_aeval_eq_eval,
      AuxNs420.aux_sym_3081, AuxNs420.aux_decl_281, AuxNs420.complexDef_3]
    rw [eval_of_complex_lem_2 _ _ _ hzi]
    ring
  exact hle hb

theorem aux_lem_22752 : aux_sym_8266.aux_sym_6392.Z.complexDef_337 := by
  intro hinj l Λ i
  exact of_complex_lem_516 hinj _ _

theorem aux_lem_3660 : aux_sym_8266.aux_sym_6392.Z.mvpolyIdealComplexDef_10 := by
  intro hinj l Λ p hp h_step_17468 i c hxc v aux_sym_6589
  by_contra h_step_41242
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have h_step_56113 : Function.Injective (algebraMap ℂ (aux_sym_7951 ⧸ p)) := (algebraMap ℂ (aux_sym_7951 ⧸ p)).injective
  have hx : π (aux_sym_1878 i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.aux_sym_3308 v (aux_sym_1878 i) ∈ p := by
    have := aux_sym_6589 _ hxc
    simpa using this
  have hy : aux_sym_5721 i ∈ p := by
    rw [eq_of_complex_lem_927] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : aux_sym_7951 ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (h_step_56113 (h.trans (map_zero _).symm)) (mul_ne_zero h_step_41242 two_ne_zero)
    · exact h
  have aux_sym_398 : ∀ P : Polynomial ℂ, π (Polynomial.aeval (aux_sym_1878 i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.aux_sym_3081 i).eval c = 0 := by
    have hc : aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i) ∈ p := h_step_17468 (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, aux_sym_398] at hc
    apply h_step_56113
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.aux_sym_3081 i)).eval c = 0 := by
    have hd := aux_sym_6589 _ hy
    rw [poly_aeval_eq_of_complex_lem_6, hπ, map_smul, aux_sym_398, Algebra.smul_def, ← map_mul] at hd
    have := h_step_56113 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h_step_41242
    · exact h
  have hs := (aux_lem_22752 hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end aux_sym_8266.aux_sym_6392
