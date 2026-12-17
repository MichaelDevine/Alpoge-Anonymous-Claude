module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly76
public import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank12
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.MvPolynomial.MvpolyFinsetCardLt

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs6844
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs986

variable {k : Type} [Field k] {r : ℕ}

private theorem aux_ne_zero_lem_465 {L : Type} [Field L] [Algebra k L] {n t N : ℕ}
    (d : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (R : Fin N → MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → L) (h_step_4486 : LinearIndependent L fun i l => aeval x (d i l))
    (hcard : ∀ (ι₀ : Type) [Fintype ι₀] (v : ι₀ → Fin (r + 1) → L), LinearIndependent L v →
      (∀ q m, ∑ l, aeval x (pderiv l (R m)) * v q l = 0) → Fintype.card ι₀ ≤ t)
    (aux_sym_1982 : t + 2 ≤ n) :
    ∃ m₁ m₂ i j, aeval x (∑ l, d i l * pderiv l (R m₁)) * aeval x (∑ l, d j l * pderiv l (R m₂)) -
      aeval x (∑ l, d j l * pderiv l (R m₁)) * aeval x (∑ l, d i l * pderiv l (R m₂)) ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  by_cases hA : ∀ m i, aeval x (∑ l, d i l * pderiv l (R m)) = 0
  · have h := hcard (Fin n) (fun i l => aeval x (d i l)) h_step_4486 fun i m => by
      have := hA m i
      simpa [map_sum, map_mul, mul_comm] using this
    simp at h
    omega
  push_neg at hA
  obtain ⟨m₀, p, hp⟩ := hA
  obtain ⟨c, h_step_12036⟩ : ∃ c : Fin n → L, ∀ i, c i = aeval x (∑ l, d i l * pderiv l (R m₀)) := ⟨_, fun _ => rfl⟩
  have hc : c p ≠ 0 := fun h => hp ((h_step_12036 p).symm.trans h)
  let W : {q // q ≠ p} → Fin n → L := fun q => Pi.single q.1 (c p) - Pi.single p (c q.1)
  have hW : ∀ q q' : {q // q ≠ p}, W q' q.1 = if q' = q then c p else 0 := fun q q' => by
    by_cases h : q' = q
    · subst h
      simp [W, q'.2.symm]
    · have h1 : q'.1 ≠ q.1 := fun e => h (Subtype.ext e)
      simp [W, Pi.single_apply, h, Ne.symm q.2, h1.symm]
  have h_step_44664 : LinearIndependent L W := by
    rw [Fintype.linearIndependent_iff]
    intro α hα q
    have h := congrFun hα q.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hW, Pi.zero_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.1 h).resolve_right hc
  let v : {q // q ≠ p} → Fin (r + 1) → L := fun q l => ∑ i, W q i * aeval x (d i l)
  have h_step_50135 : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have h1 : ∑ i, (∑ q, β q * W q i) • (fun l => aeval x (d i l)) = 0 := by
      funext l
      have := congrFun hβ l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this ⊢
      rw [← this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 := Fintype.linearIndependent_iff.1 h_step_4486 _ h1
    refine Fintype.linearIndependent_iff.1 h_step_44664 β ?_
    funext i
    simpa [Finset.sum_apply] using h2 i
  have h_step_2235 : ∀ q l, v q l = c p * aeval x (d q.1 l) - c q.1 * aeval x (d p l) := fun q l => by
    simp [v, W, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have h := hcard {q // q ≠ p} v h_step_50135 fun q m => by
    have hM := hcon m₀ m p q.1
    have e : ∑ l, aeval x (pderiv l (R m)) * v q l =
        c p * aeval x (∑ l, d q.1 l * pderiv l (R m)) - c q.1 * aeval x (∑ l, d p l * pderiv l (R m)) := by
      simp only [h_step_2235, map_sum, map_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, h_step_12036, h_step_12036]
    exact hM
  have : Fintype.card {q // q ≠ p} = n - 1 := by simp [Fintype.card_subtype_compl]
  omega

private theorem lt_of_derivation_lem_54 {K : Type} [Field K] [Algebra k K] {O : ValuationSubring K}
    (D₁ D₂ : Derivation k K K) {w u' : K} (hu' : O.valuation u' < 1) (h₁ : D₁ w ∈ O) (h₂ : D₂ w ∈ O)
    (h₁' : D₁ u' ∈ O) (h₂' : D₂ u' ∈ O) :
    O.valuation (D₁ (w * u') * D₂ u' - D₂ (w * u') * D₁ u') < 1 := by
  have e : D₁ (w * u') * D₂ u' - D₂ (w * u') * D₁ u' = u' * (D₁ w * D₂ u' - D₂ w * D₁ u') := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hmem : D₁ w * D₂ u' - D₂ w * D₁ u' ∈ O := sub_mem (mul_mem h₁ h₂') (mul_mem h₂ h₁')
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hmem)) hu'

private theorem aux_lem_29283 {G : ℕ → ℕ} (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {m : ℕ} (hm : 1 ≤ m) {a b : E.K}
    (ha : aux_sym_9536 m E.y a) (hb : aux_sym_9536 m E.y b) (aux_sym_989 : b ≠ 0) :
    aux_sym_9536 (G m) E.y (a / b) ∧ aux_sym_9536 (G m) E.y (1 + a / b) := by
  have hw : ∀ l, aux_sym_9536 m E.y (![a, b] l) := fun l => by fin_cases l <;> simpa
  have h2 : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
  have hX : ∀ l : Fin 2, aux_sym_388 m (X l : MvPolynomial (Fin 2) ℤ) := fun l =>
    ⟨by rw [totalDegree_X]; exact hm, (mvpoly_le_lem_101 l).trans (by omega)⟩
  have hS : aux_sym_388 m (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := by
    refine ⟨(totalDegree_add _ _).trans (max_le (hX 0).1 (hX 1).1), ?_⟩
    show mvpolyCoeffSumDef_22 _ ≤ _
    have := le_of_mvpoly_lem_175 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    have := mvpoly_le_lem_101 (σ := Fin 2) 0
    have := mvpoly_le_lem_101 (σ := Fin 2) 1
    omega
  have hb1 : aeval ![a, b] (X 1 : MvPolynomial (Fin 2) ℤ) = b := by simp
  have ha0 : aeval ![a, b] (X 0 : MvPolynomial (Fin 2) ℤ) = a := by simp
  refine ⟨(hR E m (Fin 2)).1 ![a, b] _ hw ⟨X 0, X 1, hX 0, hX 1, by rw [hb1]; exact aux_sym_989, ?_⟩,
    (hR E m (Fin 2)).1 ![a, b] _ hw ⟨X 0 + X 1, X 1, hS, hX 1, by rw [hb1]; exact aux_sym_989, ?_⟩⟩
  · rw [hb1, ha0]
    field_simp
  · rw [map_add, hb1, ha0]
    field_simp
    ring

end AuxNs6844

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs986 AuxNs5171 AuxNs6844 in
theorem aux_lem_27954 : AuxNs6844 := by
  intro G G' G'' aux_sym_5952 hJ' hT hC hL g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ h_step_13612 h_step_52148 aux_sym_6778 O hk hx h_step_28715
  obtain ⟨d, hd⟩ := aux_lem_25460 Φ hΛ
  have h_step_47354 : g ≤ G' g := by
    have := hJ'.1.2 g
    have := Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)
    omega
  obtain ⟨L, _, _, z, N, R, hspec, hm, h_step_25136, hR, htan, hF⟩ := AuxNs4442.aux_lem_30106 G G' G'' aux_sym_5952 hJ' hT hC hL Φ hΦ
    hb d hd O hk hx τ h_step_13612 (fun i => AuxNs4442.aux_sym_10705 h_step_47354 (h_step_52148 i)) h_step_28715
  by_contra hcon
  push_neg at hcon
  have hint : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ O := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx l)
  have h_step_51091 : ∀ i (p : MvPolynomial (Fin (r + 1)) k), Φ.D i (aeval (fun l => ξ l / ξ b) p) ∈ O := by
    intro i p
    rw [IntermediateFieldDerivationNs38.aeval_lem]
    refine sum_mem fun l _ => ?_
    simp only [smul_eq_mul, hd]
    exact mul_mem (hint _) (hint _)
  have h_step_10580 : ∀ (w : K) a, aux_sym_9536 (G'' g) (finsetDef_443 c U ξ T) w →
      aux_sym_9536 (G'' g) (finsetDef_443 c U ξ T) (1 + w) → w ∈ O → Φ.D a w ∈ O := by
    intro w a hw hw1 h_step_18087
    by_cases hinv : w⁻¹ ∈ O
    · exact hcon w a hw h_step_18087 hinv
    have hlt : O.valuation w < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff w).mpr h_step_18087) fun h =>
      hinv ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, h, inv_one]))
    have h1 : O.valuation (1 + w) = 1 := Valuation.map_one_add_of_lt _ hlt
    have h := hcon (1 + w) a hw1 (add_mem (one_mem O) h_step_18087)
      ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, h1, inv_one]))
    rwa [map_add, Derivation.map_one_eq_zero, zero_add] at h
  have h_step_31709 : 1 ≤ G'^[9] g := by
    have e : G'^[9] g = G' (G'^[8] g) := Function.iterate_succ_apply' G' 8 g
    have := hJ'.1.2 (G'^[8] g)
    have := Nat.one_le_pow (G'^[8] g + 2) (G'^[8] g + 2) (by omega)
    omega
  have hq : ∀ a a' : K, aux_sym_9536 (G'^[9] g) (finsetDef_443 c U ξ T) a →
      aux_sym_9536 (G'^[9] g) (finsetDef_443 c U ξ T) a' → a' ≠ 0 →
      aux_sym_9536 (G'' g) (finsetDef_443 c U ξ T) (a / a') ∧ aux_sym_9536 (G'' g) (finsetDef_443 c U ξ T) (1 + a / a') := by
    intro a a' ha ha' ha0
    obtain ⟨h1, h2⟩ := aux_lem_29283 hT.1.2.1 (AuxNs4442.auxDef_3569 hΦ) h_step_31709 ha ha' ha0
    exact ⟨AuxNs4442.aux_sym_10705 (AuxNs4442.aux_sym_3857 aux_sym_5952 hJ' g).2 h1,
      AuxNs4442.aux_sym_10705 (AuxNs4442.aux_sym_3857 aux_sym_5952 hJ' g).2 h2⟩
  have h_step_19501 : ∀ m₁ m₂ i j, O.valuation
      (Φ.D i (aeval (fun l => ξ l / ξ b) (R m₁)) * Φ.D j (aeval (fun l => ξ l / ξ b) (R m₂)) -
        Φ.D j (aeval (fun l => ξ l / ξ b) (R m₁)) * Φ.D i (aeval (fun l => ξ l / ξ b) (R m₂))) < 1 := by
    intro m₁ m₂ i j
    by_cases ha0 : aeval (fun l => ξ l / ξ b) (R m₁) = 0
    · simp [ha0]
    by_cases aux_sym_989 : aeval (fun l => ξ l / ξ b) (R m₂) = 0
    · simp [aux_sym_989]
    rcases O.mem_or_inv_mem (aeval (fun l => ξ l / ξ b) (R m₁) / aeval (fun l => ξ l / ξ b) (R m₂)) with hab | hab
    · obtain ⟨s1, s2⟩ := hq _ _ (hR m₁).1 (hR m₂).1 aux_sym_989
      have h := lt_of_derivation_lem_54 (Φ.D i) (Φ.D j) (hm _ (hR m₂).2) (h_step_10580 _ i s1 s2 hab) (h_step_10580 _ j s1 s2 hab)
        (h_step_51091 i _) (h_step_51091 j _)
      rwa [div_mul_cancel₀ _ aux_sym_989] at h
    · rw [inv_div] at hab
      obtain ⟨s1, s2⟩ := hq _ _ (hR m₂).1 (hR m₁).1 ha0
      have h := lt_of_derivation_lem_54 (Φ.D j) (Φ.D i) (hm _ (hR m₁).2) (h_step_10580 _ j s1 s2 hab) (h_step_10580 _ i s1 s2 hab)
        (h_step_51091 j _) (h_step_51091 i _)
      rw [div_mul_cancel₀ _ ha0] at h
      convert h using 2
      ring
  have hA : ∀ i m, aeval z (∑ l, d i l * pderiv l (R m)) = ∑ l, aeval z (pderiv l (R m)) * aeval z (d i l) := by
    intro i m
    simp [map_sum, map_mul, mul_comm]
  have aux_sym_6647 : ∀ m₁ m₂ i j, aeval z ((∑ l, d i l * pderiv l (R m₁)) * (∑ l, d j l * pderiv l (R m₂)) -
      (∑ l, d j l * pderiv l (R m₁)) * (∑ l, d i l * pderiv l (R m₂))) = 0 := by
    intro m₁ m₂ i j
    have h1 : ∀ p q : Fin N × Fin Φ.n, mvpolyCoeffSumDef_22 (X p * X q : MvPolynomial (Fin N × Fin Φ.n) ℤ) ≤ 1 := fun p q =>
      (le_of_mvpoly_lem_62 _ _).trans (by simpa using Nat.mul_le_mul (mvpoly_le_lem_101 p) (mvpoly_le_lem_101 q))
    have hB : aux_sym_388 2 (X (m₁, i) * X (m₂, j) - X (m₁, j) * X (m₂, i) : MvPolynomial (Fin N × Fin Φ.n) ℤ) := by
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · show mvpolyCoeffSumDef_22 _ ≤ 2 ^ 2
        have := le_of_mvpoly_lem_135 (X (m₁, i) * X (m₂, j) : MvPolynomial (Fin N × Fin Φ.n) ℤ) (X (m₁, j) * X (m₂, i))
        have := h1 (m₁, i) (m₂, j)
        have := h1 (m₁, j) (m₂, i)
        omega
    have h := hF _ hB (by simpa using h_step_19501 m₁ m₂ i j)
    rw [map_sub, map_mul, map_mul, hA, hA, hA, hA]
    simpa using h
  set J : Ideal (MvPolynomial (Fin (r + 1)) k) := RingHom.ker (aeval z : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)
    with h_step_5234
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have h_step_47790 : ∀ p, aeval (aux_sym_174 J) p = 0 ↔ aeval z p = 0 := fun p =>
    (aeval_iff_of_mvpoly_lem_13 J p).trans RingHom.mem_ker
  have h_step_26869 : AuxNs2546 k (fun l => ξ l / ξ b) (aux_sym_174 J) := fun q hq => (h_step_47790 q).2 (hspec q hq)
  have h_step_2570 := aux_sym_6778 (AuxNs2370 J) (aux_sym_174 J) h_step_26869 fun i => (h_step_47790 _).2 (h_step_25136 i)
  have hfin : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (aux_sym_174 J))) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans h_step_2570) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at h_step_2570
  have aux_sym_1982 : t + 2 ≤ Φ.n := by exact_mod_cast h_step_2570
  let φ : AuxNs2370 J →+* L := IsFractionRing.lift
    (g := (Ideal.kerLiftAlg (aeval z : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).toRingHom)
    (Ideal.kerLiftAlg_injective _)
  have hφ : ∀ p, φ (aeval (aux_sym_174 J) p) = aeval z p := fun p => by
    rw [aeval_eq_of_mvpoly_lem_198, IsFractionRing.lift_algebraMap]
    exact Ideal.kerLiftAlg_mk _ _
  have h_step_30894 : ∀ V : Fin (r + 1) → AuxNs2370 J,
      (∀ m, ∑ l, aeval (aux_sym_174 J) (pderiv l (R m)) * V l = 0) →
      ∀ s ∈ J, ∑ l, aeval (aux_sym_174 J) (pderiv l s) * V l = 0 := by
    intro V hV s hs
    apply φ.injective
    have h := htan (fun l => φ (V l)) (fun m => by simpa [map_sum, map_mul, hφ] using congrArg φ (hV m)) s
      (RingHom.mem_ker.mp hs)
    simpa [map_sum, map_mul, hφ] using h
  obtain ⟨m₁, m₂, i, j, aux_sym_8036⟩ := aux_ne_zero_lem_465 d R (aux_sym_174 J)
    (lin_indep_aeval_of_mvpoly_lem hρ Φ hΛ hb hd h_step_26869) (fun ι₀ _ v aux_sym_6589 hv' => by
      have h := intermediate_field_card_le_of_mvpoly_lem J v aux_sym_6589 fun q s hs => h_step_30894 (v q) (hv' q) s hs
      rw [ht] at h
      exact_mod_cast h) aux_sym_1982
  apply aux_sym_8036
  have h := (h_step_47790 _).2 (aux_sym_6647 m₁ m₂ i j)
  rwa [map_sub, map_mul, map_mul] at h

end AuxNs3019.AuxNs3294
