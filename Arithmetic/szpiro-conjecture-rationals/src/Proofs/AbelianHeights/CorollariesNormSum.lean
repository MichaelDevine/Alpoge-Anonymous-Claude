module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

namespace Corollaries

open Polynomial WeierstrassCurve

section h_step_hyp_58564

variable {k : Type} [Field k]

private noncomputable def normSumDef {B : Type} [CommRing B] [Algebra k B]
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → B) : B :=
  ∑ i, ∑ j, algebraMap k B (a i j) * v i * v j

private def abelianHeightsDef_492 (W : WeierstrassCurve k) : Fin 3 → Fin 3 → Fin 3 → k :=
  ![![![1, 0, -W.b₄], ![0, 0, -W.b₆], ![0, 0, -W.b₈]],
    ![![0, 0, W.b₂], ![2, 0, W.b₄], ![0, 0, W.b₆]],
    ![![0, 0, -4], ![0, 1, 0], ![0, 0, 0]]]

private lemma abelian_heights_eq_lem_494 {B : Type} [CommRing B] [Algebra k B]
    (W : WeierstrassCurve k) (v : Fin 3 → B) (i : Fin 3) :
    (addSubMap (W.baseChange B) i).eval v = normSumDef (abelianHeightsDef_492 W i) v := by
  fin_cases i <;>
    simp [addSubMap, normSumDef, abelianHeightsDef_492, Fin.sum_univ_three, baseChange, map_ofNat] <;>
    ring

private lemma abelian_heights_eq_lem_3200 (W : WeierstrassCurve k) (v : Fin 3 → k) (i : Fin 3) :
    (addSubMap W i).eval v = normSumDef (abelianHeightsDef_492 W i) v := by
  fin_cases i <;> simp [addSubMap, normSumDef, abelianHeightsDef_492, Fin.sum_univ_three] <;> ring

private lemma matrix_linear_eq_of_matrix_lem_84 {B : Type} [CommRing B] [Algebra k B] (a : Fin 3 → Fin 3 → k)
    (c : B) (v : Fin 3 → B) : normSumDef a (fun i => c * v i) = c ^ 2 * normSumDef a v := by
  simp only [normSumDef, Fin.sum_univ_three]
  ring

private lemma abelian_heights_eq_lem_2450 {B : Type} [CommRing B] [Algebra k B] (ξ : B)
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → k[X]) :
    aeval ξ (normSumDef a v) = normSumDef a (fun i => aeval ξ (v i)) := by
  simp [normSumDef, map_sum, map_mul]

private lemma nat_deg_le_lem_34 {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d) : (normSumDef a v).natDegree ≤ d + d := by
  unfold normSumDef
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [Polynomial.algebraMap_eq]
  exact natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (core_arithmetic_eq_lem_15176 i)) (core_arithmetic_eq_lem_15176 j)

private lemma coeff_eq_of_nat_deg_lem_20 {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (core_arithmetic_eq_lem_15176 : ∀ i, (v i).natDegree ≤ d) :
    (normSumDef a v).coeff (d + d) = normSumDef a (fun i => (v i).coeff d) := by
  unfold normSumDef
  simp only [finsetSum_coeff, Polynomial.algebraMap_eq, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_C_mul_le _ _).trans (core_arithmetic_eq_lem_15176 i)) (core_arithmetic_eq_lem_15176 j),
    coeff_C_mul]

private noncomputable def IsNatDegLePred2 (v : Fin 3 → k[X]) : ℕ :=
  max (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree

private lemma nat_deg_le_lem_296 (v : Fin 3 → k[X]) (i : Fin 3) :
    (v i).natDegree ≤ IsNatDegLePred2 v := by
  fin_cases i <;> simp [IsNatDegLePred2]

private lemma abelian_heights_eq_of_coeff_nat_deg_lem {v : Fin 3 → k[X]} {d : ℕ} (hle : ∀ i, (v i).natDegree ≤ d)
    (coeff_ne_zero_of_val_lem : ∃ i, (v i).coeff d ≠ 0) : IsNatDegLePred2 v = d := by
  refine le_antisymm (max_le (max_le (hle 0) (hle 1)) (hle 2)) ?_
  obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
  exact (le_natDegree_of_ne_zero hi).trans (nat_deg_le_lem_296 v i)

private lemma coeff_exists_lem_50 {v : Fin 3 → k[X]} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ∃ i, (v i).coeff (IsNatDegLePred2 v) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (v i).natDegree = IsNatDegLePred2 v := by
    unfold IsNatDegLePred2
    rcases max_choice (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree with h | h <;>
      rw [h]
    · rcases max_choice (v 0).natDegree (v 1).natDegree with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · exact ⟨2, rfl⟩
  by_cases h0 : v i = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
    simp only [Pi.zero_apply] at hj
    have hd : IsNatDegLePred2 v = 0 := by rw [← hi, h0, natDegree_zero]
    have hj0 : (v j).natDegree = 0 := Nat.le_zero.mp (hd ▸ nat_deg_le_lem_296 v j)
    refine ⟨j, ?_⟩
    have h := leadingCoeff_ne_zero.mpr hj
    rwa [leadingCoeff, hj0, ← hd] at h
  · refine ⟨i, ?_⟩
    have h := leadingCoeff_ne_zero.mpr h0
    rwa [leadingCoeff, hi] at h

private lemma coeff_nat_deg_ne_zero_of_coprime_lem_4 {N D : k[X]} (h : IsCoprime N D) :
    N.coeff (max N.natDegree D.natDegree) ≠ 0 ∨ D.coeff (max N.natDegree D.natDegree) ≠ 0 := by
  have core_arithmetic_eq_lem_15176 : (![N, D, 0] : Fin 3 → k[X]) ≠ 0 := by
    intro hz
    have hN : N = 0 := congrFun hz 0
    have hD : D = 0 := congrFun hz 1
    rw [hN, hD] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨i, hi⟩ := coeff_exists_lem_50 core_arithmetic_eq_lem_15176
  have IsPolyCoeffNatDegLePred6 : IsNatDegLePred2 ![N, D, 0] = max N.natDegree D.natDegree := by simp [IsNatDegLePred2]
  rw [IsPolyCoeffNatDegLePred6] at hi
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd (by simp) hi

private def idealCoprimeDef {B : Type} [CommRing B] (N D N' D' : B) : Fin 3 → B :=
  ![N * N', N * D' + D * N', D * D']

private lemma ideal_eq_of_coprime_lem_2 {N D N' D' : k[X]} (h : IsCoprime N D) (h' : IsCoprime N' D') :
    Ideal.span (Set.range (idealCoprimeDef N D N' D')) = ⊤ := by
  set I := Ideal.span (Set.range (idealCoprimeDef N D N' D'))
  have h0 : N * N' ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h1 : N * D' + D * N' ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have h2 : D * D' ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have r1 : N * D' ∈ I.radical := ⟨2, by
    rw [show (N * D') ^ 2 = N * D' * (N * D' + D * N') - D * D' * (N * N') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h0)⟩
  have r2 : D * N' ∈ I.radical := ⟨2, by
    rw [show (D * N') ^ 2 = D * N' * (N * D' + D * N') - N * N' * (D * D') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)⟩
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, e, hce⟩ := h'
  have one : (1 : k[X]) ∈ I.radical := by
    rw [show (1 : k[X]) = a * c * (N * N') + a * e * (N * D') + b * c * (D * N') +
        b * e * (D * D') by linear_combination (-(c * N' + e * D')) * hab - hce]
    exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.le_radical h0))
      (Ideal.mul_mem_left _ _ r1)) (Ideal.mul_mem_left _ _ r2))
      (Ideal.mul_mem_left _ _ (Ideal.le_radical h2))
  exact Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr one)

private lemma nat_deg_eq_of_coprime_lem_2 {N D N' D' : k[X]} (h : IsCoprime N D)
    (h' : IsCoprime N' D') : IsNatDegLePred2 (idealCoprimeDef N D N' D') =
      max N.natDegree D.natDegree + max N'.natDegree D'.natDegree := by
  set d := max N.natDegree D.natDegree
  set d' := max N'.natDegree D'.natDegree
  have hN : N.natDegree ≤ d := le_max_left _ _
  have hD : D.natDegree ≤ d := le_max_right _ _
  have hN' : N'.natDegree ≤ d' := le_max_left _ _
  have hD' : D'.natDegree ≤ d' := le_max_right _ _
  apply abelian_heights_eq_of_coeff_nat_deg_lem
  · intro i
    fin_cases i
    · exact natDegree_mul_le_of_le hN hN'
    · exact (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le_of_le hN hD') (natDegree_mul_le_of_le hD hN'))
    · exact natDegree_mul_le_of_le hD hD'
  · by_contra H
    push Not at H
    have e0 := H 0
    have e1 := H 1
    have e2 := H 2
    simp only [idealCoprimeDef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, coeff_add, coeff_mul_add_eq_of_natDegree_le hN hN',
      coeff_mul_add_eq_of_natDegree_le hN hD', coeff_mul_add_eq_of_natDegree_le hD hN',
      coeff_mul_add_eq_of_natDegree_le hD hD'] at e0 e1 e2
    rcases coeff_nat_deg_ne_zero_of_coprime_lem_4 h with hn | hn <;> rcases coeff_nat_deg_ne_zero_of_coprime_lem_4 h' with hn' | hn'
    · exact mul_ne_zero hn hn' e0
    · have : N'.coeff d' = 0 := (mul_eq_zero.mp e0).resolve_left hn
      rw [this, mul_zero, add_zero] at e1
      exact mul_ne_zero hn hn' e1
    · have : N.coeff d = 0 := (mul_eq_zero.mp e0).resolve_right hn'
      rw [this, zero_mul, zero_add] at e1
      exact mul_ne_zero hn hn' e1
    · exact mul_ne_zero hn hn' e2

private lemma ideal_eq_lem_356 {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : Ideal.span (Set.range T) = ⊤) :
    Ideal.span (Set.range fun i => normSumDef (abelianHeightsDef_492 W i) T) = ⊤ := by
  set J := Ideal.span (Set.range fun i => normSumDef (abelianHeightsDef_492 W i) T)
  have : (W.baseChange k[X]).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, T i ^ 4 ∈ J := by
    intro i
    rw [← addSubMapCoeff_condition (W.baseChange k[X]) T i]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    rw [abelian_heights_eq_lem_494]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hle : ⊤ ≤ J.radical := hT ▸ Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨4, deriv_coeff_nat_deg_le_lem_6 i⟩)
  exact Ideal.radical_eq_top.mp (top_le_iff.mp hle)

private lemma abelian_heights_eq_lem_2570 {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : T ≠ 0) :
    IsNatDegLePred2 (fun i => normSumDef (abelianHeightsDef_492 W i) T) = 2 * IsNatDegLePred2 T := by
  have hle : ∀ i, (T i).natDegree ≤ IsNatDegLePred2 T := nat_deg_le_lem_296 T
  rw [two_mul]
  refine abelian_heights_eq_of_coeff_nat_deg_lem (fun i => nat_deg_le_lem_34 hle) ?_
  have htop : (fun i => (T i).coeff (IsNatDegLePred2 T)) ≠ 0 := by
    obtain ⟨i, hi⟩ := coeff_exists_lem_50 hT
    exact fun h => hi (congrFun h i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (addSubMap_ne_zero W htop)
  refine ⟨i, ?_⟩
  rw [coeff_eq_of_nat_deg_lem_20 hle, ← abelian_heights_eq_lem_3200]
  simpa using hi

private lemma abelian_heights_eq_of_ideal_lem_4 {A S : Fin 3 → k[X]} (hA : Ideal.span (Set.range A) = ⊤)
    (hS : Ideal.span (Set.range S) = ⊤) (h : ∀ i j, A i * S j = A j * S i) :
    IsNatDegLePred2 A = IsNatDegLePred2 S := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hS ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range S))
  obtain ⟨e, he⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hA ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range A))
  have hA' : ∀ i, A i = (∑ j, c j * A j) * S i := by
    intro i
    calc A i = A i * ∑ j, c j * S j := by rw [hc, mul_one]
      _ = (∑ j, c j * A j) * S i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show A i * (c j * S j) = c j * (A i * S j) by ring, h i j]
        ring
  have hS' : ∀ i, S i = (∑ j, e j * S j) * A i := by
    intro i
    calc S i = S i * ∑ j, e j * A j := by rw [he, mul_one]
      _ = (∑ j, e j * S j) * A i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show S i * (e j * A j) = e j * (A j * S i) by ring, ← h i j]
        ring
  obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
    by_contra H
    push Not at H
    simp [H] at he
  have hlm : (∑ j, c j * A j) * (∑ j, e j * S j) = 1 := by
    refine mul_right_cancel₀ hi ?_
    rw [one_mul, mul_assoc, ← hS' i, ← hA' i]
  obtain ⟨r, hr, h_sum_eq_hyp_28⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hlm)
  have IsPolyCoeffNatDegLePred6 : ∀ i, (A i).natDegree = (S i).natDegree := by
    intro i
    rw [hA' i, ← h_sum_eq_hyp_28, natDegree_C_mul hr.ne_zero]
  simp only [IsNatDegLePred2, IsPolyCoeffNatDegLePred6]

private lemma abelian_heights_ne_zero_lem_320 {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} (hξ : Transcendental k ξ) {Q : (W.baseChange K).toAffine.Point} {N D : k[X]}
    (h : IsPolyPropPred10 ξ Q N D) :
    ∃ c : K, c ≠ 0 ∧ aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1 := by
  obtain ⟨hcop, heq⟩ := h
  have hinj := transcendental_iff_injective.mp hξ
  have h_eq_hyp_3928 : ¬ (N = 0 ∧ D = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hcop
  cases Q with
  | zero =>
    simp [Affine.Point.xRep] at heq
    have hD : D = 0 := hinj (by simpa using heq)
    refine ⟨aeval ξ N, fun hN => h_eq_hyp_3928 ⟨hinj (by simpa using hN), hD⟩, ?_, ?_⟩ <;>
      simp [Affine.Point.xRep, heq]
  | some hxy =>
    simp [Affine.Point.xRep] at heq
    refine ⟨aeval ξ D, fun hD => h_eq_hyp_3928 ⟨hinj ?_, hinj (by simpa using hD)⟩, ?_, ?_⟩
    · simp [← heq, hD]
    · simp [Affine.Point.xRep, ← heq, mul_comm]
    · simp [Affine.Point.xRep]

private lemma abelian_heights_eq_lem_184 {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} {Q R : (W.baseChange K).toAffine.Point} {N D N' D' : k[X]} {c c' : K}
    (hQ : aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1)
    (hR : aeval ξ N' = c' * R.xRep 0 ∧ aeval ξ D' = c' * R.xRep 1) (i : Fin 3) :
    aeval ξ (idealCoprimeDef N D N' D' i) = c * c' * Q.sym2x R i := by
  fin_cases i <;>
    simp [idealCoprimeDef, Affine.Point.sym2x_eq, hQ.1, hQ.2, hR.1, hR.2] <;> ring

end h_step_hyp_58564

public theorem abelian_heights_eq_lem_2086 : PolyNatDegStruct6 := by
  intro k K _ _ _ W hΔ ξ hξ Q R N D h0 h1 h2 h3
  classical
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨c0, hc0, e0⟩ := abelian_heights_ne_zero_lem_320 hξ h0
  obtain ⟨c1, hc1, e1⟩ := abelian_heights_ne_zero_lem_320 hξ h1
  obtain ⟨c2, norm_le_lem_26, e2⟩ := abelian_heights_ne_zero_lem_320 hξ h2
  obtain ⟨matrix_linear_eq_lem_12938, hc3, matrix_linear_eq_lem_9940⟩ := abelian_heights_ne_zero_lem_320 hξ h3
  obtain ⟨t, -, primeSpectrumIdealPrimeDef⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x Q R
  set T := idealCoprimeDef (N 0) (D 0) (N 1) (D 1)
  set S := idealCoprimeDef (N 2) (D 2) (N 3) (D 3)
  have h_eq_hyp_322 : ∀ i, aeval ξ (normSumDef (abelianHeightsDef_492 W i) T) =
      (c0 * c1) ^ 2 * t * (c2 * matrix_linear_eq_lem_12938)⁻¹ * aeval ξ (S i) := by
    intro i
    have hi : (addSubMap (W.baseChange K) i).eval (Q.sym2x R) =
        t * (Q + R).sym2x (Q - R) i := by
      have := congrFun primeSpectrumIdealPrimeDef i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [abelian_heights_eq_lem_2450, funext (abelian_heights_eq_lem_184 e0 e1), matrix_linear_eq_of_matrix_lem_84,
      ← abelian_heights_eq_lem_494, hi, abelian_heights_eq_lem_184 e2 matrix_linear_eq_lem_9940]
    field_simp
  have h_step_hyp_10702 : ∀ i j, normSumDef (abelianHeightsDef_492 W i) T * S j =
      normSumDef (abelianHeightsDef_492 W j) T * S i := by
    intro i j
    apply transcendental_iff_injective.mp hξ
    simp only [map_mul, h_eq_hyp_322]
    ring
  have h_ideal_hyp_54 : Ideal.span (Set.range T) = ⊤ := ideal_eq_of_coprime_lem_2 h0.1 h1.1
  have val_fld_2864 : T ≠ 0 := by
    intro hz
    rw [hz] at h_ideal_hyp_54
    simp at h_ideal_hyp_54
  have IsPolyCoeffNatDegLePred6 := abelian_heights_eq_of_ideal_lem_4 (ideal_eq_lem_356 (W := W) h_ideal_hyp_54)
    (ideal_eq_of_coprime_lem_2 h2.1 h3.1) h_step_hyp_10702
  rw [abelian_heights_eq_lem_2570 val_fld_2864, nat_deg_eq_of_coprime_lem_2 h0.1 h1.1,
    nat_deg_eq_of_coprime_lem_2 h2.1 h3.1] at IsPolyCoeffNatDegLePred6
  omega

end Corollaries
