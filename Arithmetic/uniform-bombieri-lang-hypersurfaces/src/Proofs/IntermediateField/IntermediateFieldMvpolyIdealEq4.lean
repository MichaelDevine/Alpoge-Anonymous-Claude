import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace AuxNs1250

theorem aeval_eq_of_mvpoly_lem_67 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem aeval_eq_of_mvpoly_lem_4 {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem aeval_eq_zero_of_mvpoly_lem_14 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def mvpolyAevalDef_77 {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem of_intermediate_field_lem_8 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : mvpolyAevalDef_77 (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_step_17208, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_step_4788, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [h_step_17208, h_step_4788]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, h_step_17208, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h h_step_17208
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, h_step_17208, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', h_step_4788, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [h_step_17208, h_step_4788]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem aux_lem_13370 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, h_step_17208, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, h_step_17208, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, h_step_17208, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', h_step_4788, hPQ'⟩ := of_intermediate_field_lem_8 (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [h_step_17208, h_step_4788]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section AuxNs4790

variable {k : Type} [Field k] (V : ProjVarietyInternal k)

theorem aeval_eq_lem_44 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.aux_sym_271 p = algebraMap _ V.mvpolyLocalizationDef_2 (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.mvpolyLocalizationDef_2 :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.mvpolyLocalizationDef_2).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.aux_sym_271 = f := MvPolynomial.algHom_ext fun i => by
    simp [f, ProjVarietyInternal.aux_sym_271]
  rw [hf]
  rfl

theorem aeval_iff_of_mvpoly_lem_14 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.aux_sym_271 p = 0 ↔ p ∈ V.ideal := by
  rw [aeval_eq_lem_44, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem eq_zero_of_mvpoly_lem_39 {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem aeval_i_inter_eq_zero_of_complex_lem [Algebra k ℂ] :
    insert 0 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, ProjVarietyInternal.aux_decl_954]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, eq_zero_of_mvpoly_lem_39 V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem of_complex_lem_219 [Algebra k ℂ] : complexDef_118 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [aeval_i_inter_eq_zero_of_complex_lem]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : AuxStruct22 (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => aeval_eq_zero_of_mvpoly_lem_14 _ _ fun m => ?_⟩
    have h_step_52055 : c • y = fun i => c * y i := rfl
    rw [h_step_52055, aeval_eq_of_mvpoly_lem_67 (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end AuxNs4790


theorem mvpoly_aeval_ne_zero_of_complex_lem_2 {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : ProjVarietyInternal k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (AuxStruct22 (N + 1)))
    (hS : mvpolyComplexAevalDef_18 (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA h_step_10505 : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (aux_sym_4884 : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (h_step_33051 : aeval x aux_sym_4884 ≠ 0)
    (h_step_43385 : ∀ i, aeval x (A i) = t i * aeval x aux_sym_4884) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h_step_29025 : ∀ l, (b l).IsHomogeneous (1 + h_step_10505)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (aux_sym_989 : aeval t (b 0) ≠ 0) (h_step_30888 : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (h_step_6257 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have h_step_37184 : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have h_step_24537 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x aux_sym_4884 ^ m * aeval t p := fun p m hp => by
    rw [aeval_eq_of_mvpoly_lem_4]
    have : (fun i => aeval x (A i)) = fun i => aeval x aux_sym_4884 * t i :=
      funext fun i => by rw [h_step_43385]; exact mul_comm _ _
    rw [this, aeval_eq_of_mvpoly_lem_67 hp]
  have h_step_24086 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x aux_sym_4884 ^ m * aeval t p := fun p m hp => by
    rw [aeval_eq_of_mvpoly_lem_4]
    have : (fun i => aeval x (a i)) = fun i => aeval x aux_sym_4884 * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, h_step_43385]
      exact mul_comm _ _
    rw [this, aeval_eq_of_mvpoly_lem_67 hp]
  have h_step_17180 : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + h_step_10505, 1 + dA, a, b, X 0 ^ h_step_10505 * aeval A (b 0), by omega, h_step_29025, h_step_37184, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, h_step_24537 _ _ (h_step_29025 0),
      h_step_24086 G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_33051) aux_sym_989) (mul_ne_zero (pow_ne_zero _ h_step_33051) h_step_6257)
  · intro y hy
    have aux_sym_6589 : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases aux_sym_10642 : (fun i => aeval y (a i)) = 0
      · exact Or.inl aux_sym_10642
      · refine Or.inr ⟨aux_sym_10642, fun p hp => aeval_eq_zero_of_mvpoly_lem_14 _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← aeval_eq_of_mvpoly_lem_4 y a]
        refine h_step_17180 y hy _ _ (hq.aeval a h_step_37184) ?_
        rw [h_step_24086 _ _ hq, h_step_30888 _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + h_step_10505)) :=
        ((isHomogeneous_X _ _).mul ((h_step_29025 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((h_step_29025 0).aeval A hA))
      have h0 := h_step_17180 y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, h_step_24537 _ _ (h_step_29025 l), h_step_24537 _ _ (h_step_29025 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [aux_sym_6589, aeval_eq_of_mvpoly_lem_67 (h_step_29025 l), ← aeval_eq_of_mvpoly_lem_4 y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ h_step_10505 * h0

theorem aux_lem_10703 {k : Type} [Field k] (V : ProjVarietyInternal k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.auxDef_212), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.auxDef_212, (z : V.mvpolyLocalizationDef_2) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.mvpolyLocalizationDef_2)) := by
  obtain ⟨i0, aux_sym_8999⟩ := V.relevant
  have h_step_4310 : ∀ j, X j ∉ V.ideal → V.aux_sym_271 j ≠ 0 := fun j hj h0 =>
    hj ((aeval_iff_of_mvpoly_lem_14 V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := h_step_4310 i0 aux_sym_8999
  have h_step_21551 : ∀ i, V.aux_sym_271 i / V.aux_sym_271 i0 ∈ V.auxDef_212 := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, aux_sym_8999, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.auxDef_212,
      ∀ i, (t i : V.mvpolyLocalizationDef_2) = V.aux_sym_271 i / V.aux_sym_271 i0 :=
    ⟨fun i => ⟨_, h_step_21551 i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.mvpolyLocalizationDef_2)) = fun i => (V.aux_sym_271 i0)⁻¹ * V.aux_sym_271 i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.auxDef_212) : V.mvpolyLocalizationDef_2) =
        (V.aux_sym_271 i0)⁻¹ ^ m * aeval V.aux_sym_271 p := by
      exact (comp_aeval_apply t V.auxDef_212.val p).trans
        ((congrArg (aeval · p) htc).trans (aeval_eq_of_mvpoly_lem_67 hp _ _))
    rw [← aeval_iff_of_mvpoly_lem_14, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.auxDef_212 ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := h_step_4310 j hj
    have : V.aux_sym_271 i / V.aux_sym_271 j = (t i : V.mvpolyLocalizationDef_2) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem_7 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (aux_sym_799 : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (h_step_10505 : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + h_step_10505)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨h_step_10505, B, aux_sym_6486, hB, _, h_step_45969, h_step_50631⟩ := aux_lem_13370 (k := k)
    (fun i => φ (t i)) i0 (by rw [aux_sym_799, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t aux_sym_6486 := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact h_step_50631 l)
  have h_step_15682 : aeval t aux_sym_6486 ≠ 0 := fun h0 => h_step_45969 (by rw [hφ, h0, map_zero])
  refine ⟨h_step_10505, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, aux_sym_799, one_mul, hBt, hx0]
  · simpa [aux_sym_799, hBt, hx0] using h_step_15682

theorem aux_lem_11871 {k : Type} [Field k] [Algebra k ℂ] (V : ProjVarietyInternal k)
    (Y : AuxNs400 k V.auxDef_212)
    (S : Set (AuxStruct22 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : mvpolyComplexAevalDef_18 (k := k) Y.x S) (hG : G.IsHomogeneous g) (h_step_8321 : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, aux_sym_799, aux_sym_9449, hgen⟩ := aux_lem_10703 V
  obtain ⟨dA, A, aux_sym_4884, hA, _, h_step_33051, h_step_43385⟩ := aux_lem_13370 (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  obtain ⟨h_step_10505, b, h_step_29025, hbt, aux_sym_989⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_7 V.auxDef_212.val t i0 aux_sym_799 Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact mvpoly_aeval_ne_zero_of_complex_lem_2 V Y.x Y.x_zero S hS G g hG t dA h_step_10505 A aux_sym_4884 hA h_step_33051 h_step_43385 b h_step_29025 hbt aux_sym_989
    (fun p hp m hm => (aux_sym_9449 p m hm).2 hp) (fun h0 => h_step_8321 ((aux_sym_9449 G g hG).1 h0))

end AuxNs1250

theorem AuxNs5674 : AuxNs164 := by
  intro k _ _ V Y S G g hS hG h_step_8321
  exact ⟨AuxNs1250.of_complex_lem_219 V, AuxNs1250.aux_lem_11871 V Y S G g hS hG h_step_8321⟩

end aux_sym_5167.AuxNs5459

