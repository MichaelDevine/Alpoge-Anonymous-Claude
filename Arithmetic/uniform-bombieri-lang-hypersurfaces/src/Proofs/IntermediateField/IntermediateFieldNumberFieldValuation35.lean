import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly112

noncomputable section

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Module Height V V.aux_sym_7037 AuxNs228 AuxNs5459 aux_sym_7962.Cone aux_sym_7962.AuxNs2938


namespace AuxNs4704

open Polynomial in
theorem of_poly_alg_hom_lem_19 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have aux_sym_8921 : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, aux_sym_8921]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have h_step_16576 : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift h_step_16576
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem of_intermediate_field_lem_40 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem det_lem_55 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem aeval_le_lem_5 {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem of_mvpoly_lem_378 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have aux_sym_8921 := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← aux_sym_8921, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem aeval_ne_zero_lem_27 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem aux_sym_8037 {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev finsetDef_194 {M : ℕ} (X : AuxNs2966 M) : aux_sym_6047 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem aux_sym_3572 {M : ℕ} (X : AuxNs2966 M) (u : Fin X.n → X.K) :
    X.aux_sym_219 u = aux_sym_7962.auxDef_13294 (⇑(finsetDef_194 X).D) u := by
  unfold AuxNs2966.aux_sym_219 aux_sym_7962.auxDef_13294
  rw [← Matrix.det_transpose]
  rfl

theorem aux_decl_415 {M : ℕ} (X : AuxNs2966 M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have aux_sym_989 : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, aux_sym_989, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem aux_le_lem_2159 {K : Type} [Field K] (O : ValuationSubring K) (c f aux_sym_7898 V : K) (m i : ℕ)
    (hxb : aux_sym_7898 ≠ 0) (hV : V ≠ 0) (hF : f / (aux_sym_7898 ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * aux_sym_7898) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (aux_sym_7898 ^ i * V ^ m) * ((c * aux_sym_7898) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_sym_10705 {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, hz⟩

theorem aux_lem_1077 {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, aux_sym_6565⟩ := h
  have aux_sym_1561 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have h_step_25556 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (aux_sym_1561 _))
  have h_step_16576 : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := aux_sym_1561 g; omega))
  have h2 : e + 2 ≤ y := by
    have := aux_sym_1561 g
    have := aux_sym_1561 (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := h_step_25556 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (aux_sym_6565 g))

section finite

variable {M : ℕ} (X : AuxNs2966 M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R aux_sym_9057 : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ aux_sym_9057 ↔ IsIntegral R x) (h_step_28211 : ∀ b ∈ aux_sym_9057, v b ≤ 1)
include hq hind hR hB h_step_28211

theorem aux_sym_10512 (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have h_step_30675 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_step_28211 x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (h_step_30675 _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (h_step_30675 _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem aux_lem_22989 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ aux_sym_9057) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, aux_sym_6094, hpa⟩ := (hB a).mp ha
  have aux_sym_8282 : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using aux_sym_8282
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with h_step_38171
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have h_step_27709 : aeval (X.x ∘ X.T) S ∈ A := aux_sym_8037 _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, h_step_38171, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (aux_sym_8037 _ _)
        (aux_sym_8037 _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    of_intermediate_field_lem_40 _ _ (of_poly_alg_hom_lem_19 R A a _ p aux_sym_6094 hpa h_step_27709 hc)
  have h_step_7536 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    of_intermediate_field_lem_40 _ _ (isIntegral_algebraMap (x := (⟨_, h_step_27709⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ h_step_7536
  obtain ⟨-, h_step_11270⟩ := aux_sym_10512 X q v R aux_sym_9057 hq hind hR hB h_step_28211 S
  have h_step_11270 := h_step_11270 hS
  have h_step_15612 : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (h_step_28211 a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have h_step_41279 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_step_11270 (sub_mem h1 (mul_mem h_step_15612 h2))

theorem aux_mem_lem_217 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ aux_sym_9057, ∃ b ∈ aux_sym_9057, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have h_step_45370 : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have h_step_18087 : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := aux_lem_22989 X q v R aux_sym_9057 hq hind hR hB h_step_28211 j hD a ha
  have h2 := aux_lem_22989 X q v R aux_sym_9057 hq hind hR hB h_step_28211 j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_step_45370 (sub_mem h1 (mul_mem h_step_18087 h2))

theorem aux_mem_lem_2602
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ aux_sym_9057, ∃ b ∈ aux_sym_9057, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    aux_sym_7962.auxDef_13294 (⇑X.D) u ∈ v.valuationSubring := by
  apply det_lem_55
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (aux_mem_lem_217 X q v R aux_sym_9057 hq hind hR hB h_step_28211 a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (aux_sym_3336 : Fin r) (E : ℕ)
  (aux_sym_8618 Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) aux_sym_8618 * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B aux_sym_3336)

theorem aeval_eq_lem_2 (hE : (B aux_sym_3336).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B aux_sym_3336) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B aux_sym_3336) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact of_mvpoly_lem_378 _ hE _ _

theorem aux_sym_216 (hE : (B aux_sym_3336).IsHomogeneous E) (O : ValuationSubring X.K) (aux_sym_2075 : mvpolyAlgHomAevalDef_18 X.n O)
    (W : O.ValueGroup) (h_step_43642 : O.valuation (aeval (X.x ∘ X.T) aux_sym_8618) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (h_step_8070 : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.aux_sym_219 u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B aux_sym_3336 E aux_sym_8618 Hc * X.aux_sym_219 u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.AuxNs6166 B m i f) :
    O.valuation (den X B aux_sym_3336 E aux_sym_8618 Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, aux_sym_989, hbO⟩ := aux_decl_415 X O
  obtain ⟨u, hu0, hF, h_step_6366⟩ := hf O b aux_sym_2075 aux_sym_989 hbO
  refine aux_le_lem_2159 O _ f (X.x b) (X.aux_sym_219 u) m i aux_sym_989 hu0 hF _ ?_ (h_step_8070 b u aux_sym_989 hbO hu0 h_step_6366)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B aux_sym_3336)) ≤ 1 := by
    have := aeval_le_lem_5 O (fun i => X.x i / X.x b) (B aux_sym_3336) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B aux_sym_3336 E aux_sym_8618 Hc * X.x b = aeval (X.x ∘ X.T) aux_sym_8618 *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B aux_sym_3336) := by
    rw [den, aeval_eq_lem_2 X B aux_sym_3336 E hE b aux_sym_989]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' h_step_43642 (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem aeval_eq_lem_9 (hE : (B aux_sym_3336).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B aux_sym_3336 E aux_sym_8618 Hc = aeval (X.x ∘ X.T) aux_sym_8618 * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B aux_sym_3336) := by
  rw [den, aeval_eq_lem_2 X B aux_sym_3336 E hE b hb]
  ring

end core

end AuxNs4704

theorem AuxNs4704 : auxDef_14033 := by
  intro pole divisor G G' hlift h_step_31015 bound clear g M r B e X h_step_15124 hX hB
  obtain ⟨aux_sym_3336, hj0⟩ := hB
  have hM : M ≤ g := by have := h_step_15124.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have h_step_54980 : AuxNs4866 (g + 1) (AuxNs4704.finsetDef_194 X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => AuxNs4704.aux_sym_10705 (hX l) (by omega), X.top⟩
  obtain ⟨aux_sym_8618, h_step_6702, h_step_43603, h_step_43642⟩ := (bound (g + 1) X.n (AuxNs4704.finsetDef_194 X) h_step_54980).1
  obtain ⟨Hc, h_step_30118, h_step_29896, -, h_step_3871⟩ := clear (g + 1) X.n (by omega)
  have h_step_34274 : B aux_sym_3336 ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (h_step_15124.2.1 aux_sym_3336).1
  have h_step_6029 : e aux_sym_3336 ≤ g := by
    rw [← hE.totalDegree h_step_34274]
    exact (h_step_15124.2.1 aux_sym_3336).2.1
  set E := e aux_sym_3336 with h_step_41183
  have h_step_37854 : aeval (X.x ∘ X.T) Hc ≠ 0 := AuxNs4704.aeval_ne_zero_lem_27 hind h_step_30118
  refine ⟨AuxNs4704.den X B aux_sym_3336 E aux_sym_8618 Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (AuxNs4704.aeval_ne_zero_lem_27 hind h_step_6702) (pow_ne_zero _ h_step_37854)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have h_step_44532 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (AuxNs4704.finsetDef_194 X).fg
    obtain ⟨q, v, R, aux_sym_9057, -, hq, h_step_25268, h_step_508, hR, hB1, -, h_step_28211, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) h_step_44532 _ (fun h => hni (AuxNs4704.of_intermediate_field_lem_40 _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with h_step_29164
    have h_step_48926 : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [h_step_29164, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ h_step_48926⟩
    set h_step_11656 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff h_step_11656).mp hq
    have h_step_20985 : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd h_step_11656.symm h
      rwa [show MvPolynomial.map ι q' = h_step_11656 q' from rfl, show MvPolynomial.map ι c = h_step_11656 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have aux_sym_6094 := fun p => AuxNs4704.aux_sym_10512 X _ v R aux_sym_9057 hq h_step_44532.1 hR hB1 h_step_28211 p
    set O := v.valuationSubring
    have h_step_55849 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (aux_sym_6094 (MvPolynomial.X k)).1
    have hcont : AuxNs711 O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (aux_sym_6094 (MvPolynomial.C (ι r'))).1, h_step_55849⟩
    have h_step_21058 : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := aux_sym_6094 (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [h_step_20985] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have h_step_49774 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← h_step_20985]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨h_step_29701, h_step_8327⟩ := (divisor X.n (AuxNs4704.finsetDef_194 X) O).1 q' hq' hcont h_step_49774 h_step_21058
    have h_step_54544 := (divisor X.n (AuxNs4704.finsetDef_194 X) O).2.2
    have h_step_22516 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (h_step_55849 k)
    have h_step_28497 : O.valuation (aeval (X.x ∘ X.T) aux_sym_8618) ≤ 1 := by
      simpa using AuxNs4704.aeval_le_lem_5 O _ aux_sym_8618 _ le_rfl 1 le_rfl h_step_22516
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using AuxNs4704.aeval_le_lem_5 O _ Hc _ le_rfl 1 le_rfl h_step_22516
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using h_step_3871 (AuxNs4704.finsetDef_194 X) O (X.x k)
        (AuxNs4704.aux_sym_10705 (hX k) (by omega)) 1 le_rfl h_step_22516
    have key := AuxNs4704.aux_sym_216 X B aux_sym_3336 E aux_sym_8618 Hc hE O h_step_29701 1 h_step_28497 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr h_step_25268)
    intro b u aux_sym_989 hbO hu0 h_step_6366
    rw [one_pow, AuxNs4704.aux_sym_3572]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B aux_sym_3336)) ≤ 1 := by
      simpa using AuxNs4704.aeval_le_lem_5 O (fun i => X.x i / X.x b) (B aux_sym_3336) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := AuxNs4704.aeval_eq_lem_9 X B aux_sym_3336 E aux_sym_8618 Hc hE b aux_sym_989
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B aux_sym_3336)
    set V := aux_sym_7962.auxDef_13294 (⇑(AuxNs4704.finsetDef_194 X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) aux_sym_8618
    · obtain ⟨r', hr'⟩ := hdvd
      have h_step_54637 : aeval (X.x ∘ X.T) aux_sym_8618 = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have h_step_4837 : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← h_step_20985]
        exact (aux_sym_6094 _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (h_step_8327 u)
      have : aeval (X.x ∘ X.T) aux_sym_8618 * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [h_step_54637]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv h_step_4837) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) aux_sym_8618) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact h_step_21058 _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        h_step_43642 O hcont hu1 y hy j
      have hreg := AuxNs4704.aux_mem_lem_2602 X _ v R aux_sym_9057 hq h_step_44532.1 hR hB1 h_step_28211 hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have aux_sym_6589 : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (h_step_6366 hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_step_28497 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) aux_sym_6589
          _ = 1 := by simp
      · push Not at hc
        have h_step_49909 : O.valuation β < 1 := lt_of_le_of_ne hβ (hc aux_sym_3336)
        have aux_sym_5293 : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B aux_sym_3336) := by
            rw [AuxNs4704.aeval_eq_lem_2 X B aux_sym_3336 E hE b aux_sym_989]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ h_step_37854) hj0
        have h_step_34414 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact h_step_49909
        obtain ⟨u₀, h_step_22970, hle⟩ := h_step_54544 _ aux_sym_5293 h_step_29701 h_step_34414
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ h_step_22970)
        have : aeval (X.x ∘ X.T) aux_sym_8618 * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) aux_sym_8618 * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h_step_28497 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, h_step_8231, -⟩ := hO 0
    have h_step_31128 : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have h_step_36194 : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at h_step_8231
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr h_step_31128)).mp h_step_8231
    have h_step_26672 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans h_step_36194.le
    obtain ⟨h_step_29701, h_step_25802⟩ := (divisor X.n (AuxNs4704.finsetDef_194 X) O).2.1 l hO
    set aux_sym_1942 := O.valuation ((X.x ∘ X.T) l) with h_step_2505
    set N := G (g + 1) with h_step_50861
    have h_step_50563 : 1 ≤ aux_sym_1942 := h_step_36194.le
    have h_step_13870 : O.valuation (aeval (X.x ∘ X.T) aux_sym_8618) ≤ aux_sym_1942 ^ N :=
      AuxNs4704.aeval_le_lem_5 O _ aux_sym_8618 N h_step_43603.1 aux_sym_1942 h_step_50563 h_step_26672
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ aux_sym_1942 ^ N :=
      AuxNs4704.aeval_le_lem_5 O _ Hc N h_step_29896.1 aux_sym_1942 h_step_50563 h_step_26672
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ aux_sym_1942 ^ N := fun k =>
      h_step_3871 (AuxNs4704.finsetDef_194 X) O (X.x k) (AuxNs4704.aux_sym_10705 (hX k) (by omega))
        aux_sym_1942 h_step_50563 h_step_26672
    have key := AuxNs4704.aux_sym_216 X B aux_sym_3336 E aux_sym_8618 Hc hE O h_step_29701 (aux_sym_1942 ^ N) h_step_13870 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' h_step_50563 ?_
      have := AuxNs4704.aux_lem_1077 hlift g E h_step_6029
      rw [← h_step_50861] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u aux_sym_989 hbO hu0 _
      have hvol : O.valuation (X.aux_sym_219 u) ≤ 1 := by
        rw [AuxNs4704.aux_sym_3572, O.valuation_le_one_iff]
        exact h_step_25802 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B aux_sym_3336)) ≤ 1 := by
        have := AuxNs4704.aeval_le_lem_5 O (fun i => X.x i / X.x b) (B aux_sym_3336) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [AuxNs4704.aeval_eq_lem_9 X B aux_sym_3336 E aux_sym_8618 Hc hE b aux_sym_989, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ aux_sym_1942 ^ N * aux_sym_1942 ^ N * (aux_sym_1942 ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_step_13870 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (aux_sym_1942 ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end aux_sym_5167.AuxNs3700
