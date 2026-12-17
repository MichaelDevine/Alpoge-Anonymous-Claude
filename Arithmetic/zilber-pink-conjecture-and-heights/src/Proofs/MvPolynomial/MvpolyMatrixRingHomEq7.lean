module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem complex_eval_eq_of_mvpoly_lem_3 {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem eval_iff_of_mvpoly_lem_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔ ∀ z, eval₂ i (fun c => aux_sym_3667 M τ z c) P = 0 := by
  unfold mvpolyMatrixIdealDef_10
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [complex_eval_eq_of_mvpoly_lem_3] at hz
    exact hz
  · intro h
    funext z
    rw [complex_eval_eq_of_mvpoly_lem_3]
    exact h z

private theorem ne_zero_of_mvpoly_matrix_lem_5 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => aux_sym_3667 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, eval_iff_of_mvpoly_lem_6] at hmem
  exact hz (hmem z)

private theorem eval_eq_of_mvpoly_ring_hom_lem_30 {L : Type} [Field L] (i : L →+* ℂ)
    (y : aux_sym_10374 g M → L) (v : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L) :
    eval₂ i v (mvpolyAevalDef_41 y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold mvpolyAevalDef_41
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem eval_eq_of_mvpoly_ring_hom_lem_20 {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem of_mvpoly_lem_213 {L : Type} [Field L] (y : aux_sym_10374 g M → L)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (auxDef_1758 g M) e) :
    (mvpolyAevalDef_41 y P).IsHomogeneous e := by
  classical
  unfold mvpolyAevalDef_41
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have aux_sym_8200 : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (aux_sym_10374 g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, auxDef_1758 g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [auxDef_1758] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [auxDef_1758] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, auxDef_1758 g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at aux_sym_8200
  simpa [algebraMap_eq] using aux_sym_8200.C_mul (P.coeff m)

private theorem aux_eq_lem_5312 {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem of_mvpoly_lem_108 {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem ne_zero_of_matrix_complex_lem_6 {T : Finset (aux_sym_10374 g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : finsetDef_323 M T)
    (h : eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T) ≠ 0) : ∃ c, matrixComplexDef_138 M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem aux_lem_5930 : auxDef_7450 := by
  intro h_step_9502 h_step_33833 hMod h_step_6393 h_step_39657 h_step_36872 h_step_25364 h_step_42525 hcyc aux_sym_9549 h_step_44086 h_step_34581 _ g
  obtain ⟨M₁, hM₁, h_step_4821⟩ := h_step_9502 g
  obtain ⟨M₂, hM₂, h_step_5955⟩ := h_step_36872 g
  obtain ⟨M₃, h_step_10582, h_step_27850⟩ := h_step_44086 g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_step_10582) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := h_step_27850 M hM h3 τ hτ 0
  obtain ⟨T, hT, h_step_9666⟩ := h_step_34581 g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := ne_zero_of_matrix_complex_lem_6 τ hT h_step_9666
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, aux_sym_8526, z₁, h_step_37778, h_step_52757⟩ := h_step_4821 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (matrixComplexDef_45 M τ z₁) A *
      matrixComplexDef_138 M τ b ^ 2 * aux_sym_3667 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← aux_sym_8526 τ hτ z₁]
    exact mul_ne_zero h_step_37778 h_step_52757
  have h_step_15700 : eval (matrixComplexDef_45 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : aux_sym_3667 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨aux_sym_3033, rfl⟩ := aux_eq_lem_5312 i A fun m => h_step_42525 M L i ζ' hζ' _ (hAK m)
  obtain ⟨aux_sym_4553, rfl⟩ := aux_eq_lem_5312 i B fun m => h_step_42525 M L i ζ' hζ' _ (hBK m)
  have h_step_42221 : AuxNs499 aux_sym_3033 d e :=
    ⟨of_mvpoly_lem_108 i hA.1, of_mvpoly_lem_108 i hA.2⟩
  have h_step_27164 : AuxNs499 aux_sym_4553 d e :=
    ⟨of_mvpoly_lem_108 i hB.1, of_mvpoly_lem_108 i hB.2⟩
  obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L),
      P.IsWeightedHomogeneous (auxDef_12986 g M) d →
      eval (matrixComplexDef_45 M τ z) (P.map i) =
        aux_sym_6518 ^ d * eval₂ i (fun c => aux_sym_3667 M τ z c) (mvpolyAevalDef_41 y P) := by
    intro z P hP
    rw [eval_map, eval_eq_of_mvpoly_ring_hom_lem_30, ← eval_eq_of_mvpoly_ring_hom_lem_20 i aux_sym_6518 _ _ P d hP]
    unfold matrixComplexDef_45
    rw [h_step_30784]
  have h_step_32397 : ρ (mvpolyAevalDef_41 y aux_sym_3033) ≠ 0 := by
    refine ne_zero_of_mvpoly_matrix_lem_5 hρ _ z₁ fun h => h_step_15700 ?_
    rw [hsub z₁ aux_sym_3033 h_step_42221.1, h, mul_zero]
  have h_step_42846 : ρ (mvpolyAevalDef_41 y aux_sym_4553) ≠ 0 := by
    refine ne_zero_of_mvpoly_matrix_lem_5 hρ _ z₁ fun h => h_step_37778 ?_
    rw [hsub z₁ aux_sym_4553 h_step_27164.1, h, mul_zero]
  have h_step_21118 : ρ (X (I none)) ≠ 0 :=
    ne_zero_of_mvpoly_matrix_lem_5 hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := h_step_25364 g M τ hM hτ (aux_sym_5276 hM)
  have h_step_22640 : ρ (X (aux_sym_5276 hM)) ≠ 0 :=
    ne_zero_of_mvpoly_matrix_lem_5 hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [h_step_30784]
    simp [h]
  have hgen := h_step_5955 M hM h2 τ hτ L i y ⟨aux_sym_6518, h_step_30784⟩ hζ
  obtain ⟨x, hx, h_step_14262⟩ := h_step_39657 g M hM τ hτ L i F ρ hρ h_step_22640 hgen I ⟨z₁, h_step_52757⟩
  obtain ⟨m₀, aux_sym_2239, hmf⟩ := hMod g M hM L y F ρ b (mvpolyAevalDef_41 y aux_sym_3033)
    (mvpolyAevalDef_41 y aux_sym_4553) e x (of_mvpoly_lem_213 y aux_sym_3033 e h_step_42221.2)
    (of_mvpoly_lem_213 y aux_sym_4553 e h_step_27164.2) h_step_32397 h_step_42846 hyb h_step_22640 h_step_14262
  refine ⟨m₀, fun s k hk aux_sym_1427 σ hσ τ' κ hτ' aux_sym_5181 h_step_30039 => ?_⟩
  obtain ⟨φ, hφ⟩ := aux_sym_9549 L i s
  have h_step_22458 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have h_step_18826 : φ (complexExpDef_8 M 1) = complexExpDef_8 M k := by
    rw [← hζ', hφ, aux_sym_1427 ζ' hζ']
  have h_step_50472 := h_step_33833 g M hM φ k hk h_step_18826 σ hσ I b (aux_sym_3033.map i) (aux_sym_4553.map i) hAK hBK aux_sym_8526 τ' hτ'
  simp only [map_map, h_step_22458] at h_step_50472
  have hε : ∀ c : aux_sym_10374 g M, complexExpSumDef_5 M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', h_step_4678⟩ := h_step_34581 g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := ne_zero_of_matrix_complex_lem_6 τ' hT' h_step_4678
    intro h
    have hc := congrFun h_step_30039 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact h_step_6393 g M hM L y F ρ m₀ I b aux_sym_3033 aux_sym_4553 d e s τ' σ (complexExpSumDef_5 M k) κ h_step_42221 h_step_27164 hyb hκ h_step_32397 h_step_21118
    (fun j => by rw [aux_sym_2239 j]; exact hx j) hmf hτ' hε aux_sym_5181 h_step_30039 h_step_50472

end aux_sym_5167.aux_sym_6953
