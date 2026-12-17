import Proofs.Derivation.DerivationMvpolyPolyEq34

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs1926

open MvPolynomial V.aux_sym_956

theorem aux_lem_159 {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (aux_decl_83 a w) p = 0) (h₁ : aeval (aux_decl_83 a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (aux_decl_83 b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ aux_decl_83 (MvPowerSeries.C a) u) = aux_decl_83 a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ aux_decl_83 (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ aux_decl_83 a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, poly_aeval_eq_of_mvpoly_lem_25, aeval_eq_of_mvpoly_ring_hom_lem_31, hm,
      ← aeval_eq_of_mvpoly_ring_hom_lem_31 ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [mvpoly_poly_lem_52, poly_aeval_eq_of_mvpoly_lem_25, MvPowerSeries.isUnit_iff_constantCoeff,
      aeval_eq_of_mvpoly_ring_hom_lem_31, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := mem_of_poly_ideal_lem_4 I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← poly_aeval_eq_of_mvpoly_lem_25]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.aux_sym_5167.AuxNs5782.aux_lem_32198 : AuxNs1926 := by
  intro hC N T Q x hT h_step_37502 hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (aux_sym_357 T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : aux_sym_357 T x l = x (T.get ⟨l, h⟩) := by simp [aux_sym_357, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : aux_sym_357 T x l = 0 := by simp [aux_sym_357, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = aux_sym_357 T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, aux_sym_357]
    · simp [u, h, aux_sym_357]
  have aux_sym_5102 : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (aux_decl_83 b u) (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi h_step_53039
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left h_step_53039
    rw [aux_lem_611 hC] at h₀
    rw [aux_lem_611 hC, mvpoly_eq_lem_141 hC] at h₁
    exact aux_lem_159 _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using aux_sym_5102
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have h_step_30361 : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have h_step_46044 : aux_sym_357 T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← h_step_30361]
      simp [aux_sym_357, h]
    · simp [aux_sym_357, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases h_step_53039 : i ∈ T
    · simp only [Φ, h_step_53039, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, h_step_53039, ↓reduceDIte]
      exact hφ' i hi h_step_53039
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := aux_lem_27436 (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [AuxNs4317, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext h_step_30361
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (complex_lem_75 fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases h_step_53039 : i ∈ T
    · exact Or.inl h_step_53039
    have h_step_18790 : Φ i = φ i := by simp [Φ, h_step_53039]
    refine Or.inr ⟨?_, ?_⟩
    · rw [aux_lem_611 hC, aeval_eq_of_mvpoly_list_lem_2, hz', ← aeval_eq_of_mvpoly_list_lem_2, h_step_46044, h_step_18790]
      exact hφ i hi h_step_53039
    · rw [aux_lem_611 hC, aeval_eq_of_mvpoly_list_lem_2, Ne, hz', ← aeval_eq_of_mvpoly_list_lem_2, h_step_46044, mvpoly_eq_lem_141 hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [aeval_eq_of_mvpoly_ring_hom_lem_31, map_zero, aux_eq_lem_199, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left h_step_53039).2
      rw [aux_lem_611 hC, mvpoly_eq_lem_141 hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [aeval_eq_of_mvpoly_ring_hom_lem_31, map_zero, aeval_rename] at this
    have h_step_55675 : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [h_step_55675] at this

end aux_sym_5167.AuxNs5782.AuxNs1926
