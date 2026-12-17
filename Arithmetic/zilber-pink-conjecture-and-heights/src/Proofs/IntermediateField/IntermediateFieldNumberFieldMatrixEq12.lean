import Proofs.MvPolynomial.MvpolyMatrixRingHomEq21

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902 IntermediateField Module NumberField
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
variable {M : ℕ} {D : AuxStruct54}

theorem aux_eq_lem_14526 (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem aux_lem_184 (D : AuxStruct54) (M0 : 0 < M) : ∃ Δ : Finset (aux_sym_5527 D.n), ∀ γ ∈ D.aux_sym_5807 3, ∃ δ ∈ Δ, δ ∈ D.aux_sym_5807 3 ∧ γ * δ⁻¹ ∈ D.aux_sym_5807 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : aux_sym_5046 D.n (ZMod M)) (h : ∃ γ ∈ D.aux_sym_5807 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (aux_iff_lem_611 g (r1 _ ⟨γ, g, rfl⟩)).2 (aux_lem_1067.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem aux_eq_lem_13398 (C : D.AuxNs171) {a : ℕ} {𝒜 : Fin a → aux_sym_5046 D.n ℚ} (L : AuxNs5727 M 𝒜) {γ x} (g : γ ∈ D.aux_sym_5807 M) (m : x ∈ D.X) (c₀) :
    aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) = aux_sym_36 C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact aux_lem_26092 (aux_lem_1605 (C.base M L.1 (aux_sym_162 L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := aux_lem_26092 (aux_lem_1605 (aux_sym_5404 C) d (aux_sym_5080 (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← aux_eq_lem_7574, ← aux_lem_29333, ← e, aux_lem_29333, aux_eq_lem_7574] at this
  exact this
theorem iff_of_ring_hom_complex_lem_10 (σ : ℂ ≃+* ℂ) : ∃ F : AuxStruct297, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem aux_sym_373 (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R aux_sym_2105 aux_sym_7579 d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have aux_sym_10151 : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two aux_sym_10151 m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) aux_sym_9577 (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have aux_sym_10106 : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 aux_sym_10106
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have h_step_21241 : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_256 : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) aux_sym_10106
  have h_step_42554 : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right aux_sym_10151 (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem aux_sym_4978 (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (aux_sym_6495 : aux_sym_9078.aux_sym_6091.auxDef_2625) (r2 : numberFieldPrimeComplexDef) (ga : AuxNs6879) (fr : complexDef_82) : auxDef_7272 := by
  intro D C M a 𝒜 L
  classical
  have aux_sym_7414 := aux_sym_162 L
  obtain ⟨N, aux_sym_3759, hN⟩ := fr D C M L.1 aux_sym_7414
  obtain ⟨Δ, hΔ⟩ := aux_lem_184 D L.1
  obtain ⟨e, he⟩ := aux_sym_6495
  haveI := adjoin.finiteDimensional (C.base M L.1 aux_sym_7414).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have aux_sym_5737 := mul_ne_zero aux_sym_3759.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (aux_sym_373 (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I aux_sym_6549 x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ x (aux_sym_47 γ x) ∧ ∀ c₀ j, σ (aux_sym_36 C M 𝒜 c₀ x j) = aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) j := fun σ s aux_sym_10683 => by
    obtain ⟨γ, g, u, a1, a2⟩ := aux_lem_12954 C L.1 aux_sym_7414 (s _ I.2.2.1) aux_sym_10683 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (aux_lem_26092 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) aux_sym_10683 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (aux_sym_36 C M 𝒜 c₀ x) (Δ.image fun δ => aux_sym_36 C M 𝒜 c₀ (aux_sym_47 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← aux_eq_lem_13398 C L d3 (aux_sym_3705 d2 m), ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (aux_sym_36 C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI aux_sym_1319 : NumberField (adjoin ℚ (Set.range (aux_sym_36 C M 𝒜 c₀ x))) := {}
  have aux_sym_6360 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, aux_sym_1319, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => aux_sym_6360 q)
    (Finset.sum_empty.ge.trans (aux_sym_6549 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ aux_sym_9380 C y O]
  refine add_le_add (aux_sym_6549 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => aux_sym_6360 q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, aux_sym_5737⟩
  obtain ⟨O, σ, v, aux_sym_8025, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5212 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v aux_sym_8025 ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v aux_sym_8025 ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := aux_lem_12891 O ((C.base M L.1 aux_sym_7414).1.model.ne x m)
  obtain ⟨K', _, -, -, aux_sym_5953⟩ := fin s
  have aux_sym_3479 := hN x m γ g O s (aux_eq_lem_14526 O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, aux_sym_9222⟩ => h' (.inr ⟨O, v, t, by simpa only [aux_lem_26092 p] using t1, (aux_lem_28682 p t).1 t2,
      by simpa only [aux_lem_26092 p] using aux_sym_9222⟩)) s1 ((of_complex_lem_913 j s).2 s1) fun i => ⟨s2 i, by
        rw [← eq_of_complex_lem_246 j]
        exact aux_sym_8025 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, aux_sym_5953 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := iff_of_ring_hom_complex_lem_10 σ
  exact aux_sym_6691 ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (aux_eq_lem_13398 C L aux_sym_3479 m c₀) i))) aux_sym_8407))

end aux_sym_6671.Z.AuxNs34
