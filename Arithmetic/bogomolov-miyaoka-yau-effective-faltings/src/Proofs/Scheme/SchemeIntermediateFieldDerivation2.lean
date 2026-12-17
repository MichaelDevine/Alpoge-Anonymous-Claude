import Proofs.Scheme.SchemeSheafDerivationEqZero
import Proofs.Scheme.SchemeIntermediateFieldKaehler3
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler9

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1309

open CategoryTheory AuxNs2369 AlgebraicGeometry Polynomial IntermediateField AuxNs112 IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def derivationIdealAlgHomDef_2 (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (aux_sym_354 O x) (aux_sym_354 O x),
  δ ≠ 0 ∧ IsDualising2 δ ∧ auxDef_4549 δ ∧ ∀ q : PrimeSpectrum (aux_sym_354 O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem of_poly_lem_243 {x : K} {a : O[X]} (h : DerivationPolyAlgHomStruct O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    derivationIdealAlgHomDef_2 O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.aux_sym_1508
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open AuxNs3402 in
theorem of_poly_ideal_lem (aux_sym_5952 : AuxNs409.derivationAevalDef_3) (hR : polyAevalDef_20) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : polyAevalDef_9 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : derivationIdealAlgHomDef_2 O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := aux_sym_5952 O (aux_sym_354 O x) 1 (aux_sym_1070 hrep hx hy hy2)
  have hs := aux_lem_456 (a := a) hrep hδ h2
  have aux_sym_2778 : polyAevalDef hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (auxDef_12943 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (aux_sym_354 O x) (aux_sym_354 O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this aux_sym_2778)
    exact hy (h0 ▸ zero_mem _)
  · unfold auxDef_4549
    rw [hs]
    exact aux_decl_270 hrep hx hy hy2 hU
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have aux_sym_1323 : aeval (auxDef_12943 hrep) a ∈ q.asIdeal := aeval_eq_of_poly_lem_43 hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le aux_sym_2778) 2 two_pos
  have aux_sym_1492 : auxDef_12943 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (auxDef_12943 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ aux_sym_1323) (Ideal.mul_mem_left _ _ (le y2))
  have aux_sym_4257 (p : O[X]) : aeval (auxDef_12943 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ aux_sym_1492)
  have aux_sym_9620 : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((aux_sym_4257 a).mp aux_sym_1323)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have h_step_7997 : aux_decl_750 hrep hx hy hy2 _ hφ (polyAevalDef hrep) = 0 := by rw [aux_sym_5897 hrep, aux_sym_1829, MvPolynomial.aeval_X]; rfl
  have h_step_48764 : aux_decl_750 hrep hx hy hy2 _ hφ (auxDef_12943 hrep) = 0 := by rw [aux_sym_2583 hrep, aux_sym_1829, MvPolynomial.aeval_X]; rfl
  generalize aux_decl_750 hrep hx hy hy2 _ hφ = φ at h_step_7997 h_step_48764
  have h_step_24336 (p : O[X]) : φ (aeval (auxDef_12943 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, h_step_48764, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((aux_sym_4257 p).mpr (aux_sym_9620.ge h)) (Ideal.mul_mem_left _ _ (le aux_sym_2778)))
  have := congrArg φ e
  simp only [map_add, map_mul, h_step_7997, h_step_24336, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

open Classical in
theorem mem_of_scheme_alg_hom_lem (hS : auxDef_12058) (hC : AuxNs409.AuxNs1834) {x : K} {n : ℕ} (h : derivationIdealAlgHomDef_2 O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (aux_sym_354 O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, IsNodalChart2 t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      AuxNs3422 t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := aux_sym_2433 hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (aux_sym_354 O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [AuxNs4023.localization_iff_of_scheme_alg_hom_lem t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem aux_decl_386 (hB : AuxStruct230) (hS : auxDef_12058) (hC : AuxNs409.AuxNs1834) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : auxDef_3164 F K) (hx : Transcendental F x) (h1 : DerivationPolyAlgHomStruct O x a)
    (h2 : DerivationPolyAlgHomStruct O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivationIdealAlgHomDef_2 O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : AuxNs2369 F, Nonempty (C.field ≃ₐ[F] K) ∧ schemeLocalRingFinsetDef C O (1 / n) := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.aux_sym_1572 O K x hx0
  obtain ⟨G', i, hi⟩ := hB.aux_sym_10989 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.aux_sym_6512 F K x G' hK hx
  have hI := AuxNs4023.aux_decl_440 O K x G
  have h_step_1732 : IsProper G.t := (hB.aux_sym_4605 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have h_step_23599 : GeometricallyReduced G.t := AuxNs4023.aux_lem_16076 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : schemeLocalRingDef C O 1 G.t (e.hom ≫ i) := by
    refine ⟨h_step_1732, h_step_23599, hpb, AuxNs4023.aux_sym_10633 F K O x a a' (AuxNs4878 hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (AuxNs4023.aux_decl_297 F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.scheme_fld_17
    have := G.scheme_fld_15
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := mem_of_scheme_alg_hom_lem hS hC h3 G.t G.a G.aux_sym_4442
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := mem_of_scheme_alg_hom_lem hS hC (of_poly_lem_243 h2 hc n) G.t G.b G.alg_hom_fld_32
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end aux_sym_5167.AuxNs6225.AuxNs1309
