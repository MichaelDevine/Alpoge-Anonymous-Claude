import Proofs.Scheme.SchemeNumberFieldKaehler
import Proofs.Scheme.SchemeDerivationKaehlerEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly46

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open CategoryTheory AuxNs2369 AlgebraicGeometry Polynomial IntermediateField AuxNs112 IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def derivationIdealAlgHomDef (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (aux_sym_354 O x) (aux_sym_354 O x))
  (h : x ∈ aux_sym_354 O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ IsDualising2 δ ∧ auxDef_4549 δ ∧ ∀ q : PrimeSpectrum (aux_sym_354 O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open AuxNs3402 in
theorem of_poly_ideal_lem (aux_sym_5952 : AuxNs409.derivationAevalDef_3) (hR : polyAevalDef_20) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : polyAevalDef_9 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    derivationIdealAlgHomDef O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := aux_sym_5952 O (aux_sym_354 O x) 1 (aux_sym_1070 hrep hx hy hy2)
  have hs := aux_lem_456 (a := a) hrep hδ h2
  have aux_sym_2778 : polyAevalDef hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (auxDef_12943 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (auxDef_12943 hrep).2, congrArg Subtype.val (aux_sym_4523 (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold auxDef_4549
    rw [hs]
    exact aux_decl_270 hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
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

theorem aux_decl_386 (hB : AuxStruct230) (hS : auxDef_12058) (hC : AuxNs409.AuxNs1834) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : auxDef_3164 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : DerivationPolyAlgHomStruct O x a)
    (h2 : DerivationPolyAlgHomStruct O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivationIdealAlgHomDef O x y n)
    (h4 : derivationIdealAlgHomDef O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : AuxNs2369 F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → schemeLocalRingFinsetDef C O (1 / n)) ∧ schemeLinIndepSumDef C O n := by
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
  have := G.scheme_fld_17
  have := G.scheme_fld_15
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have aux_sym_4684 : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  have hT (hn : 0 < n) : schemeLocalRingFinsetDef C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := AuxNs1309.mem_of_scheme_alg_hom_lem hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.aux_sym_4442
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := AuxNs1309.mem_of_scheme_alg_hom_lem hS hC (AuxNs1309.of_poly_lem_243 h2 hc n) G.t G.b G.alg_hom_fld_32
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
  obtain ⟨θ, ι, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := aux_sym_2433 hC G.t G.a δ G.aux_sym_4442 h0 hD hN
  obtain ⟨θ', ι', h_step_17152, -, h_step_38829, h_step_254, -⟩ := aux_sym_2433 hC G.t G.b δ' G.alg_hom_fld_32
    (fun h => d0 (Subtype.ext (by simp [← aux_sym_4684, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (aux_sym_10146.trans h_step_38829.symm))
  have aux_sym_11010 := G.meet.lift_fst _ _ (aux_sym_10146.trans h_step_38829.symm)
  have aux_sym_7854 := G.meet.lift_snd _ _ (aux_sym_10146.trans h_step_38829.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at aux_sym_11010 aux_sym_7854
  replace aux_sym_11010 : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) aux_sym_11010).symm
  replace aux_sym_7854 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) aux_sym_7854).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [aux_sym_11010, aux_sym_7854, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [aux_sym_11010, aux_sym_11010, aux_sym_7854, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext aux_sym_4684)
  have aux_sym_7858 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (aux_sym_10046 _).2, (h_step_254 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, aux_sym_1305, aux_sym_9992, -, aux_sym_3939⟩ := h1.aux_sym_1508
  obtain ⟨E⟩ := aux_sym_3939 (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (aux_sym_354 O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have aux_sym_1323 : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have aux_sym_1492 : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [AuxNs4023.localization_iff_of_scheme_alg_hom_lem G.t G.a G.aux_sym_4442 q, hS _ _ δ₀ aux_sym_9992 aux_sym_1305 q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have aux_sym_4257 : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, aux_sym_1323 ▸ aux_sym_1492⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [AuxNs4023.localization_iff_of_scheme_alg_hom_lem G.t G.a G.aux_sym_4442 q, hS _ _ δ hD h0 q.asIdeal] at aux_sym_1492
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := aux_sym_4544 q c (h ▸ hc)
        exact h3 q (by simpa using aux_sym_1492) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ aux_sym_4257), ← aux_sym_7858]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, h_step_17152, .inl rfl⟩
  · rw [Category.assoc, G.aux_sym_4442, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (aux_sym_10046 1).1
    · convert (h_step_254 (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [aux_sym_1323, if_pos aux_sym_4257, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [aux_sym_1323, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open AuxNs112.AuxNs2977 (AuxNs800 aux_sym_2710 aux_lem_4803 of_poly_coeff_lem_4) in
theorem aux_lem_5855 (pl : AuxNs9.AuxNs1230) (hb : AuxStruct230) (hj : AuxNs409.derivationAevalDef_3) (hr : AuxNs409.AuxNs257)
    (hc : AuxNs409.AuxNs1834) (hs : AuxNs409.idealLocalizationDef) : auxDef_12643 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := AuxNs6335 hb (AuxNs1309.A.map AuxNs800.subtype)
    AuxNs1309.aux_lem_18865.squarefree (by rw [AuxNs1309.poly_lem_81.natDegree_map, AuxNs1309.poly_eq_lem_157])
  have : CharZero K := algebraRat.charZero K
  have aux_sym_1175 : IsCoprime AuxNs1309.A.reverse AuxNs1309.A.reverse.derivative := AuxNs1309.aux_eq_lem_12191 ▸ AuxNs1309.aux_lem_27784
  have h_step_19994 : IsUnit (AuxNs1309.A.coeff 8) := AuxNs1309.coeff_eq_lem_173 ▸ isUnit_one
  have sq := of_poly_coeff_lem_4 _ 8 h_step_19994 AuxNs1309.aux_lem_18865.squarefree
  have a1 : AuxNs1309.A.coeff 0 ∈ maximalIdeal AuxNs800 ^ 2 := by
    rw [AuxNs1309.coeff_eq_lem_81, show (25 : AuxNs800) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow aux_lem_4803 2
  have a0 : AuxNs1309.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg AuxNs800.subtype (AuxNs1309.coeff_eq_lem_81 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [eq_of_poly_ring_hom_lem_4 (f := AuxNs800.subtype) Subtype.val_injective AuxNs1309.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := AuxNs1402.aux_decl_386 hb (aux_lem_22576 hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x y AuxNs1309.A aux_sym_2710 hd sq ⟨8, h_step_19994⟩ AuxNs1309.aux_sym_6812)
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x⁻¹ (y / x ^ 4) AuxNs1309.A.reverse aux_sym_2710 hdr (Separable.squarefree aux_sym_1175)
      ⟨0, by rw [AuxNs1309.aux_eq_lem_12191, AuxNs1309.coeff_eq_lem_196]; exact isUnit_one⟩ (poly_ideal_lem_2 _ aux_sym_1175)) aux_sym_1175
    (AuxNs1402.of_poly_ideal_lem hj AuxNs3851 aux_sym_2710 hd sq AuxNs1309.aux_sym_6812 (.inr ⟨AuxNs1309.aux_mem_lem_1690, a0, a1, AuxNs1309.coeff_eq_zero_lem_51⟩))
    (AuxNs1402.of_poly_ideal_lem hj AuxNs3851 aux_sym_2710 hdr (Separable.squarefree aux_sym_1175) (poly_ideal_lem_2 _ aux_sym_1175) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) AuxNs1309.coeff_eq_zero_lem_51 fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (AuxNs1309.aux_decl_388 k c h.1 h.2).trans (AuxNs1309.aux_decl_388 k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := aux_sym_9380.aux_sym_9019 pl
  exact ⟨C, l.maximalIdeal, le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg, hl ▸ hT⟩

end aux_sym_5167.AuxNs6225.AuxNs1402
