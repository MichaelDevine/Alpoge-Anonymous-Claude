import Proofs.Scheme.SchemeNumberFieldKaehler6
import Proofs.Scheme.SchemeSheafNumberFieldEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly27

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open CategoryTheory AuxNs2369 AlgebraicGeometry Polynomial IntermediateField AuxNs112 IsLocalRing KaehlerDifferential
open AuxNs1402 (derivationIdealAlgHomDef aux_sym_2433)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem aux_lem_425 (hK : Scheme.AuxStruct70) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (aux_sym_354 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : aux_sym_354 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ aux_sym_5398 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ aux_sym_5398 z) : z ∈ j.opensRange := by
  refine aux_mem_lem_2608 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem aux_decl_386 (hk : Scheme.AuxStruct70) (hB : AuxStruct230) (hS : auxDef_12058) (hC : AuxNs409.AuxNs1834) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : auxDef_3164 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : DerivationPolyAlgHomStruct O x a)
    (h2 : DerivationPolyAlgHomStruct O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivationIdealAlgHomDef O x y n)
    (h4 : derivationIdealAlgHomDef O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : AuxNs2369 F, Nonempty (C.field ≃ₐ[F] K) ∧ schemeDef_211 C O n ∧ schemeFinsetSumDef C O n := by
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
  have ga := Scheme.AuxNs4898.aux_lem_27281 c1
  have gb := Scheme.AuxNs4898.aux_lem_27281 h_step_17152
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ aux_sym_5398 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (aux_sym_10046 b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ aux_sym_5398 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (h_step_254 b).1 z hz
  have aux_sym_5928 : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [aux_sym_11010, aux_sym_7854, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have aux_sym_692 : ∀ z, z ∈ G.a.opensRange ↔ u ∈ aux_sym_5398 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (aux_lem_425 hk G.t G.a ga aux_sym_10146 (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (aux_sym_5928 z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ aux_sym_5398 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (aux_lem_425 hk G.t G.b gb h_step_38829 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (aux_sym_5928 z h')) _)⟩
  have one : ∀ z : G.X, AuxNs5534 z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at aux_sym_7858
  obtain ⟨c, aux_sym_741, aux_sym_3044⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have aux_sym_2818 : schemeDef_130 c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [aux_sym_741 z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [aux_sym_3044 z hz, pow_one, one_div]
        exact ⟨(ub z).1 (aux_sym_5928 z hz), iff_of_false hz fun h => hz ((aux_sym_692 z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, aux_sym_5928 y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [aux_sym_741 z hz, one_pow, div_one, ub]
        exact ⟨(aux_sym_692 z).1 hz, fun h => ⟨u0, (aux_sym_692 z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [aux_sym_3044 z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (aux_sym_5928 z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ IsNodalChart2 G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      AuxNs5534 z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → AuxNs3422 G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [aux_sym_741 y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [aux_sym_741 z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (aux_sym_354 O x), rfl⟩ := hz
      rw [AuxNs4023.localization_iff_of_scheme_alg_hom_lem G.t G.a G.aux_sym_4442 r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := aux_sym_4544 r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [aux_sym_3044 y hy, ← aux_sym_7858]
      refine ⟨aux_sym_5928 y hy, h_step_17152, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [aux_sym_741 z h, div_one]
          exact ⟨u0, (aux_sym_692 z).1 h, (ub z).1 hz⟩
        · rw [aux_sym_3044 z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (aux_sym_354 O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, aux_sym_6713, aux_sym_10916, -, aux_sym_3824⟩ := h2.aux_sym_1508
        rw [AuxNs4023.localization_iff_of_scheme_alg_hom_lem G.t G.b G.alg_hom_fld_32 r, hS _ _ δ₁ aux_sym_10916 aux_sym_6713 r.asIdeal] at h
        obtain ⟨E'⟩ := aux_sym_3824 r.asIdeal.ResidueField
        obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', aux_sym_6589⟩ := hc
        simpa [aux_sym_3055, aux_sym_2416] using congrArg (aeval w) aux_sym_6589
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, aux_sym_2818, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, aux_sym_2818, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, aux_sym_1323 ▸ aux_sym_1492⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.aux_sym_4442, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, aux_sym_1323]
    exact (if_neg aux_sym_1492).ge

open NumberField AuxNs5946 AuxNs1402.AuxNs1223 in
open AuxNs112.AuxNs2977 (AuxNs800 aux_sym_2710 alg_hom_lem_199 aux_lem_4803 of_poly_coeff_lem_4) in
theorem aux_sym_7348 (g : aux_sym_3661.AuxStruct184) (aux_sym_3501 : AuxNs6291.AuxNs6813.algHomDef_105) (hb : AuxStruct230) (hj : AuxNs409.derivationAevalDef_3)
    (hr : AuxNs409.AuxNs257) (hc : AuxNs409.AuxNs1834) (hs : AuxNs409.idealLocalizationDef) : auxDef_11172 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_7587, aux_sym_1301⟩ := coeff_eq_zero_lem_58 (c : AuxNs800)
  have a1 : (c : AuxNs800) ∈ maximalIdeal AuxNs800 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow aux_lem_4803 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : AuxNs800) ^ 3) ^ 2) := .mul (by simpa using alg_hom_lem_199 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : AuxNs800.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : AuxNs800)).map AuxNs800.subtype) := by
    rw [aux_eq_lem_7535]
    exact (aux_lem_466 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map AuxNs800.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := AuxNs6335 hb _ sep (by rw [aux_eq_lem_7535, poly_eq_lem_157])
  have : CharZero K := algebraRat.charZero K
  have aux_sym_3129 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have aux_sym_1175 := aux_lem_27784 u
  have h_step_19994 : IsUnit ((A (c : AuxNs800)).coeff 8) := aux_sym_7587 ▸ isUnit_one
  have sq := of_poly_coeff_lem_4 _ 8 h_step_19994 sep
  rw [eq_of_poly_ring_hom_lem_4 (f := AuxNs800.subtype) Subtype.val_injective, aux_eq_lem_12191] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := aux_decl_386 g.aux_sym_6791 hb (aux_lem_22576 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero aux_sym_3129)
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x y _ aux_sym_2710 hd sq ⟨8, h_step_19994⟩ (aux_sym_6812 u))
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x⁻¹ (y / x ^ 4) _ aux_sym_2710 hdr (Separable.squarefree aux_sym_1175)
      ⟨0, aux_sym_1301 ▸ isUnit_one⟩ (poly_ideal_lem_2 _ aux_sym_1175)) aux_sym_1175
    (AuxNs1402.of_poly_ideal_lem (n := m) hj AuxNs3851 aux_sym_2710 hd sq (aux_sym_6812 u)
      (.inr ⟨aux_mem_lem_1690 u, fun h => q0 (by rw [← aux_sym_5270, h, map_zero]), by rwa [aux_sym_5270], aux_sym_5336⟩))
    (AuxNs1402.of_poly_ideal_lem hj AuxNs3851 aux_sym_2710 hdr (Separable.squarefree aux_sym_1175) (poly_ideal_lem_2 _ aux_sym_1175) (.inl rfl))
    (by rwa [aux_sym_5270]) aux_sym_5336 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (aux_decl_388 u k a h.1 h.2).trans (aux_decl_388 u k d h'.1 h'.2).symm
  obtain ⟨l, aux_sym_10256, hl⟩ := aux_sym_9380.aux_sym_9019 g.place
  have h3 := le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg
  have h0 : ¬schemeDef_136 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := aux_sym_3661.AuxNs4290 g.aux_sym_6791 ℚ C
    obtain ⟨K', _, _, _, _, j, P, aux_sym_3262, gen, -, -, rat⟩ :=
      aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, aux_eq_lem_7535, map_natCast]
      simp [A]
    have top : adjoin aux_sym_7787 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (aux_sym_3262.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin aux_sym_7787 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin aux_sym_7787 {ι _, ι y} (by simp)
        · exact subset_adjoin aux_sym_7787 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.aux_sym_5632.aux_sym_4124 aux_sym_7787 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap aux_sym_7787 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := AuxNs6291.AuxNs699.aux_sym_1031 (k := aux_sym_7787) (F := K')
      have h2 : adjoin aux_sym_7787 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have aux_sym_10513 : P.AuxNs243 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact of_number_field_place_lem_3 g.aux_sym_5632 aux_sym_3501 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr aux_sym_3129) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 aux_sym_10513 aux_sym_10256
      (aux_sym_3661.aux_lem_30692 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_10633 g.fld_2601 ℚ K' C j aux_sym_3262 n P _ l 0 (by omega) rat aux_sym_10513 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem aux_sym_7810 (h : auxDef_11172) : auxDef_13111 :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end aux_sym_5167.AuxNs6225.AuxNs99
