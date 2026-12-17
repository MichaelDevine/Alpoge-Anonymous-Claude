import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

namespace AuxNs6180

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem eq_of_ring_hom_lem_452 (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem aux_eq_lem_195 (D : aux_sym_126 R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := eq_of_ring_hom_lem_452 D.toAuxStruct209 ρ σ
  simp only [aux_sym_126.map, h]
  rfl

theorem eq_of_ring_hom_lem_345 (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [AuxStruct209.c, AuxStruct209.map, HahnSeries.map_coeff]

theorem eq_of_ring_hom_lem_424 (D : aux_sym_126 R g n) (ρ : R →+* R') (p : AuxNs73 n) :
    (D.map ρ).aux_sym_201 p = ρ (D.aux_sym_201 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact eq_of_ring_hom_lem_345 D.toAuxStruct209 ρ j w
  · rfl

theorem aux_eq_lem_15516 {C D : AuxStruct209 R g} (hg : C.aux_sym_7455 = D.aux_sym_7455) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
  cases C
  cases D
  simp only [AuxStruct209.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [AuxStruct209.c] using this

theorem aux_eq_lem_504 {C D D' : AuxStruct209 R g} {μ : Rˣ} (h : C.AuxNs4645 μ D) (h' : C.AuxNs4645 μ D') :
    D = D' :=
  aux_eq_lem_15516 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem aux_lem_462 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem of_ring_hom_lem_179 {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : AuxStruct209 R g)
    (h : (D.map ρ).AuxNs285) : D.AuxNs285 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨aux_lem_462 hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [AuxStruct209.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [AuxStruct209.top] using this)

theorem of_laurent_alg_hom_lem (aux_sym_7773 : AuxNs3968.auxDef_12298) {C D E : AuxStruct209 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.AuxNs199 D μ Φ) (h2 : D.AuxNs199 E ν Ψ) : C.AuxNs199 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((aux_sym_7773 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem aux_eq_lem_240 (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem eq_of_laurent_alg_hom_lem_9 (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : aux_sym_42 q (Φ y) = aux_sym_42 p y := by
  unfold aux_sym_42
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem of_ring_hom_lem_37 (hPL : aux_decl_999) (h_step_27164 : AuxNs3968.AuxNs4260) (D : aux_sym_126 R g n) (aux_sym_6589 : D.AuxNs91)
    (ρ : R →+* R') : (D.map ρ).AuxNs91 :=
  ⟨((h_step_27164 R g D.toAuxStruct209 aux_sym_6589.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.toAuxStruct209 aux_sym_6589.1).2 (D.val i) (aux_sym_6589.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem of_ring_hom_lem_62 (hPL : aux_decl_999) (h_step_27164 : AuxNs3968.AuxNs4260) (D : aux_sym_126 R g n) (aux_sym_6589 : D.AuxNs91)
    (ρ : R →+* R') (h : D.aux_sym_9380) : (D.map ρ).aux_sym_9380 := by
  obtain ⟨T, hT, h_step_1243⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← aux_eq_lem_240]
    exact ((h_step_27164 R g D.toAuxStruct209 aux_sym_6589.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h_step_1243 j hj).1
  · rw [← aux_eq_lem_240]
    have := (((hPL R g D.toAuxStruct209 aux_sym_6589.1).2 (D.val i) (aux_sym_6589.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show aux_sym_42 (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (h_step_1243 j hj).2 i, map_zero]

end AuxNs6180

theorem AuxNs6180 : auxDef_6387 := by
  intro aux_sym_7778 g n S₀ Q co cell hg hD K _ _ r M M' aux_sym_4336 _ aux_sym_8119 O ev μ aux_sym_7039 aux_sym_7472 aux_sym_1561
  obtain ⟨h_step_14422, aux_sym_8683, hsurj, aux_sym_5181⟩ := aux_sym_7039
  have := h_step_14422
  have hPL := aux_sym_7778.aux_sym_2087
  have h_step_27164 := aux_sym_7778.cells.aux_sym_10313.aux_sym_9134
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have h_step_41736 : IsUnit (small g : O) := by
    have aux_sym_8036 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using aux_sym_8683 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [aux_sym_8036])⟩
  obtain ⟨a, D, h_step_38058, aux_sym_9897, hnb⟩ := aux_sym_7778.aux_sym_3707.2 O K (Fin r) g n M M' μ hg h_step_41736 aux_sym_4336.2 aux_sym_8119
    (by
      obtain ⟨a, ha⟩ := aux_sym_7472
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, aux_sym_6589⟩ := aux_sym_1561 a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd aux_sym_6589 (not_le.mpr hy))
  rw [hsub] at aux_sym_9897
  obtain ⟨b, h_step_23509⟩ := aux_sym_8119.1 a
  obtain ⟨⟨-, h_step_9951, -⟩, h_step_15798, Φ₁, hΦ₁, -⟩ := id h_step_23509
  obtain ⟨C'', Φ₂, -, h_step_19931, h_step_46319, hΦ₂, -, hn2, -⟩ :=
    (h_step_27164 K g (M' a).toAuxStruct209 h_step_15798.1).2.2.2.2.1 μ
  have h_step_4696 : (M' a).toAuxStruct209.AuxNs4645 μ (D.toAuxStruct209.map O.subtype) :=
    ⟨aux_sym_9897.1, fun j w => aux_sym_9897.2 (Sum.inl (j, w))⟩
  have h_step_24322 : D.toAuxStruct209.map O.subtype = C'' := AuxNs6180.aux_eq_lem_504 h_step_4696 h_step_19931
  have h_step_30864 : D.AuxNs285 := AuxNs6180.of_ring_hom_lem_179 hinj D.toAuxStruct209 (h_step_24322 ▸ hn2 h_step_9951)
  refine ⟨D, Φ₁.trans Φ₂, h_step_38058, h_step_30864, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.toAuxStruct209.AuxNs199 (D.toAuxStruct209.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [h_step_24322]
    simpa using AuxNs6180.of_laurent_alg_hom_lem aux_sym_7778.cells.aux_sym_10313.aux_sym_7914 hΦ₁.1 h_step_46319
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (AuxNs6180.eq_of_laurent_alg_hom_lem_9 μ _ _ (fun l => aux_sym_9897.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro h_step_21078
    have h_step_42838 : IsLocalRing.maximalIdeal O = RingHom.ker ev := aux_sym_5181.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq h_step_42838).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq h_step_42838) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have aux_sym_6589 : (D.map ev).AuxNs91 := AuxNs6180.of_ring_hom_lem_37 hPL h_step_27164 D h_step_38058 ev
    have := AuxNs6180.of_ring_hom_lem_62 hPL h_step_27164 (D.map ev) aux_sym_6589
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) h_step_21078
    rw [AuxNs6180.aux_eq_lem_195, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have h_step_36023 : ∀ p, (M' a).aux_sym_201 p = (D.aux_sym_201 p : K) := by
      intro p
      have := aux_sym_9897.2 p
      rw [AuxNs6180.eq_of_ring_hom_lem_424] at this
      simpa using this.symm
    have hcell : (M' a).aux_sym_7455 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨h_step_15798.1.card, h_step_15798.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have h_step_26686 : D.aux_sym_7455 = cell S := by
      rw [hS]; exact aux_sym_9897.1
    have hdisc := hD.discr O D S h_step_41736 h_step_38058 h_step_30864 h_step_26686
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).aux_sym_201 ∘ co),
      (hD.aux_sym_4531 K M aux_sym_4336 _).2 ⟨b, M' a, by show M.AuxNs6072 (cell S) b (M' a); rw [hS]; exact h_step_23509,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, h_step_36023]
      exact (D.aux_sym_201 _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.aux_sym_201 ∘ co) (Q.δ S l)) := by
        by_contra h_step_13830
        apply hl
        rw [← RingHom.mem_ker, aux_sym_5181]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_step_13830
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).aux_sym_201 ∘ co).2 = fun i => O.subtype (D.aux_sym_201 (co i)) := by
        funext p
        simp [h_step_36023]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
