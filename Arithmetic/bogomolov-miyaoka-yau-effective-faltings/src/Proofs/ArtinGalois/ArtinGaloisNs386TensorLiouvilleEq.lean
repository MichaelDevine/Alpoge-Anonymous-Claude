import Proofs.ArtinGalois.ArtinGaloisNs386ArtinGaloisNs2500
import Proofs.ArtinGalois.GenusPolyDerivCoeff
import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.WittSubspace.WittSubspaceNs640IdealPrimeIff

noncomputable section

open NumberField Module IntermediateField IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
open Genus Genus.PolynomialRingsNs50 PolynomialRingsNs482.WittSubspaceNs640

section
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)

private def IsTensorLiouvilleEqPred8 : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem artin_galois_eq_lem_60 (a : R) : (algebraMap R R⸨X⸩ a).map ρ = algebraMap S S⸨X⸩ (ρ a) := by
  rw [matrix_linear_le_lem_1900, matrix_linear_le_lem_1900]
  ext n
  by_cases h : n = 0 <;> simp [h]
end

private theorem artin_galois_exists_lem_264 {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R K} :
    IsIntegrallyClosed S ↔ ∀ y : K, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let j : FractionRing S →ₐ[S] K := IsFractionRing.liftAlgHom (g := Algebra.ofId S K) Subtype.val_injective
  have hj : Function.Injective j := j.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : j (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, j.commutes, j.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff j hj).1 (e ▸ hy))
    rw [← e, ← hc, j.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map j) ⟨a, a.2, ha0, ?_⟩⟩, hj (j.commutes _)⟩
    rw [map_div₀, j.commutes, j.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

variable {k K : Type} [Field k] [Field K] {g : ℕ}

private theorem artin_galois_prop_lem_388 (basis : MatrixLinearNs1716) (ρ : k →+* K) {C : CoreArithmeticNs2430 k g} (hC : C.CoreArithmeticModelNs)
    (h : IsIntegrallyClosed (C.map ρ).ring) : IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 K ρ
  refine artin_galois_exists_lem_264.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring := ((IsTensorLiouvilleEqPred8 ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : IsTensorLiouvilleEqPred8 ρ y ∈ (C.map ρ).ring := artin_galois_exists_lem_264.1 h _
    (hy.map_of_comp_eq φ (IsTensorLiouvilleEqPred8 ρ) (RingHom.ext fun _ => rfl))
    ⟨IsTensorLiouvilleEqPred8 ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (IsTensorLiouvilleEqPred8 ρ).injective ((((basis K g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((IsTensorLiouvilleEqPred8 ρ).toAddMonoidHom.map_finsum_of_preimage_zero (fun x hx => (map_eq_zero (IsTensorLiouvilleEqPred8 ρ)).1 hx) _).trans
    (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

variable [Algebra k K]

private abbrev IsInjExistsPred14 (L : IntermediateField k K) : Algebra k L := inferInstance

private theorem ArtinGaloisNs2500.lift {j : K →ₐ[k] k⸨X⸩} {A : Subalgebra k k⸨X⸩} (h : ArtinGaloisNs2500 j A) :
    ∃ ψ : A →ₐ[k] K, (∀ a, j (ψ a) = a) ∧ Function.Injective ψ ∧ ∀ f, ∃ a b, f = ψ a / ψ b := by
  let ψ : A →ₐ[k] K := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp (Subalgebra.inclusion h.1)
  have hψ : ∀ a, j (ψ a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion h.1 a))
  refine ⟨ψ, hψ, fun a b e => Subtype.ext (by rw [← hψ a, e, hψ]), fun f => ?_⟩
  obtain ⟨c, hc, hc0, hcf⟩ := h.2 f
  refine ⟨⟨_, hcf⟩, ⟨c, hc⟩, j.toRingHom.injective ?_⟩
  change j f = j _
  rw [map_div₀, hψ, hψ]
  exact (mul_div_cancel_left₀ _ hc0).symm

private theorem finrank_matrix_eq_lem {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (ψ : A →ₐ[k] K)
    (inj : Function.Injective ψ) (div : ∀ f, ∃ a b, f = ψ a / ψ b) (y : A) [Module.Finite (Algebra.adjoin k {y}) A] :
    finrank k⟮ψ y⟯ K = finrank (Algebra.adjoin k {y}) A := by
  have image : (Algebra.adjoin k {y}).map ψ = Algebra.adjoin k {ψ y} := ψ.map_adjoin_singleton y
  have mem : ∀ r : Algebra.adjoin k {y}, ψ r ∈ k⟮ψ y⟯ := fun r =>
    algebra_adjoin_le_adjoin k {ψ y} (image.le ⟨r, r.2, rfl⟩)
  letI : Algebra A K := ψ.toRingHom.toAlgebra
  letI : Algebra (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    ((ψ.toRingHom.comp (Algebra.adjoin k {y}).val.toRingHom).codRestrict _ mem).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k {y}) k⟮ψ y⟯ K := .of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : FaithfulSMul (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  haveI : IsFractionRing A K := .of_field _ _ div
  haveI : IsFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ := .of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 z.2
    obtain ⟨a, ha, rfl⟩ := image.ge hr
    obtain ⟨b, hb, rfl⟩ := image.ge hs
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩
  exact congrArg Cardinal.toNat (Algebra.IsAlgebraic.rank_of_isFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ A K)

private theorem artin_galois_eq_lem_4052 (s : WittSubspaceNs56) (hg : 0 < g) {j : K →ₐ[k] k⸨X⸩} {C : CoreArithmeticNs2430 k g} (hC : C.CoreArithmeticModelNs)
    (h : ArtinGaloisNs2500 j C.ring) {φ : K} (hφ : j φ = C.f (2 * g)) : finrank k⟮φ⟯ K = 2 * g := by
  obtain ⟨ψ, hψ, inj, div⟩ := h.lift
  let y : C.ring := ⟨C.f (2 * g), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  obtain ⟨fin, rank⟩ := ((s.val_fld_5536 k g _).2 C hC rfl).2.2 (2 * g) y ((s.val_fld_5560 k g C hC).2.1 _ le_rfl) (by omega)
  obtain rfl : φ = ψ y := j.toRingHom.injective (hφ.trans (hψ y).symm)
  rw [finrank_matrix_eq_lem ψ inj div, rank]

private theorem artin_galois_prop_lem_2210 (s : WittSubspaceNs56) (matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106) (schemes_curves_prop_lem_330 : IsMatrixMatrixEqPred) (hg : 0 < g) (O : ValuationSubring k)
    [PerfectField (ResidueField O)] {w : AbsoluteValue k ℝ} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) {D : CoreArithmeticNs2430 O g} (hD : D.CoreArithmeticModelNs)
    (closed : IsIntegrallyClosed (D.map (residue O)).ring) {j : K →ₐ[k] k⸨X⸩}
    (mvpoly_poly_exists_lem_126 : ArtinGaloisNs2500 j (D.map O.subtype).ring) : IsFinrankSurjAbsIffPred K g w := by
  obtain ⟨ψ, hψ, inj, div⟩ := mvpoly_poly_exists_lem_126.lift
  have hj : Function.Injective j := j.toRingHom.injective
  letI : Algebra (D.map O.subtype).ring K := ψ.toRingHom.toAlgebra
  haveI : FaithfulSMul (D.map O.subtype).ring K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : IsFractionRing (D.map O.subtype).ring K := .of_field _ _ div
  obtain ⟨V, red, ker, H⟩ := matrix_linear_dvd_of_ideal_prime_lem k K O g D hD
  obtain ⟨valid, -, -, mem, -⟩ := (s.val_fld_5560 O g D hD).2.2.2.2.2.1 k O.subtype
  obtain ⟨valid', -, -, mem', -⟩ := (s.val_fld_5560 O g D hD).2.2.2.2.2.1 _ (residue O)
  have lift : ∀ y ∈ D.ring, ∃ h : V, j h = y.map O.subtype ∧ red h = y.map (residue O) := fun y hy => by
    obtain ⟨h, e, e'⟩ := (H ⟨_, mem y hy⟩).2.1 y hy rfl
    exact ⟨h, (congrArg j e).trans (hψ _), e'⟩
  have const : ∀ a, algebraMap k K a ∈ V ↔ a ∈ O := fun a => by
    rw [← ψ.commutes]
    refine (H (algebraMap k _ a)).1.trans ?_
    change ConvexMeasureNs78 O (algebraMap k k⸨X⸩ a) ↔ _
    rw [matrix_linear_le_lem_1900]
    exact ⟨fun h => by simpa using h 0, fun h n => by by_cases e : n = 0 <;> simp [e, h]⟩
  have h_step_hyp_30014 : ∀ c : O, red ⟨_, (const c).2 c.2⟩ = algebraMap _ _ (residue O c) := fun c => by
    obtain ⟨h, e, e'⟩ := lift _ (D.ring.algebraMap_mem c)
    rw [artin_galois_eq_lem_60] at e e'
    rw [← e']
    exact congrArg red (Subtype.ext (hj ((j.commutes _).trans e.symm)))
  have inv : ∀ h : V, red h ≠ 0 → h.1 ≠ 0 ∧ h.1⁻¹ ∈ V := fun h e => by
    refine ⟨fun e₀ => e (by rw [show h = 0 from Subtype.ext e₀, map_zero]), ?_⟩
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 (mt (ker h).2 e))
  let L : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ := Subfield.toIntermediateField
    { red.range with
      inv_mem' := by
        rintro _ ⟨h, rfl⟩
        by_cases e : red h = 0
        · exact ⟨0, by rw [e, inv_zero, map_zero]⟩
        · refine ⟨⟨_, (inv h e).2⟩, eq_inv_of_mul_eq_one_left ?_⟩
          rw [← map_mul, ← red.map_one]
          exact congrArg red (Subtype.ext (inv_mul_cancel₀ (inv h e).1)) }
    fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨_, h_step_hyp_30014 c⟩
  letI := IsInjExistsPred14 L
  have MvpolyPolyStruct94 : ArtinGaloisNs2500 L.val (D.map (residue O)).ring := by
    refine ⟨Algebra.adjoin_le ?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨h, -, e⟩ := lift (D.f l) (Algebra.subset_adjoin ⟨l, rfl⟩)
      exact ⟨⟨_, h, e⟩, rfl⟩
    rintro ⟨_, h, rfl⟩
    change ∃ c ∈ (D.map (residue O)).ring, c ≠ 0 ∧ c * red h ∈ (D.map (residue O)).ring
    by_cases e : red h = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [e, mul_zero]; exact zero_mem _⟩
    obtain ⟨a, b, hab⟩ := div h.1
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (hab.symm.trans_ne (inv h e).1)
    have split : ∀ y, ψ y ≠ 0 → ∃ (c : k) (u : V), red u ≠ 0 ∧ red u ∈ (D.map (residue O)).ring ∧
        ψ y = algebraMap k K c * u := fun y hy => by
      obtain ⟨c, y₀, hy₀, ne, e⟩ := (H y).2.2 fun e => hy (by rw [e, map_zero])
      obtain ⟨u, e₁, e₂⟩ := lift y₀ hy₀
      exact ⟨c, u, e₂.trans_ne ne, e₂ ▸ mem' _ hy₀,
        hj (by rw [hψ, map_mul, j.commutes, e₁, e, polynomial_rings_eq_lem_646])⟩
    obtain ⟨α, u, hu, hu', norm_sum_le_lem_4⟩ := split a ha
    obtain ⟨β, v, core_arithmetic_eq_lem_15176, hv', ev⟩ := split b hb
    have hβ : algebraMap k K β ≠ 0 := left_ne_zero_of_mul (ev.symm.trans_ne hb)
    have key : v.1 * h.1 = algebraMap k K (α / β) * u := by
      have := (inv v core_arithmetic_eq_lem_15176).1
      rw [hab, norm_sum_le_lem_4, ev, map_div₀]
      field_simp
    have hc : α / β ∈ O := by
      rw [← const, ← mul_div_cancel_right₀ (algebraMap k K (α / β)) (inv u hu).1, ← key, div_eq_mul_inv]
      exact mul_mem (mul_mem v.2 h.2) (inv u hu).2
    refine ⟨red v, hv', core_arithmetic_eq_lem_15176, ?_⟩
    rw [← map_mul, show v * h = ⟨_, (const _).2 hc⟩ * u from Subtype.ext key, map_mul, h_step_hyp_30014 ⟨_, hc⟩]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hu'
  obtain ⟨φ, hφ, hφ'⟩ := lift (D.f (2 * g)) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have card_le_of_prime_lem_16 := (s.val_fld_5536 _ g _).2 _ valid' rfl
  refine ⟨V, ResidueField O, L, inferInstance, inferInstance, inferInstance, red.codRestrict L fun h => ⟨h, rfl⟩, φ,
    fun a => (const a).trans (hO a), fun ⟨_, h, e⟩ => ⟨h, Subtype.ext e⟩, Set.ext fun x => ⟨?_, ?_⟩,
    (schemes_curves_prop_lem_330 _ L g L.val _ ⟨card_le_of_prime_lem_16.1, card_le_of_prime_lem_16.2.1⟩ closed MvpolyPolyStruct94).1, fun ⟨c, e⟩ => ?_,
    (artin_galois_eq_lem_4052 s hg valid' MvpolyPolyStruct94 (φ := ⟨_, φ, rfl⟩) hφ').trans (artin_galois_eq_lem_4052 s hg valid mvpoly_poly_exists_lem_126 hφ).symm⟩
  · rintro ⟨⟨_, h⟩, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, Subtype.ext (h_step_hyp_30014 ⟨a, (const a).1 h⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, ⟨_, rfl⟩, Subtype.ext (h_step_hyp_30014 c)⟩
  · have e' : algebraMap _ _ c = (D.map (residue O)).f (2 * g) := (congrArg Subtype.val e).trans hφ'
    have one := ((s.val_fld_5560 _ g _ valid').2.1 _ le_rfl).1
    rw [← e', matrix_linear_le_lem_1900, HahnSeries.coeff_single_of_ne (by omega)] at one
    exact zero_ne_one one

theorem artin_galois_eq_lem_1704 (cells : ConvexMeasureNs20) (matrix_linear_dvd_of_ideal_prime_lem : PolynomialRingsNs106) (schemes_curves_prop_lem_330 : IsMatrixMatrixEqPred) : FinPlaceStruct16 := by
  intro F _ _ g A hg hA
  have s := cells.core_arithmetic_eq_lem_24118
  obtain ⟨C, Φ, hC, -, -, discr, -, hΦ, good⟩ := cells.val_fld_3540 F g A hg hA
  letI := IsInjExistsPred14 (adjoin F (A : Set F⸨X⸩))
  have mvpoly_poly_exists_lem_126 : ArtinGaloisNs2500 (adjoin F (A : Set F⸨X⸩)).val A := by
    refine ⟨fun y hy => ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.1 f.2
    rw [Algebra.adjoin_eq] at ha hb
    change ∃ c ∈ A, c ≠ 0 ∧ c * f.1 ∈ A
    by_cases h : b = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [e, h]⟩
    · exact ⟨b, hb, h, by rwa [e, mul_div_cancel₀ _ h]⟩
  have closed : IsIntegrallyClosed A := by
    have h := artin_galois_prop_lem_388 s.val_fld_5560 _ hC ((discr _ (algebraMap F (AlgebraicClosure F))).1 ⟨(), by simp⟩)
    rw [← hΦ] at h
    exact .of_equiv (Φ.subalgebraMap A).symm.toRingEquiv
  obtain ⟨genus, order, regular⟩ := schemes_curves_prop_lem_330 F _ g _ A hA.2 closed mvpoly_poly_exists_lem_126
  refine ⟨_, inferInstance, inferInstance, _, genus, order, regular, fun w hw => ?_⟩
  obtain ⟨O, D, μ, Ψ, hO, hD, log_eq_lem_108, iso⟩ := good w hw
  let τ : O →+* valuationSubringAtPrime F w.maximalIdeal :=
    O.subtype.codRestrict _ fun a => (ideal_prime_iff_of_fin_place_lem_2 w _).2 ((hO _).1 a.2)
  have valid := ((s.val_fld_5560 O g D hD).2.2.2.2.2.1 _ τ).1
  haveI := schemes_curves_finite_of_ideal_lem w
  let κ := ResidueField (valuationSubringAtPrime F w.maximalIdeal)
  refine artin_galois_prop_lem_2210 s matrix_linear_dvd_of_ideal_prime_lem schemes_curves_prop_lem_330 hg _ (ideal_prime_iff_of_fin_place_lem_2 w) valid (artin_galois_prop_lem_388 s.val_fld_5560
    (algebraMap κ (AlgebraicClosure κ)) ((s.val_fld_5560 _ g _ valid).2.2.2.2.2.1 _ _).1
      ((log_eq_lem_108 _ (((algebraMap κ (AlgebraicClosure κ)).comp (residue _)).comp τ)).1
        ⟨(), (map_one _).trans_ne one_ne_zero⟩)) (j := (Φ.trans Ψ).toAlgHom.comp (adjoin F (A : Set F⸨X⸩)).val) ?_
  have ring : ((D.map τ).map (valuationSubringAtPrime F w.maximalIdeal).subtype).ring =
      A.map (Φ.trans Ψ).toAlgHom := by
    refine iso.2.symm.trans ?_
    rw [← hΦ, Subalgebra.map_map]
    rfl
  rw [ring]
  refine ⟨?_, fun f => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := mvpoly_poly_exists_lem_126.2 f
    exact ⟨_, ⟨c, hc, rfl⟩, (map_ne_zero _).2 hc0, _, hcf, map_mul _ _ _⟩

end Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
