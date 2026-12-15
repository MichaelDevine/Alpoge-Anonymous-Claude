import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs592

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def IsTensorLiouvilleEqPred10 (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_iff_lem (B : Subalgebra F K) (hB : ArtinGaloisStruct650 B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (IsTensorLiouvilleEqPred10 B W h)) ∧
      (RingHom.ker ((residue W).comp (IsTensorLiouvilleEqPred10 B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (IsTensorLiouvilleEqPred10 B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (IsTensorLiouvilleEqPred10 B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.val_fld_3698
  set q := (residue W).comp (IsTensorLiouvilleEqPred10 B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have coeff_ne_zero_of_val_lem : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal coeff_ne_zero_of_val_lem
  refine ⟨?_, hmax, coeff_ne_zero_of_val_lem, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩, ?_⟩
  have h_ideal_mem_hyp_54 : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, h_ideal_mem_hyp_54, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem matrix_linear_le_of_val_lem_6 (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (det_exists_lem_30 : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (det_exists_lem_30 ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem mvpolyPolyIdealDef_2 (B : Subalgebra F K) (hB : ArtinGaloisStruct650 B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.val_fld_3698
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (IsTensorLiouvilleEqPred10 B (W i) (h i))
  have hq := fun i => norm_iff_lem B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have coeff_ne_zero_of_val_lem : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact matrix_linear_le_of_val_lem_6 B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact matrix_linear_le_of_val_lem_6 B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (coeff_ne_zero_of_val_lem i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (IsTensorLiouvilleEqPred10 B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end MatrixLinearNs592

theorem MatrixLinearNs592 : IsCoreArithmeticEqPred724 := by
  intro b h_step_hyp_56438 hV F _ _ P j hj
  obtain ⟨h_mem_hyp_2840, -, hG, -⟩ := b.words' F P.C
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F P.C.field := h_mem_hyp_2840.1
  obtain ⟨φ, h_step_hyp_13514, h_step_hyp_17360⟩ := b.val_fld_2594 F P.C.field P.C.genus j hG hj.1
  obtain ⟨h_step_hyp_51334, -, h_mem_hyp_1060⟩ := h_step_hyp_56438 F P.C.field P.C.genus j hG hj.1 φ (-(j φ).order).toNat h_step_hyp_13514
    (by omega) (by omega)
  have hB : ArtinGaloisStruct650 (convex_measure_eq_lem_122 F φ) := (b.val_fld_1666 F P.C.field h_step_hyp_31830 φ h_step_hyp_51334).1.1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Algebra.Smooth F (convex_measure_eq_lem_122 F φ) := (b.val_fld_6500 F P.C.field h_step_hyp_31830 _ hB).1
  obtain ⟨hreg, h_step_hyp_28838⟩ := b.prime_abs_eq_lem F P.C.field P.C.genus j hG hj.1
  have mvpoly_poly_coeff_eq_lem_106 : (convex_measure_eq_lem_122 F φ).map j = regularOff j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_mem_hyp_1060 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_mem_hyp_1060 f).2 hf, rfl⟩
  have h_inj_hyp_82 : Function.Injective j := j.toRingHom.injective
  let eB : convex_measure_eq_lem_122 F φ ≃ₐ[F] regularOff j :=
    ((convex_measure_eq_lem_122 F φ).equivMapOfInjective j h_inj_hyp_82).trans (Subalgebra.equivOfEq _ _ mvpoly_poly_coeff_eq_lem_106)
  have heB : ∀ c, ((eB c : regularOff j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨h_step_hyp_30152, val_fld_2332⟩, -⟩ := b.card_le_of_prime_lem_16 F P.C.field P.C.genus j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, h_step_hyp_30152, val_fld_2332⟩, ?_⟩
  obtain ⟨-, eL, h_mem_hyp_3708⟩ := b.val_fld_5968 F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = localRing y.1 := fun y => (h_mem_hyp_3708 y.1).1
  have h_step_hyp_63254 : Function.Injective W := fun y y' h_step_hyp_19990 =>
    Subtype.ext (eL.injective (Subtype.ext h_step_hyp_19990))
  have h_ne_hyp_326 : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : convex_measure_eq_lem_122 F φ), c.1 ∈ W y := by
    intro y c
    refine (h_mem_hyp_1060 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_and, not_lt] at coeff_ne_zero_of_val_lem
    have hx : W y = (eL P.x.polynomial_rings_prop_lem_22).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(h_mem_hyp_3708 P.x.polynomial_rings_prop_lem_22).1]
      ext z
      change z ∈ W y ↔ z ∈ localRing P.x.polynomial_rings_prop_lem_22
      rw [← hj.2 z]
      exact ⟨coeff_ne_zero_of_val_lem z, h_step_hyp_28838 (W y) (eL y.1).2 coeff_ne_zero_of_val_lem z⟩
    have hyx : y.1 = P.x.polynomial_rings_prop_lem_22 := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ convex_measure_eq_lem_122 F φ, (W y).valuation s = 1 ∧ s * f ∈ convex_measure_eq_lem_122 F φ := by
    intro y
    have hO := b.val_fld_2674 P.C.field (convex_measure_eq_lem_122 F φ).toSubring hB.val_fld_3698 hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, h_step_hyp_17222, hI₀, coeff_ne_zero_of_val_lem, h_integral_hyp_2, hfin, hρ⟩ :=
    MatrixLinearNs592.mvpolyPolyIdealDef_2 (convex_measure_eq_lem_122 F φ) hB W h_step_hyp_63254 h_ne_hyp_326 hsub happ
  let I : Ideal (regularOff j) := Ideal.comap (eB.symm : regularOff j →+* convex_measure_eq_lem_122 F φ) I₀
  have h_iff_hyp_42 : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have h_step_hyp_24160 : I = Ideal.map (eB : convex_measure_eq_lem_122 F φ →+* regularOff j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : convex_measure_eq_lem_122 F φ →+* regularOff j) ((h_iff_hyp_42 a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, h_iff_hyp_42]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a matrix_eq_lem_2288
    have hpre : (eB.symm a).1 = f := h_inj_hyp_82 (by rw [← heB, AlgEquiv.apply_symm_apply, matrix_eq_lem_2288])
    rw [h_iff_hyp_42, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply coeff_ne_zero_of_val_lem
    rw [eq_bot_iff]
    intro c hc
    have h_mem_hyp_3966 : eB c ∈ I := by
      rw [h_iff_hyp_42, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at h_mem_hyp_3966
    rw [Ideal.mem_bot]
    exact eB.injective (h_mem_hyp_3966.trans (map_zero eB).symm)
  · exact h_integral_hyp_2.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB h_step_hyp_24160).symm.toLinearEquiv, hfin,
      Pair.degree_2, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, h_le_hyp_10892, h_step_hyp_53074⟩ := hρ y
    have := h_step_hyp_17222 y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (convex_measure_eq_lem_122 F φ ⧸ p y) ρ h_le_hyp_10892 fun a w hw => ?_).symm
    rw [h_step_hyp_53074 (algebraMap F (convex_measure_eq_lem_122 F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end Arithmetic2.SmoothCurve
