import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2498
open E (AlgClosureLoc10)
open scoped IntermediateField
variable {F L : AlgClosureLoc10} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem artin_galois_mem_lem_222 [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, CoreArithmeticNs3388 F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := PolynomialRingsNs606.PolynomialRingsNs402.artin_galois_eq_lem_8568 F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem artin_galois_eq_lem_290 (a : CoreArithmeticNs3388 L σ τ) (b : CoreArithmeticNs3388 F σ τ) : CoreArithmeticNs3388 (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem artin_galois_mem_lem_182 (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem artin_galois_prop_lem_630 (c : Lie.CombinatoricsGraphNs366 L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (core_arithmetic_exists_lem_50 : θ ≠ 0) (st : star θ = -θ)
    (complex_analytic_eq_lem_432 : CoreArithmeticNs3388 F σ (.refl ℂ)) (k : σ θ = θ) : CoreArithmeticNs3388 L σ (.refl ℂ) := fun z hz => by
  have surjDef_24 : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := complex_analytic_eq_lem_432 _ (r _ (add_mem hz surjDef_24) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := complex_analytic_eq_lem_432 _ (r _ (mul_mem (sub_mem hz surjDef_24) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' core_arithmetic_exists_lem_50, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem artin_galois_mem_lem_210 (c : Lie.CombinatoricsGraphNs366 L) (t : SchemesCurvesNs116 F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have core_arithmetic_exists_lem_50 : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine artin_galois_mem_lem_222 fun σ complex_analytic_eq_lem_432 => ?_
  have k : σ (_ * _) = _ * _ := complex_analytic_eq_lem_432 _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact artin_galois_eq_lem_290 (artin_galois_prop_lem_630 c r m' core_arithmetic_exists_lem_50 st complex_analytic_eq_lem_432 k) complex_analytic_eq_lem_432 z m
  have h_step_hyp_46078 : CoreArithmeticNs3388 F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (complex_analytic_eq_lem_432 x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := artin_galois_eq_lem_290 (artin_galois_prop_lem_630 c r m' core_arithmetic_exists_lem_50 st h_step_hyp_46078 ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) h_step_hyp_46078 z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem artin_galois_eq_lem_6168 (c : Lie.CombinatoricsGraphNs366 L) (t : SchemesCurvesNs116 F) : Lie.CombinatoricsGraphNs366 (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨artin_galois_mem_lem_182 (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      artin_galois_eq_lem_290 (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2498
