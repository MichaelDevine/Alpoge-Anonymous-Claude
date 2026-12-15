import Proofs.MatrixLinear.PolynomialRingsNsHelpersMatrixLinearFinite
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs628
open MvPolynomial Set PolynomialRingsNs
open scoped IntermediateField
noncomputable section
variable {k K ι ν : Type} [Field k] [Field K] [Algebra k K]
theorem val {v : Place k K} {α : ν → K} {t : ν → k} (h : ∀ j, v.ArtinGaloisNs3068 (α j - algebraMap k K (t j)) 1) (P : MvPolynomial ν k) (z : aeval α P = 0) : aeval t P = 0 := by
  have q : ∀ P : MvPolynomial ν k, v.ArtinGaloisNs3068 (aeval α P - algebraMap k K (aeval t P)) 1 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C, aeval_C, Algebra.algebraMap_self_apply, sub_self]; exact v.artin_galois_iff_lem_442.2 (.inl rfl)
    | add p q a b => rw [map_add, map_add, map_add, add_sub_add_comm]; exact a.add b
    | mul_X p i a =>
      have := ((a.mul (h i)).mono (m := 1) (by norm_num)).add ((a.mul (v.artin_galois_eq_lem_1500 (t i))).add (((v.artin_galois_eq_lem_1500 (aeval t p)).mul (h i)).mono (by norm_num)))
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X]
      convert this using 1
      ring
  have := (q P).mvpoly_poly_eq_lem_14
  rwa [z, zero_sub, neg_neg, v.artin_galois_iff_lem_154] at this
theorem polynomial_rings_mem_of_has_deriv_deriv_lem [IsAlgClosed k] [CharZero k] [Fintype ι] [Fintype ν] {ξ : ν → K} {a : ι → ν → k} (hy : AlgebraicIndependent k fun i => ∑ j, a i j • ξ j)
    (hi : ∀ l, IsIntegral (Algebra.adjoin k (range fun i => ∑ j, a i j • ξ j)) (ξ l)) {x : ν → k} (hx : ∀ P : MvPolynomial ν k, aeval ξ P = 0 → aeval x P = 0) {i₀ : ι}
    (p0 : ∑ j, a i₀ j * x j ≠ 0) : ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : MatrixLinearNs232 k E) (α : ν → E) (v v' : Place k E) (s : ν → k),
      (∀ P : MvPolynomial ν k, aeval ξ P = 0 → aeval α P = 0) ∧ (∀ j, v.ArtinGaloisNs3068 (α j - algebraMap k E (x j)) 1) ∧ (∀ j, v'.ArtinGaloisNs3068 (α j - algebraMap k E (s j)) 1) ∧ ∀ i, ∑ j, a i j * s j = 0 := by
  let S := Algebra.adjoin k (range ξ)
  let val_fld_48 : ν → S := fun j => ⟨ξ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have ev : ∀ P : MvPolynomial ν k, ((aeval val_fld_48 P : S) : K) = aeval ξ P := fun P => comp_aeval_apply val_fld_48 S.val P
  have sj : Function.Surjective (aeval val_fld_48 : MvPolynomial ν k →ₐ[k] S) := fun b => by
    obtain ⟨P, hP⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le b.2
    exact ⟨P, Subtype.ext ((ev P).trans hP)⟩
  let g : MvPolynomial ι k →ₐ[k] S := aeval fun i => ∑ j, a i j • val_fld_48 j
  have hg : ∀ (B : Type) [CommRing B] [Algebra k B] (f : S →ₐ[k] B) G, f (g G) = aeval (fun i => ∑ j, a i j • f (val_fld_48 j)) G := fun B _ _ f G => by
    rw [comp_aeval_apply]; simp only [map_sum, map_smul]
  let _i : Algebra (MvPolynomial ι k) S := g.toRingHom.toAlgebra
  let _i : Algebra (MvPolynomial ι k) K := ((algebraMap S K).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have _i : IsScalarTower (MvPolynomial ι k) S K := .of_algebraMap_eq fun _ => rfl
  have _i : FaithfulSMul (MvPolynomial ι k) S := (faithfulSMul_iff_algebraMap_injective _ _).2 fun G G' e => hy ((hg K S.val G).symm.trans ((congrArg S.val e).trans (hg K S.val G')))
  have _i : Algebra.IsIntegral (MvPolynomial ι k) S := ⟨fun b => by
    obtain ⟨P, rfl⟩ := sj b
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C, ← g.commutes]; exact isIntegral_algebraMap
    | add p q u w => rw [map_add]; exact u.add w
    | mul_X p l u =>
      rw [map_mul, aeval_X]
      refine u.mul ((isIntegral_algebraMap_iff (B := K)).1 ((hi l).map_of_comp_eq hy.aevalEquiv.symm.toRingHom (RingHom.id K) (RingHom.ext fun b => ?_)))
      obtain ⟨G, rfl⟩ := hy.aevalEquiv.surjective b
      exact (congrArg (algebraMap _ K) (hy.aevalEquiv.symm_apply_apply G)).trans ((hg K S.val G).trans (hy.algebraMap_aevalEquiv G).symm)⟩
  obtain ⟨ex, hex⟩ : ∃ ex : S →ₐ[k] k, ∀ P, ex (aeval val_fld_48 P) = aeval x P :=
    ⟨AlgHom.liftOfSurjective _ sj (aeval x) fun P m => hx P ((ev P).symm.trans (congrArg Subtype.val m)), AlgHom.liftOfSurjective_apply _ _ _ _⟩
  have tot_deg_le_lem_164 : ∀ j, ex (val_fld_48 j) = x j := fun j => by have := hex (X j); rwa [aeval_X, aeval_X] at this
  obtain ⟨p, hp⟩ : ∃ p : ι → k, ∀ i, ∑ j, a i j * x j = p i := ⟨_, fun _ => rfl⟩
  rw [hp] at p0
  let φ : MvPolynomial ι k →ₐ[k] Polynomial k := aeval fun i => p i • Polynomial.X
  have hφ : ∀ (B : Type) [CommRing B] [Algebra k B] (t : B) G, Polynomial.aeval t (φ G) = aeval (fun i => p i • t) G := fun B _ _ t G => by
    rw [comp_aeval_apply]; simp only [map_smul, Polynomial.aeval_X]
  have _i : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  have _i : (RingHom.ker ex).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, le, _, lo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker φ) (q := (RingHom.ker ex).under (MvPolynomial ι k)) (RingHom.ker ex) fun G m => by
    have := hφ k 1 G
    rw [show φ G = 0 from m, map_zero] at this
    show ex (g G) = 0
    rw [hg, this]
    simp only [tot_deg_le_lem_164, smul_eq_mul, hp, mul_one]
  let E := Q.ResidueField
  let f : S →ₐ[k] E := IsScalarTower.toAlgHom k S E
  have linear_recurrence_eq_lem_96 : ∀ b, f b = 0 ↔ b ∈ Q := fun b => Ideal.algebraMap_residueField_eq_zero
  have fg : ∀ G, f (g G) = 0 ↔ φ G = 0 := fun G => (linear_recurrence_eq_lem_96 _).trans (SetLike.ext_iff.1 lo.over G).symm
  obtain ⟨T, hT⟩ : ∃ T : E, ∀ i, ∑ j, a i j • f (val_fld_48 j) = p i • T := ⟨(p i₀)⁻¹ • ∑ j, a i₀ j • f (val_fld_48 j), fun i => by
    have := (fg (X i - p i • (p i₀)⁻¹ • X i₀)).2 (by simp only [φ, map_sub, map_smul, aeval_X, inv_smul_smul₀ p0, sub_self])
    rwa [hg, map_sub, map_smul, map_smul, aeval_X, aeval_X, sub_eq_zero] at this⟩
  have artinGaloisDef_540 : ∀ G, f (g G) = aeval (fun i => p i • T) G := fun G => by rw [hg, _root_.funext hT]
  have coreArithmeticDef_1746 : Transcendental k T := fun ⟨u, u0, e⟩ => u0 (by
    have q : φ (Polynomial.aeval ((p i₀)⁻¹ • X i₀) u) = u := by
      rw [← Polynomial.aeval_algHom_apply, map_smul, aeval_X, inv_smul_smul₀ p0, Polynomial.aeval_X_left_apply]
    rw [← q, ← fg, artinGaloisDef_540, ← hφ, q, e])
  have mem : ∀ B : Subring E, (∀ c, algebraMap k E c ∈ B) → T ∈ B → ∀ b, IsIntegral B (f b) := fun B o t b =>
    (Algebra.IsIntegral.isIntegral (R := MvPolynomial ι k) b).map_of_comp_eq ((f.comp g).toRingHom.codRestrict B fun G => by
      show f (g G) ∈ B
      rw [artinGaloisDef_540]
      exact eval₂_mem (fun _ _ => o _) fun i => by rw [Algebra.smul_def]; exact B.mul_mem (o _) t) f.toRingHom rfl
  have _i : Algebra.FiniteType k S := .of_surjective _ sj
  have _i : Algebra.EssFiniteType k E := .comp k S E
  have _i : Algebra.EssFiniteType k⟮T⟯ E := .of_comp k _ E
  have _i : Algebra.IsAlgebraic k⟮T⟯ E := ⟨fun z => by
    have i : ∀ b : S ⧸ Q, IsIntegral k⟮T⟯ (algebraMap _ E b) := fun b => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact mem k⟮T⟯.toSubring k⟮T⟯.algebraMap_mem (IntermediateField.mem_adjoin_simple_self k T) b
    obtain ⟨u, w, -, rfl⟩ := IsFractionRing.div_surjective (S ⧸ Q) z
    rw [div_eq_mul_inv]
    exact (i u).isAlgebraic.mul (i w).isAlgebraic.inv⟩
  have matrix_linear_eq_lem_2250 : MatrixLinearNs232 k E := ⟨T, coreArithmeticDef_1746, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
  have fa : ∀ P : MvPolynomial ν k, aeval (fun j => f (val_fld_48 j)) P = f (aeval val_fld_48 P) := fun P => (comp_aeval_apply val_fld_48 f P).symm
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_prop_of_mvpoly_poly_lem_222 (fun j => f (val_fld_48 j)) x (by_contra fun n => coreArithmeticDef_1746 (by
    rw [← inv_smul_smul₀ p0 T, ← hT]
    exact ((IsIntegral.sum _ fun j _ => (IsAlgebraic.isIntegral (by_contra fun q => n ⟨j, q⟩)).smul _).smul _).isAlgebraic))
    fun P z => (hex P).symm.trans (le ((linear_recurrence_eq_lem_96 _).1 ((fa P).symm.trans z)))
  obtain ⟨w, hw⟩ := matrix_linear_prop_of_mvpoly_poly_lem_222 (fun _ : Unit => T) 0 ⟨(), coreArithmeticDef_1746⟩ fun P z => by
    rw [(algebraicIndependent_unique_type_iff.2 coreArithmeticDef_1746).eq_zero_of_aeval_eq_zero P z, map_zero]
  have h_mem_hyp_3980 : w.ArtinGaloisNs3068 T 1 := by simpa using hw ()
  choose s hs using fun j => w.abelian_heights_prop_of_mvpoly_poly_lem_34 (u := f (val_fld_48 j)) (by
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral w.val.valuationSubring (f (val_fld_48 j)) from
      mem w.val.valuationSubring.toSubring (fun c => w.artin_galois_iff_lem_30.1 (w.artin_galois_eq_lem_1500 c)) (w.artin_galois_iff_lem_30.1 (h_mem_hyp_3980.mono zero_le_one)) _)
    exact w.artin_galois_iff_lem_30.2 (hc ▸ c.2))
  refine ⟨E, inferInstance, inferInstance, matrix_linear_eq_lem_2250, _, v, w, s, fun P z => by rw [fa, show aeval val_fld_48 P = 0 from Subtype.ext ((ev P).trans z), map_zero], core_arithmetic_eq_lem_15176, hs, fun i => w.artin_galois_iff_lem_154.1 ?_⟩
  have := (h_mem_hyp_3980.smul (p i)).core_arithmetic_prop_lem_12 (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 (s := Finset.univ) fun j _ => (hs j).smul (a i j))
  simp only [smul_sub, Finset.sum_sub_distrib, hT, sub_sub_cancel] at this
  simpa only [map_sum, map_mul, Algebra.smul_def] using this
end
end UniformPoints2.ArtinGaloisNs628
