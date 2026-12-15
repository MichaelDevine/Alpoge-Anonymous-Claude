import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace ArtinGaloisFieldNs10
open Polynomial IntermediateField

theorem schemes_curves_ne_of_nat_deg_lem {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree core_arithmetic_eq_zero_lem_46]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos core_arithmetic_eq_zero_lem_46).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff core_arithmetic_eq_zero_lem_46).1 (by omega)
      exact not_isUnit_X_sub_C a (hf (X - C a) (by rwa [← pow_two]))
    omega
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap k[X] (RatFunc k) b.denom ≠ 0 := by
    intro h; exact hq (hinj (by rw [h, map_zero]))
  have key : b.num ^ 2 = f * b.denom ^ 2 := by
    apply hinj
    rw [← b.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    simp only [map_pow, map_mul]
    exact hb
  have hp : b.num ≠ 0 := by
    intro h0
    rw [h0] at key
    have : f * b.denom ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact core_arithmetic_eq_zero_lem_46 h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have matrix_linear_eq_lem_9940 := congrArg (rootMultiplicity a) key
  omega

def witt_subspace_eq_of_mvpoly_poly_lem {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (witt_subspace_eq_of_mvpoly_poly_lem f))]

def coeff_abs_eq_zero_lem : AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f) := algebraMap (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f)) RatFunc.X

theorem artin_galois_eq_lem_10010 (p : k[X]) :
    aeval (coeff_abs_eq_zero_lem f) p =
      algebraMap (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [coeff_abs_eq_zero_lem, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem matrix_linear_mem_of_mvpoly_poly_lem (E : IntermediateField k (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f))) (ht : coeff_abs_eq_zero_lem f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (coeff_abs_eq_zero_lem f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← artin_galois_eq_lem_10010, ← artin_galois_eq_lem_10010]
  exact div_mem (hp _) (hp _)

theorem finrank_ne_zero_lem_24 : Module.finrank (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f)) = 2 := by
  have h0 : witt_subspace_eq_of_mvpoly_poly_lem f ≠ 0 := (Fact.out : Irreducible (witt_subspace_eq_of_mvpoly_poly_lem f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, witt_subspace_eq_of_mvpoly_poly_lem, natDegree_X_pow_sub_C]

theorem finrank_eq_lem_280 :
    Module.finrank k⟮coeff_abs_eq_zero_lem f⟯ (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f)) = 2 := by
  let φ : RatFunc k →+* k⟮coeff_abs_eq_zero_lem f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f))).codRestrict k⟮coeff_abs_eq_zero_lem f⟯
      (matrix_linear_mem_of_mvpoly_poly_lem f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f))
    have hle : k⟮coeff_abs_eq_zero_lem f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (witt_subspace_eq_of_mvpoly_poly_lem f))) (by ext r; rfl)]
  exact finrank_ne_zero_lem_24 f

theorem artin_galois_eq_lem_7558 : k⟮coeff_abs_eq_zero_lem f, AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : coeff_abs_eq_zero_lem f ∈ k⟮coeff_abs_eq_zero_lem f, AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f) ∈ k⟮coeff_abs_eq_zero_lem f, AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (matrix_linear_mem_of_mvpoly_poly_lem f _ ht _) (pow_mem hy i)

theorem core_arithmetic_eq_lem_4912 : AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f) ^ 2 = aeval (coeff_abs_eq_zero_lem f) f := by
  have h : eval₂ (AdjoinRoot.of (witt_subspace_eq_of_mvpoly_poly_lem f)) (AdjoinRoot.root (witt_subspace_eq_of_mvpoly_poly_lem f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (witt_subspace_eq_of_mvpoly_poly_lem f)
  rw [artin_galois_eq_lem_10010]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end ArtinGaloisFieldNs10

theorem ArtinGaloisFieldNs10 : CombinatoricsGraphNs30 := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (ArtinGaloisFieldNs10.witt_subspace_eq_of_mvpoly_poly_lem f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (ArtinGaloisFieldNs10.schemes_curves_ne_of_nat_deg_lem f hf hd)
  have : Fact (Irreducible (ArtinGaloisFieldNs10.witt_subspace_eq_of_mvpoly_poly_lem f)) := ⟨hirr⟩
  have matrix_linear_mem_lem_1702 : Transcendental k (ArtinGaloisFieldNs10.coeff_abs_eq_zero_lem f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (ArtinGaloisFieldNs10.witt_subspace_eq_of_mvpoly_poly_lem f))).injective).2
      RatFunc.transcendental_X
  have hfin := ArtinGaloisFieldNs10.finrank_eq_lem_280 f
  refine ⟨AdjoinRoot (ArtinGaloisFieldNs10.witt_subspace_eq_of_mvpoly_poly_lem f), inferInstance, inferInstance, ArtinGaloisFieldNs10.coeff_abs_eq_zero_lem f,
    AdjoinRoot.root _, ⟨⟨ArtinGaloisFieldNs10.coeff_abs_eq_zero_lem f, matrix_linear_mem_lem_1702,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    matrix_linear_mem_lem_1702, ArtinGaloisFieldNs10.artin_galois_eq_lem_7558 f, ArtinGaloisFieldNs10.core_arithmetic_eq_lem_4912 f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end Arithmetic2.PlaneOctic
