import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs6617
open Polynomial IntermediateField

theorem poly_alg_hom_ne_lem {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have aux_sym_706 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree aux_sym_706]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos aux_sym_706).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff aux_sym_706).1 (by omega)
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
    · exact aux_sym_706 h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero aux_sym_706 (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have aux_sym_7858 := congrArg (rootMultiplicity a) key
  omega

def aux_decl_80 {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (aux_decl_80 f))]

def aux_decl_268 : AdjoinRoot (aux_decl_80 f) := algebraMap (RatFunc k) (AdjoinRoot (aux_decl_80 f)) RatFunc.X

theorem poly_alg_hom_lem_32 (p : k[X]) :
    aeval (aux_decl_268 f) p =
      algebraMap (RatFunc k) (AdjoinRoot (aux_decl_80 f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [aux_decl_268, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem aux_mem_lem_23 (E : IntermediateField k (AdjoinRoot (aux_decl_80 f))) (ht : aux_decl_268 f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (aux_decl_80 f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (aux_decl_268 f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← poly_alg_hom_lem_32, ← poly_alg_hom_lem_32]
  exact div_mem (hp _) (hp _)

theorem finrank_eq_lem_72 : Module.finrank (RatFunc k) (AdjoinRoot (aux_decl_80 f)) = 2 := by
  have h0 : aux_decl_80 f ≠ 0 := (Fact.out : Irreducible (aux_decl_80 f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, aux_decl_80, natDegree_X_pow_sub_C]

theorem finrank_eq_lem_70 :
    Module.finrank k⟮aux_decl_268 f⟯ (AdjoinRoot (aux_decl_80 f)) = 2 := by
  let φ : RatFunc k →+* k⟮aux_decl_268 f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (aux_decl_80 f))).codRestrict k⟮aux_decl_268 f⟯
      (aux_mem_lem_23 f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (aux_decl_80 f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (aux_decl_80 f))
    have hle : k⟮aux_decl_268 f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (aux_decl_80 f))) (by ext r; rfl)]
  exact finrank_eq_lem_72 f

theorem aux_eq_lem_12010 : k⟮aux_decl_268 f, AdjoinRoot.root (aux_decl_80 f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : aux_decl_268 f ∈ k⟮aux_decl_268 f, AdjoinRoot.root (aux_decl_80 f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (aux_decl_80 f) ∈ k⟮aux_decl_268 f, AdjoinRoot.root (aux_decl_80 f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (aux_mem_lem_23 f _ ht _) (pow_mem hy i)

theorem aux_eq_lem_3306 : AdjoinRoot.root (aux_decl_80 f) ^ 2 = aeval (aux_decl_268 f) f := by
  have h : eval₂ (AdjoinRoot.of (aux_decl_80 f)) (AdjoinRoot.root (aux_decl_80 f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (aux_decl_80 f)
  rw [poly_alg_hom_lem_32]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end AuxNs6617

theorem AuxNs6617 : aux_sym_280 := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (AuxNs6617.aux_decl_80 f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (AuxNs6617.poly_alg_hom_ne_lem f hf hd)
  have : Fact (Irreducible (AuxNs6617.aux_decl_80 f)) := ⟨hirr⟩
  have aux_sym_6778 : Transcendental k (AuxNs6617.aux_decl_268 f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (AuxNs6617.aux_decl_80 f))).injective).2
      RatFunc.transcendental_X
  have hfin := AuxNs6617.finrank_eq_lem_70 f
  refine ⟨AdjoinRoot (AuxNs6617.aux_decl_80 f), inferInstance, inferInstance, AuxNs6617.aux_decl_268 f,
    AdjoinRoot.root _, ⟨⟨AuxNs6617.aux_decl_268 f, aux_sym_6778,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    aux_sym_6778, AuxNs6617.aux_eq_lem_12010 f, AuxNs6617.aux_eq_lem_3306 f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end aux_sym_5167.AuxNs2095
