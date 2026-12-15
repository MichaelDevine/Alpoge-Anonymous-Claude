module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.ArtinGalois.LogCotangentWittSubspaceEq
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1036

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.CoreArithmeticNs62 L}
    {x : Fin (r + 1) → L} (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem matrix_linear_eq_lem_11204 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) :
    ∃ e, algebraMap E Ω e = c := by
  have IsConvexMeasureExistsPred82 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (IsConvexMeasureExistsPred82.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end PolynomialRingsNs1036

theorem polynomial_rings_eq_lem_1618 : IsPolynomialRingsEqPred1412 := by
  classical
  intro hC G G' hG h_eq_hyp_9156 S g θ hS K _ _ o ζ hgen
  obtain ⟨_, hD, -⟩ := hS
  have h_step_hyp_53530 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  obtain ⟨K₀, _, _, _, _, Z, ⟨h_eq_hyp_7248, ξ, hξ, h_step_hyp_41830, -⟩, h_step_hyp_21332⟩ := S.ArtinGaloisStruct656 hC hgen
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.k K₀).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let x : Option (Fin (S.r + 1)) → K₀ := fun i => i.elim (algebraMap S.k K₀ θ) ξ
  obtain ⟨m, Ω, _, _, _, W, T, hgm, h_le_hyp_11988, hspec, hbasis, hsize, h_eq_hyp_1274⟩ :=
    h_eq_hyp_9156 g (Option (Fin (S.r + 1))) K₀ x (by simp; omega)
  letI : Algebra S.E Ω := ((algebraMap K₀ Ω).comp (algebraMap S.E K₀)).toAlgebra
  letI : Algebra S.k Ω := ((algebraMap K₀ Ω).comp (algebraMap S.k K₀)).toAlgebra
  haveI : IsScalarTower S.E K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K₀ Ω (algebraMap S.k K₀ c) = algebraMap K₀ Ω (algebraMap S.E K₀ (algebraMap S.k S.E c))
    exact congrArg (algebraMap K₀ Ω) (IsScalarTower.algebraMap_apply S.k S.E K₀ c)
  have h_le_hyp_11760 : m ≤ G' g := (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 50 m).trans h_le_hyp_11988
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 49 (G m))
  have h_mem_hyp_1406 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval x h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun coeff_ne_zero_of_val_lem => h_eq_hyp_1274 h hh coeff_ne_zero_of_val_lem hx
  have h_le_hyp_13138 : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 50 m)
  have h_step_hyp_17696 : W none = algebraMap K₀ Ω (algebraMap S.k K₀ θ) := by
    have h_step_hyp_18784 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_mem_hyp_1406 (rename (fun _ => none) μ) ((h_step_hyp_38966.rename _).mono h_le_hyp_13138) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k K₀).toIntAlgHom μ
        rw [h_step_hyp_47262, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := PolynomialRingsNs1036.matrix_linear_eq_lem_11204 (E := S.E) hμ0 h_step_hyp_18784
    have hx0 := hspec (X none - C (algebraMap S.E K₀ e)) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he]
    exact congrArg (algebraMap K₀ Ω) hx0.symm
  let ζ' : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_le_hyp_10960 : ∀ i, aeval ζ' (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_norm_lt_hyp_88⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q x rfl, h_norm_lt_hyp_88]
      exact hξ.2.2 i
    have h := h_mem_hyp_1406 q (hq.mono h_le_hyp_13138) hx0
    rwa [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q W h_step_hyp_17696, h_norm_lt_hyp_88] at h
  have h_step_hyp_19058 : ζ' h_eq_hyp_7248 = 1 := by
    have h := h_mem_hyp_1406 (X (some h_eq_hyp_7248) - 1) (((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  obtain ⟨Z', hZ'⟩ :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_le_hyp_10960 ⟨h_eq_hyp_7248, hξ.1, by rw [h_step_hyp_19058]; exact one_ne_zero⟩
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic K₀ (W none)
    rw [h_step_hyp_17696]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hind : AlgebraicIndependent S.E fun t : T₀ => ζ' t :=
    (hbasis.1.comp e e.injective).restrictScalars (algebraMap S.E K₀).injective
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, Z', h_eq_hyp_7248, ζ', T₀,
    ⟨⟨hξ.1, h_step_hyp_19058, h_le_hyp_10960⟩, hZ', hind, fun l => ?_⟩, ?_⟩
  · exact (PolynomialRingsNs1036.matrix_linear_iff_lem_602 e (hsize (some l))).mono h_le_hyp_11760
  ·
    refine Set.eq_univ_of_forall fun p => ?_
    intro q d hq h0
    have h1 : aeval ζ' q = 0 := (PolynomialRingsNs1036.tensor_liouville_iff_of_mvpoly_poly_lem_6 hZ' hq).1 h0
    have h2 : aeval ξ q = 0 := by
      have h := hspec (rename some (map (algebraMap S.E K₀) q)) (by
        rw [aeval_rename, aeval_map_algebraMap]
        exact h1)
      rwa [aeval_rename, aeval_map_algebraMap] at h
    have hp : p ∈ S.abelianHeightsDef_224 Z := by rw [h_step_hyp_21332]; trivial
    exact hp q d hq ((PolynomialRingsNs1036.tensor_liouville_iff_of_mvpoly_poly_lem_6 h_step_hyp_41830 hq).2 h2)

end Corollaries.LogCotangent
