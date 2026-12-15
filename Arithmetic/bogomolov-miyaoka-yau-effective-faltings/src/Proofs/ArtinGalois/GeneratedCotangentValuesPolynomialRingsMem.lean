module
public import Proofs.PolynomialRings.GeneratedCotangentRelationsMvpolyPoly98
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRings158
public import Proofs.PolynomialRings.GeneratedCotangentValCombinatoricsGraphLe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : Arithmetic2.V.CoreArithmeticNs62 K F)

private theorem polynomial_rings_mem_lem_162 [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.artin_galois_eq_lem_28 (q.den : ℤ), ← φ.artin_galois_mem_lem_24 hd hq, hnum, φ.artin_galois_eq_lem_28]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem poly_mem_lem_18 [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.artin_galois_mem_lem_22 hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.artin_galois_mem_lem_24 (hq c) (pow_mem ha n), polynomial_rings_mem_lem_162 φ c (hq c), φ.artin_galois_eq_zero_lem_8 ha]⟩

end Values

section Field

private theorem artin_galois_prop_of_mvpoly_poly_lem_112 {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have IsConvexMeasureExistsPred82 : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact IsConvexMeasureExistsPred82.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem poly_eq_zero_lem_2 {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : Specialises w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, h_step_hyp_49306, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set h_eq_hyp_8500 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) h_eq_hyp_8500 = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) h_eq_hyp_8500) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) h_eq_hyp_8500 = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (h_eq_hyp_8500.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have polynomial_rings_eq_lem_496 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero h_step_hyp_49306)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left polynomial_rings_eq_lem_496
  have h_ne_zero_hyp_2022 : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h_ne_zero_hyp_2022 (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_40 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem matrix_det_ne_zero_of_mvpoly_poly_lem_12 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : IsMvpolyPolyPropPred238 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_step_hyp_61964 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply core_arithmetic_eq_lem_15176
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem artin_galois_prop_of_mvpoly_poly_lem_250 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hlift : Field.ArtinGaloisMainNs4) (hgen : Field.PolynomialRingsNs2248) (htan : Field.PolynomialRingsStruct82)
    (h_step_hyp_18460 : Field.IsMvpolyPolyExistsPred206 G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (h_le_hyp_2926 : ∀ i, ∃ q, Bounded2 g q ∧ specialise θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded2 g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded2 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (PolynomialRingsRelationsNs G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := h_eq_hyp_9320.norm
  have h_step_hyp_29918 : PolynomialRingsNs10.ArtinGaloisNs90 G := h_eq_hyp_9320.schemes_curves_prop_of_mvpoly_poly_lem
  have h_ne_zero_hyp_208 : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', h_step_hyp_17520, h_step_hyp_53242, h_step_hyp_35400, supp_coeff_le_of_mvpoly_poly_lem_80, hcard⟩ := mvpoly_poly_eq_lem_2606 (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) h_ne_zero_hyp_208
  refine ⟨μ', h_step_hyp_17520, h_step_hyp_53242, ?_⟩
  obtain ⟨S⟩ := artin_galois_nonempty_of_mvpoly_poly_lem (polynomialRingsDef_576 G) hlift hgen htan h_step_hyp_29918 h_step_hyp_35400 supp_coeff_le_of_mvpoly_poly_lem_80 hcard
  set x : PolynomialRingsNs1086 r B → F := mvpolyPolyDef_98 θ qs e z o with hx
  have hrel : ∀ i ∉ absDef_38 (B := B) o, aeval S.w (mvpolyPolyMvpolyDef_160 μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have h_sum_eq_hyp_52 : (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B) ∉ absDef_38 (B := B) o := by
    simp [absDef_38, PolynomialRingsNs1086.matrixLinearDef_20, PolynomialRingsNs1086.artinGaloisDef_50]
  have h_ne_zero_hyp_484 : μ' ≠ 0 := by
    rintro rfl
    exact matrix_det_ne_zero_of_mvpoly_poly_lem_12 h_step_hyp_35400
      (Matrix.det_eq_zero_of_row_eq_zero ⟨PolynomialRingsNs1086.matrixLinearDef_20, h_sum_eq_hyp_52⟩ fun j => by
        simp [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.matrixLinearDef_20])
  have h_step_hyp_15390 : IsAlgebraic ℚ (S.w PolynomialRingsNs1086.matrixLinearDef_20) := artin_galois_prop_of_mvpoly_poly_lem_112 h_ne_zero_hyp_484 (by
    simpa [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.matrixLinearDef_20, aeval_rename, Function.comp_def] using hrel _ h_sum_eq_hyp_52)
  obtain ⟨ψ, hψ⟩ := matrix_linear_eq_of_mvpoly_poly_lem_40 (K := S.K) hθ
    (poly_eq_zero_lem_2 θ S.w x S.spec PolynomialRingsNs1086.matrixLinearDef_20 rfl h_step_hyp_15390)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have h_ne_zero_hyp_1322 : algebraMap k S.K θ = S.w PolynomialRingsNs1086.matrixLinearDef_20 := hψ
  have hwB : ∀ b : B, S.w (PolynomialRingsNs1086.artinGaloisDef_50 b) ≠ 0 := fun b h0 => by
    have := S.spec (X (PolynomialRingsNs1086.artinGaloisDef_50 b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact h_ne_zero_hyp_208 b b.2 this
  have hquot : ∀ l (b : B),
      S.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b) = S.w (PolynomialRingsNs1086.artinGaloisDef_50 l) / S.w (PolynomialRingsNs1086.artinGaloisDef_50 b) := fun l b => by
    have h := hrel (PolynomialRingsNs1086.coreArithmeticDef_68 l b) (by simp [absDef_38, PolynomialRingsNs1086.coreArithmeticDef_68, PolynomialRingsNs1086.artinGaloisDef_50])
    simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.coreArithmeticDef_68, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (PolynomialRingsNs1086.shift l b) = 1 + S.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b) := fun l b => by
    have h := hrel (PolynomialRingsNs1086.shift l b) (by simp [absDef_38, PolynomialRingsNs1086.shift, PolynomialRingsNs1086.artinGaloisDef_50])
    simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.shift, PolynomialRingsNs1086.coreArithmeticDef_68, map_sub, map_one, aeval_X] at h
    simp only [PolynomialRingsNs1086.shift, PolynomialRingsNs1086.coreArithmeticDef_68]
    linear_combination h
  have log_height_le_lem_26 : ∀ b : B,
      S.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b) = aeval S.w (mvpolyPolyCardDef_18 qs) / S.w (PolynomialRingsNs1086.artinGaloisDef_50 b) ^ e := fun b => by
    have h := hrel (PolynomialRingsNs1086.mvpolyPolyDef_38 b) (by simp [absDef_38, PolynomialRingsNs1086.mvpolyPolyDef_38, PolynomialRingsNs1086.artinGaloisDef_50])
    simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.mvpolyPolyDef_38, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have matrix_linear_le_lem_796 : S.w (PolynomialRingsNs1086.artinGaloisDef_50 o) = 1 := by
    have h := hrel (PolynomialRingsNs1086.artinGaloisDef_50 o) (by simp [absDef_38, PolynomialRingsNs1086.artinGaloisDef_50])
    simpa [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.artinGaloisDef_50, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (PolynomialRingsNs1086.artinGaloisDef_50 l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (PolynomialRingsNs1086.artinGaloisDef_50 l))
    have h_step_hyp_46074 : ∀ l, S.w (PolynomialRingsNs1086.artinGaloisDef_50 l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have h_mem_hyp_1158 : S.w PolynomialRingsNs1086.matrixLinearDef_20 ∈ L := h_ne_zero_hyp_1322 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact h_mem_hyp_1158
      · exact h_step_hyp_46074 l
      · exact (hquot l b).symm ▸ div_mem (h_step_hyp_46074 l) (h_step_hyp_46074 b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (h_step_hyp_46074 l) (h_step_hyp_46074 b))
      · refine (log_height_le_lem_26 b).symm ▸ div_mem ?_ (pow_mem (h_step_hyp_46074 b) e)
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_1102]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [h_mem_hyp_1158, h_step_hyp_46074]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.val_fld_2158] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : PolynomialRingsNs116 k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (PolynomialRingsNs1086.artinGaloisDef_50 l), o := o,
      one := matrix_linear_le_lem_796, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B) PolynomialRingsNs1086.artinGaloisDef_50 := by
    rintro (_ | a) (_ | a') h <;> simp_all [PolynomialRingsNs1086.matrixLinearDef_20, PolynomialRingsNs1086.artinGaloisDef_50]
  have h_step_hyp_45018 : G^[1 + 3] S.m ≤ polynomialRingsDef_576 G S.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_step_hyp_63354 : G^[12 + 3] S.m ≤ polynomialRingsDef_576 G S.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.core_arithmetic_le_lem_262 1 g).trans (S.artin_galois_le_lem_1488.trans (hG.core_arithmetic_le_lem_262 2 S.m))
  have h_step_hyp_22966 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, h_norm_lt_hyp_88⟩ := h_le_hyp_2926 i
    have hζ : aeval x (mvpolyPolyCardDef_18 q) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1102]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).artin_galois_eq_of_mvpoly_poly_lem (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← h_norm_lt_hyp_88, polynomial_rings_eq_of_mvpoly_poly_lem_1264 θ q (fun l => z l / z o)] at h1
      exact h1
    have h_step_hyp_30938 := S.mvpoly_poly_iff_lem_6 hG 1 h_step_hyp_45018 hnorm h_step_hyp_29918 hgen hcard (mvpolyPolyCardDef_18 q)
      ((hqb.rename _).mono hgm) hζ
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1102] at h_step_hyp_30938
    change aeval (fun l => S.w (PolynomialRingsNs1086.artinGaloisDef_50 l)) (ρ i) = 0
    rw [← h_norm_lt_hyp_88, polynomial_rings_eq_of_mvpoly_poly_lem_1264 θ q (fun l => S.w (PolynomialRingsNs1086.artinGaloisDef_50 l)), h_ne_zero_hyp_1322]
    exact h_step_hyp_30938
  have h_step_hyp_15272 : ∀ 𝒢 : Finset Z.K, Field.FewOptimal (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F, Z.ArtinGaloisNs2558 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, h_mem_hyp_260, h_step_hyp_3576, h_le_hyp_8790⟩ :=
      S.mvpoly_poly_ne_zero_lem_8 hG 12 (by norm_num) h_step_hyp_63354 hnorm h_step_hyp_29918 hgen h_step_hyp_18460 hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, h_mem_hyp_260, fun l => h_step_hyp_3576 (PolynomialRingsNs1086.artinGaloisDef_50 l), fun c => ?_⟩, h_step_hyp_3576⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have h_mem_hyp_2264 :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w PolynomialRingsNs1086.matrixLinearDef_20) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [h_mem_hyp_2264, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨h_step_hyp_13372, h_step_hyp_13444⟩ := h_step_hyp_3576 PolynomialRingsNs1086.matrixLinearDef_20
    obtain ⟨h_step_hyp_15192, h_step_hyp_25710⟩ := poly_mem_lem_18 φ h_le_hyp_8790 h_step_hyp_13372 P
    exact ⟨h_step_hyp_15192, h_step_hyp_25710.trans (by rw [h_step_hyp_13444]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.artin_galois_le_lem_1488, S.sub, S.keep, S.etale, S.bounded,
    S.val_fld_6508, S.w, fun l => rfl, h_ne_zero_hyp_1322.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, h_step_hyp_22966, h_step_hyp_15272⟩⟩

end EffectiveForm

end Corollaries.GeneratedCotangent
