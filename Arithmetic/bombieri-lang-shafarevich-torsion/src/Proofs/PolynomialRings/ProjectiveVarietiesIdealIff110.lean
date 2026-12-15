import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ComplexAnalytic.ProjectiveVarietiesContEq

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Topology

namespace ProjectiveVarieties
namespace PolynomialRingsNs1834
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem ideal_iff_lem_110 (G : J → CombinatoricsGraphNs8 N A) : gen (complexAnalyticDef_134 φ G) = (gen G).map (map φ : CombinatoricsGraphNs8 N A →+* CombinatoricsGraphNs8 N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem ideal_iff_lem_28 (G : J → CombinatoricsGraphNs8 N A) (x : Fin N → K) : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 φ G)) ψ x ↔ ArtinGaloisNs2186 (gen G) (ψ.comp φ) x := by
  rw [ideal_iff_lem_110]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : CombinatoricsGraphNs8 N A →+* CombinatoricsGraphNs8 N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem polynomial_rings_mem_lem_412 (G : J → CombinatoricsGraphNs8 N A) (x w : Fin N → K) (h : w ∈ tangent_2 (gen (complexAnalyticDef_134 φ G)) ψ x) : w ∈ tangent_2 (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((ideal_iff_lem_110 φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : WittSubspaceNs8} (P : ConvexMeasureNs1584 σ A)

theorem polynomial_rings_eq_lem_2794 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.complexAnalyticDef_134 φ).IsConvexMeasureExistsPred2 ψ β x i = P.IsConvexMeasureExistsPred2 (ψ.comp φ) β x i :=
  funext fun j => by simp only [ConvexMeasureNs1584.IsConvexMeasureExistsPred2, ConvexMeasureNs1584.complexAnalyticDef_134, eval₂_map]

theorem polynomial_rings_eq_lem_156 (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.complexAnalyticDef_134 φ).sum_eq_lem_32 ψ β x w = P.sum_eq_lem_32 (ψ.comp φ) β x w := by
  simp only [ConvexMeasureNs1584.sum_eq_lem_32, ConvexMeasureNs1584.complexAnalyticDef_134, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem polynomial_rings_eq_lem_3510 {G : J → CombinatoricsGraphNs8 σ.N A} {G' : J' → CombinatoricsGraphNs8 σ.N' A} (h : ConvexMeasureStruct14 G G' P) : ConvexMeasureStruct14 (complexAnalyticDef_134 φ G) (complexAnalyticDef_134 φ G') (P.complexAnalyticDef_134 φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.complexAnalyticDef_134 φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.matrix_linear_nonempty_lem_12 K (ψ.comp φ) x ((ideal_iff_lem_28 φ ψ G' x).1 o)
  simp only [e, polynomial_rings_eq_lem_2794, polynomial_rings_eq_lem_156, ideal_iff_lem_28]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => polynomial_rings_mem_lem_412 φ ψ G' x _ (t c)⟩⟩⟩

theorem polynomial_rings_eq_lem_1544 {n d a b : ℕ} {G : J → CombinatoricsGraphNs8 N A} (h : IsMatrixLinearExistsPred82 n d a b G) : IsMatrixLinearExistsPred82 n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem supp_coeff_eq_lem {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : CombinatoricsGraphNs8 N A) (α : Fin N →₀ ℕ) : (coeff_abs_eq_lem_2 D F).coeff α = D (F.coeff α) := by
  simp only [coeff_abs_eq_lem_2, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end PolynomialRingsNs1834

theorem polynomial_rings_eq_lem_2778 : CoreArithmeticNs14 → IsMonoNeZeroPred := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : CombinatoricsGraphNs8 N A), IsAnalyticCoeffEqPred U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨PolynomialRingsNs1834.polynomial_rings_eq_lem_1544 hG, ArtinGaloisNs94.mvpolyPolyAbsDef o.toCoreArithmeticStruct302 G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v core_arithmetic_eq_lem_15176 => ?_⟩,
    fun σ G G' P h h' hP => ⟨ArtinGaloisNs94.mvpolyPolyAbsDef o.toCoreArithmeticStruct302 G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, ArtinGaloisNs94.mvpolyPolyAbsDef o.toCoreArithmeticStruct302 G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => PolynomialRingsNs1834.polynomial_rings_eq_lem_3510 _ P hP⟩⟩
  funext j
  ext α
  simp only [derivCoeffSumDef, derivDef_6, complexAnalyticDef_134, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    PolynomialRingsNs1834.supp_coeff_eq_lem, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact core_arithmetic_eq_lem_15176 _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun IsPolyCoeffNatDegLePred6 => hα ?_
      rw [mvpolyPolyMatrixDef_40, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans IsPolyCoeffNatDegLePred6, Finset.subset_univ _⟩
    simp [h0]

end ProjectiveVarieties
