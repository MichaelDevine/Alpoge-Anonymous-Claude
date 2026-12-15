import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.MatrixLinearNs2380Ext
import Proofs.PolynomialRings.SmoothHypersurfacesPolynomialRingsEqPart10
import Proofs.ArtinGalois.MatrixLinearNs1486Den
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B Set
namespace ArtinGaloisNs678
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (CombinatoricsGraphNs8 N K)} {G : Fin q → CombinatoricsGraphNs8 N K}

theorem artin_galois_eq_lem_9356 (o : CoreArithmeticStruct100) {g : GL (Fin N) K} (s : IsSubmoduleIdealIffPred D (move g I) G) (h : GL (Fin N) K) :
    IsSubmoduleIdealIffPred D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : CombinatoricsGraphNs8 N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : CombinatoricsGraphNs8 N K →ₐ[K] CombinatoricsGraphNs8 N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem polynomial_rings_eq_lem_5618 (s : IsSubmoduleIdealIffPred D I G) (m : GL (Fin q) K) : IsSubmoduleIdealIffPred D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem convexMeasureDef_662 {g : Matrix (Fin N) (Fin N) ℚ} (h : IsMatrixExistsPred4 g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × mvpolyPolyMatrixDef_40 N D → K} (h : convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y = convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × mvpolyPolyMatrixDef_40 N D → K) i, (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (PolynomialRingsNs1852.polynomial_rings_eq_lem_682 (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((MatrixLinearNs1486.coeff_eq_lem_6 _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → CombinatoricsGraphNs8 N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : CoreArithmeticStruct100)
include o
theorem matrix_linear_eq_lem_192 [Fintype ι] (fb : IsPolynomialRingsExistsPred294) (submoduleDef_184 : IsMvpolyPolyEqPred72) (lo : MvpolyPolyMatrixStruct32) (artin_galois_mem_lem_526 : IsMvpolyPolyExistsPred198) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, CoreArithmeticNs3170 ψ O y ↔ IsPolynomialRingsExistsPred106 (N - (n + 1)) O (convex_measure_eq_lem_120 U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, ConvexMeasureNs1308 y y' → aeval y' u ≠ 0 → ¬ IsAbelianHeightsExistsPred108 n D (convex_measure_eq_lem_120 U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      MvpolyPolyAbsStruct40 y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (CombinatoricsGraphNs8 (n + 1) K), ∀ y' : ι → K, ConvexMeasureNs1308 y y' →
          aeval y' (u * u₀) ≠ 0 → IsAbelianHeightsExistsPred108 n D (convex_measure_eq_lem_120 U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, IsIdealExistsPred56 (IsAbsExistsPred10 (gen (convex_measure_eq_lem_120 U y'))) z := by
  by_cases polynomialRingsDef_452 : IsAbelianHeightsExistsPred108 n D (convex_measure_eq_lem_120 U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.val_fld_4018 N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => polynomialRingsDef_452 (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := polynomialRingsDef_452
  obtain ⟨pt, -, -, up⟩ := o.val_fld_4734 N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, h_eq_hyp_8246, polynomial_rings_prop_lem_664, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 matrix_det_prod_eq_lem_42
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (submoduleDef_184 E _ s p m y ψ τ π top ind h_eq_hyp_8246 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O (convex_measure_eq_lem_120 U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := artin_galois_mem_lem_526 N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j coreArithmeticDef_2204 matrix_det_prod_eq_lem_42).1 (matrix_det_prod_eq_lem_42.2.2.trans g2) polynomial_rings_prop_lem_664
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem abelian_heights_le_lem_94 {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (mvpolyPolyAbsDef_78 : ∀ y y' : ι → K, convex_measure_eq_lem_120 U y = convex_measure_eq_lem_120 U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, convex_measure_eq_lem_120 U (polynomial_rings_eq_lem_5700 a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (convex_measure_eq_lem_120 U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : IsSubmoduleIdealIffPred D (move g I) (convex_measure_eq_lem_120 U y)) :
    (∀ γ ∈ matrixAbsDef_16 N q, ∃ g, IsSubmoduleIdealIffPred D (move g I) (convex_measure_eq_lem_120 U (polynomial_rings_eq_lem_5700 a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, IsSubmoduleIdealIffPred D (move g I) (convex_measure_eq_lem_120 U y')) → ∃ γ, y' = polynomial_rings_eq_lem_5700 a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', h_step_hyp_1342⟩ => ?_⟩
  · obtain ⟨h, e⟩ := convexMeasureDef_662 (K := K) hγ.1
    obtain ⟨m, e'⟩ := convexMeasureDef_662 (K := K) hγ.2
    have := polynomial_rings_eq_lem_5618 (artin_galois_eq_lem_9356 o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := artin_galois_eq_lem_9356 o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (convex_measure_eq_lem_120 U y' j)).2 ((h_step_hyp_1342 _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, mvpolyPolyAbsDef_78 _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end ArtinGaloisNs678

attribute [local irreducible] mvpolyPolyDef_294 mvpolyPolyMatrixDef_40 in
theorem artin_galois_eq_lem_9300 : CoreArithmeticStruct100 → IsPolynomialRingsExistsPred294 → IsMvpolyPolyEqPred72 → MvpolyPolyMatrixStruct32 → IsMvpolyPolyExistsPred130 → IsMvpolyPolyIffPred40 → IsIdealExistsPred52 → IsMvpolyPolyExistsPred198 → IsIdealExistsPred22 := by
  intro o fb submoduleDef_184 lo of core_arithmetic_eq_lem_4396 lb artin_galois_mem_lem_526 N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := core_arithmetic_eq_lem_4396 N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (CombinatoricsGraphNs8 (n + 1) K) (fun y => IsAbelianHeightsExistsPred108 n D (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y))
    (fun y χ => IsIdealExistsPred56 (IsAbsExistsPred10 (gen (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y))) χ) fun E _ _ y top => ArtinGaloisNs678.matrix_linear_eq_lem_192 o fb submoduleDef_184 lo artin_galois_mem_lem_526 hom top ((ha E).2 y).1
  refine ⟨c, fun I tac_step_4 => ?_⟩
  obtain ⟨l1, sqrtNormIntegralDef⟩ := lb K T I tac_step_4
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, artin_galois_prop_of_ideal_lem_22, r⟩ := hc {y | ∃ g, IsSubmoduleIdealIffPred D (move g I) (convex_measure_eq_lem_120 (mvpolyPolyDef_294 N D q) y)}
    ⟨fun y h => h.elim fun g sd => ArtinGaloisNs678.abelian_heights_le_lem_94 o (fun _ _ => ArtinGaloisNs678.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := sqrtNormIntegralDef O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at artin_galois_prop_of_ideal_lem_22
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, MatrixLinearNs2380.matrix_linear_eq_lem_120 o.move artin_galois_prop_of_ideal_lem_22, r⟩

end ProjectiveVarieties.D
