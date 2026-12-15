import Proofs.SchemesCurves.CoreArithmeticNs2466IdealExists86
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280 MvPolynomial
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : SchemesCurvesNs794 p W m}
variable (w : SchemesCurvesNs410 p W)
include w
end
variable {p : ℕ} {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : CoreArithmeticNs3552 e (3 * M)}
  {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
def IsPolynomialRingsMemPred28 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, MatrixLinearNs1720 p O →
  (polynomial_rings_eq_lem_4420 p O).IsMaximal → ArtinGaloisNs2456 e N a a' κ j x x' Γ → CoreArithmeticInjNs2 e a' j x'
theorem abs_lt_lem_20 (w : IsNcardAbsExistsPred22) (tensor_liouville_eq_lem : SumStruct6) (cl : IsAbsEventuallyPred4) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsAbsSumLePred38) (nb : IsPrimeExistsPred236) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) : IsPolynomialRingsMemPred28 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 nb <| core_arithmetic_eq_lem_10648 IsMvpolyPolyCoeffNeZeroPred <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have core_arithmetic_eq_lem_20546 := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨B, _, i, y, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := complexAnalyticDef_134 p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ combinatorics_graph_prop_lem_2 ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ (schemes_curves_eq_lem_1186 a'.measurableDef_2)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => core_arithmetic_eq_lem_20546.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : mvpolyPolySuppDef_14 e := ⟨B, i.comp C, fun l => i (X l), mvpoly_poly_eq_lem_1986, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨matrix_linear_mem_lem_1776, rfl⟩, -⟩ := polynomial_rings_exists_lem_690 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun matrix_linear_mem_lem_1776 _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := schemes_curves_eq_lem_1604 core_arithmetic_eq_lem_20546 sum_eq_lem_1098 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using zmod_exists_lem_22 core_arithmetic_eq_lem_20546 tensor_liouville_eq_lem cl a'.measurableDef_2 (ideal_eq_lem_138 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun polynomial_rings_eq_lem_3516 (X l)) z pa q Empty.elim
    (fun val_fld_48 _ => ∃ ξ Γ', IsCoreArithmeticExistsPred412 (a := a) N a' κ ξ val_fld_48 Γ') 1 (fun f k => by
      have := schemes_curves_dvd_of_coprime_lem IsMvpolyPolyCoeffNeZeroPred c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ val_fld_48 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k val_fld_48 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v core_arithmetic_eq_lem_20546.2.1.2 (schemes_curves_eq_lem_502 core_arithmetic_eq_lem_20546.2.1 core_arithmetic_eq_lem_20546.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.combinatoricsGraphDef_306 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.combinatoricsGraphDef_306 z') g).symm)
def IsPolynomialRingsMemPred20 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 27)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ κ₂ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ (U : mvpolyPolySuppDef_14 e) x x₂ Γ, CoreArithmeticNs1898 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.CoreArithmeticStepNs2, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → IsCoreArithmeticExistsPred412 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    ArtinGaloisNs2456 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem abs_lt_lem_204 (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred92) (on : IsPolynomialRingsExistsPred478) : IsPolynomialRingsMemPred20 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( core_arithmetic_eq_lem_10648 polynomial_rings_iff_lem_218 <| core_arithmetic_eq_lem_10648 on <|
    core_arithmetic_eq_of_prime_lem_110 fun D C p _ e _ h3 _ on _ polynomial_rings_iff_lem_218 M matrixDef_390 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (polynomial_rings_iff_lem_218 M matrixDef_390 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (abs_exists_lem_388 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, matrix_linear_le_lem_2040, -, -, -, core_arithmetic_le_lem_1704⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := core_arithmetic_exists_lem_926 (fun _ => core_arithmetic_mem_lem_518 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [matrix_linear_eq_lem_11686 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (core_arithmetic_lt_lem_362 l k₁ t))
    ⟨core_arithmetic_lt_lem_362 l k₂ t₂, M, matrixDef_390, a, m, a₂, m₂, U, x, x₂, _, F₂.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 s2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 s2) t₂⟩
    M matrixDef_390 a₁ m₁ M matrixDef_390 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [core_arithmetic_eq_lem_9512, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704] at v₂
  refine schemes_curves_mem_lem_184 ⟨submoduleDef_162 γ, _, polynomial_rings_exists_lem_350 cd hb' k, matrix_linear_mem_lem_924 k, ?_, E₁, E₂, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ v₁, v₂, ?_⟩
  · have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 k₁.2.2) (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ) (matrix_eq_lem_450 t2)) (matrix_eq_lem_1392 (p := p) (submoduleDef_162 γ) α ▸ s2))
    rwa [mul_assoc, core_arithmetic_mem_lem_406 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : ArtinGaloisNs1316 e => x * coeff_deg_sum_mem_lem α⁻¹) w₂
    simp only [matrix_eq_lem_2252, Matrix.mul_assoc, matrix_linear_eq_lem_3484 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
