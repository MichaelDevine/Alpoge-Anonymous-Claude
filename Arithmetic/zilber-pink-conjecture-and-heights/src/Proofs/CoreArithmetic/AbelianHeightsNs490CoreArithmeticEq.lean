import Proofs.SchemesCurves.AbelianHeightsNs490ComputableAbsExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ACoreArithmeticEqPart7
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {n p d : ℕ} {α : CoreArithmeticNs1920 D.n ℚ}
section
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e} {b : CoreArithmeticNs1920 e.s.N e.K} {γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
end
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsCoreArithmeticExistsPred260)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red in
theorem core_arithmetic_eq_lem_2172 (matrix_linear_exists_lem_366 : IsPrimeCoprimeIffPred) (sum_eq_lem_2258 : IsArtinGaloisMemPred10) (rat : IsArtinGaloisIffPred130) (pos : IsCoreArithmeticIffPred40) : IsArtinGaloisIffPred6 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c, cp, h2⟩ := sum_eq_lem_2258 D C g s
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := rat D C g s
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (polynomial_rings_eq_lem_464 E bs).1).1 _ _ _ _ (polynomial_rings_eq_lem_464 E bs).2
  rw [inv_one, Matrix.one_mul, mvpoly_poly_eq_lem_294] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := matrix_linear_exists_lem_366 D p combinatorics_graph_prop_lem_2 P.y f.1 t hd
  have gi := matrix_eq_lem_2774 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (prime_mem_lem_40 hk)).2
  replace hk := abs_eq_lem_482 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := computable_abs_exists_lem (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := computable_abs_exists_lem (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : mvpoly_poly_eq_lem_4 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (submoduleDef_248 t)) = _ from
      (L.matrix_eq_lem_2154 _).symm, L.matrix_eq_lem_1910, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (submoduleDef_248 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.matrix_sum_eq_lem_132 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) e.hH.1.matrix_linear_mem_lem_2370 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have witt_subspace_eq_lem_2272 : S * P.E * coeff_deg_sum_mem_lem θ = coeff_deg_sum_mem_lem θ * (S * P.E) := matrix_eq_lem_2652 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (coeff_deg_sum_mem_lem θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * coeff_deg_sum_mem_lem θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show coeff_deg_sum_mem_lem θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : coeff_deg_sum_mem_lem θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, witt_subspace_eq_lem_2272, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : CoreArithmeticNs1734.Eq (⟨P.y, P.a, P.E * coeff_deg_sum_mem_lem θ * S * P.E⟩ : ArtinGaloisNs1088 e) (P.core_arithmetic_eq_lem_134 (matrix_linear_prop_lem_860 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * coeff_deg_sum_mem_lem θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← witt_subspace_eq_lem_2272, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := schemes_curves_exists_lem_172 u
    artin_galois_eq_of_prime_lem_52 (ideal_le_lem_80 (Q := ⟨P.y, P.a, P.E * coeff_deg_sum_mem_lem θ * S * P.E⟩) (coprime_eq_lem_38 w) (coprime_eq_lem_38 w :) k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (matrix_linear_eq_lem_3546 o))) q)
  have z := E.artin_galois_eq_lem_4584 st.2.2 (matrix_linear_iff_lem_538 (schemes_curves_eq_lem_3464 u _) q) (CoreArithmeticNs3984.core_arithmetic_eq_lem_9490 u j') (.core_arithmetic_eq_lem_114 E.v (E.K ⊤) (IsAnalyticLtPred u.1) _)
  rw [map_one, mul_one] at z
  have cm : coreArithmeticDef_926 e j * coreArithmeticDef_926 e j' = coreArithmeticDef_926 e j' * coreArithmeticDef_926 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (matrix_eq_lem_2652 (coeff_sum_mem_lem_80 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (schemes_curves_lt_lem_22 pp.1.1)).1.2 (coreArithmeticDef_2748 p (submoduleDef_248 t))
      rwa [fx, show ad D.L (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p (submoduleDef_248 t)) = _ from (B.matrix_sum_eq_lem_132 (coeff_sum_mem_lem_80 p) _).symm] at this))]
  rw [key, key, (hu.map (coreArithmeticDef_926 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.polynomial_rings_eq_lem_90 e.W.subtype pp.1.2.1).1.1.1.map (coreArithmeticDef_926 e))).eq_iff.symm
end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
