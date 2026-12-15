import Proofs.LinearRecurrence.MatrixLinearNs1452LinearRecurrenceEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLePart2
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing Polynomial
variable {Λ : ArtinGaloisFramesNs l} {p : ℕ}
variable {k : Type} [Field k] (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k) (μ : MatrixLinearNs556 H k) {g g' t t' u : CoreArithmeticNs1920 n k}
include γ δ μ
omit γ δ μ
theorem core_arithmetic_eq_lem_10882 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (reg : IsIdealExistsPred60) : CoreArithmeticNs1968.IsArtinGaloisExistsPred126 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.core_arithmetic_lt_lem_98
  obtain ⟨c', -, hr⟩ := core_arithmetic_le_lem_4208 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, linear_recurrence_eq_lem_486, rfl⟩ ⟨t1, -, matrix_linear_le_lem_2088⟩ ⟨-, polynomial_rings_eq_lem_4406⟩ ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ prop_fld_68 prop_fld_1064 h_eq_hyp_8928
  have w := core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e
  obtain ⟨h_eq_hyp_1798, h_step_hyp_62630, -⟩ := hc e.W (w.tensor_liouville_prop_lem_2 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨h_step_hyp_29182, r1, r2, matrix_linear_le_lem_238⟩ := γ.matrix_linear_exists_lem_162 t1
  obtain rfl := inv_eq_right_inv r2
  have val_lt_lem_128 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_mem_hyp_3184 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← val_lt_lem_128]; exact mul_mem (mul_mem t1 (matrix_linear_ne_zero_lem_222 core_arithmetic_eq_lem_9840)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.matrixDetDef_36 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', ConvexMeasureNs1344, CoreArithmeticNs820, CoreArithmeticNs2978⟩ := γ.matrix_linear_exists_lem_162 (pow_mem h_mem_hyp_3184 m)
  have p1 : J' ∈ CoreArithmeticNs2718 e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_eq_hyp_8928 _ (by
    rw [mulVec_mulVec, CoreArithmeticNs820, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ CoreArithmeticNs2718 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.matrix_linear_prop_lem_1686 ConvexMeasureNs1344).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, CoreArithmeticNs820, one_mulVec]
  obtain ⟨r, abelianHeightsDef_526, hG⟩ := γ.linear_recurrence_exists_lem_76 δ μ (γ.matrix_linear_le_lem_1216 (pow_mem h_mem_hyp_3184 m)).1 CoreArithmeticNs820 p1 (γ.core_arithmetic_eq_of_tendsto_lem (γ.matrix_linear_le_lem_1216 ConvexMeasureNs1344).1 CoreArithmeticNs2978 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_step_hyp_56626, h_step_hyp_20276, polynomial_rings_eq_lem_3886⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : CoreArithmeticNs1920 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ mvpolyPolyDef_950 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_step_hyp_56626.core_arithmetic_exists_lem_154 h_step_hyp_20276 (polynomial_rings_eq_lem_3886 Λ) (CoreArithmeticNs1874.sum_eq_zero_lem_152 ⟨h_step_hyp_56626, h_step_hyp_20276⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', core_arithmetic_eq_lem_23628, h7, -⟩ := h_step_hyp_56626.matrix_linear_exists_lem_162 h1
  have a1 := matrix_surj_le_lem (algebraMap Ω ℂ) h_step_hyp_56626.two h1
  have a2 := matrix_surj_le_lem (algebraMap Ω ℂ) h_step_hyp_56626.two core_arithmetic_eq_lem_23628
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have polynomial_rings_le_lem_1128 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (matrix_linear_le_lem_906 le_top a1) t1
  obtain ⟨ω, core_arithmetic_le_lem_5742⟩ := γ.linear_recurrence_exists_lem_96 δ μ (pow_mem core_arithmetic_eq_lem_9840 (m * r)) (fun i hi z => prop_fld_68 i hi (by
      obtain ⟨d, hd⟩ := matrix_linear_exists_lem_568 core_arithmetic_eq_lem_9840
      obtain ⟨a, ha⟩ := MatrixLinearNs2.matrix_exists_lem_158 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have core_arithmetic_eq_lem_15176 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← MatrixLinearNs2.matrix_linear_eq_lem_9580, mulVec_mulVec, ← hd, val_lt_lem_128]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := linear_recurrence_exists_of_prime_lem e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (prop_fld_1064 a b)) v0 core_arithmetic_eq_lem_15176 (Nat.mul_pos m0 abelianHeightsDef_526).ne' z
      rw [hd, diagonal_apply_eq, linear_recurrence_eq_of_matrix_lem_26 w e.K.subtype (by omega) v0 core_arithmetic_eq_lem_15176 q hq])) (matrix_mem_lem_146 (algebraMap Ω ℂ) h2) (MatrixLinearNs2.matrix_linear_prop_lem_938 (P := (· ∈ CoreArithmeticNs3786 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => MatrixLinearNs2.matrix_linear_mem_lem_2126 trivial a.2 trivial)
      (fun _ _ => mul_mem) (matrix_le_lem_206 (algebraMap Ω ℂ) h_step_hyp_56626.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (val_lt_lem_128 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 polynomial_rings_le_lem_1128 x1 core_arithmetic_le_lem_5742
  have core_arithmetic_le_lem_5916 := MatrixLinearNs2.matrix_linear_exists_lem_1462 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := matrix_linear_mem_lem_2414 (Λ := ⊥) (Λ' := ⊥) δ (γ.matrix_linear_le_lem_1216 x1).1 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_5742 (core_arithmetic_exists_lem_678 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916) (by simp) (matrix_linear_ne_zero_lem_222 a)
    rw [mul_assoc h, val_lt_lem_128, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (core_arithmetic_le_lem_1444 fun i p q => (p q).elim) this
  refine ⟨⟨k, MatrixLinearNs2.CoreArithmeticNs654.int (O := e.W) h_step_hyp_62630 ?_ (matrix_linear_mem_lem_2114 (A := e.W.toSubring) h_step_hyp_62630.two linear_recurrence_eq_lem_486), rfl⟩, h', ⟨a2, polynomial_rings_le_lem_1128, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← MatrixLinearNs2.combinatorics_graph_eq_lem_540 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (CoreArithmeticNs1874.sum_eq_zero_lem_152 ⟨h_eq_hyp_1798.map e.W.subtype, h_step_hyp_62630.map e.W.subtype⟩ e.K.subtype ?_) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _))
    have := mul_mem (mul_mem a2 (matrix_linear_ne_zero_lem_222 (it _ polynomial_rings_eq_lem_4406))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.combinatorics_graph_mem_lem_20 (matrix_linear_le_lem_2088 τ o)
  have core_arithmetic_le_lem_1694 := mul_mem a1 (matrix_surj_le_lem τ.toRingHom γ.two a2)
  have y2 := (core_arithmetic_le_lem_5742.mul v1).mul (matrix_eq_lem_162 τ.toRingHom (core_arithmetic_le_lem_5742.core_arithmetic_eq_lem_90 core_arithmetic_le_lem_5916))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨core_arithmetic_le_lem_1694, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toArtinGaloisNs636 core_arithmetic_le_lem_1694 a; ⟨i, y2.suppSumDef b q⟩⟩
end PureShimura.MatrixLinearNs1452
