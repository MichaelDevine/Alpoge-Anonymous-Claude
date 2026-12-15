import Proofs.ArtinGalois.CoreArithmeticNs328ArtinGalois1368
import Proofs.CoreArithmetic.CoreArithmeticNs328CoreArithmeticExists

set_option autoImplicit false
open PureShimuraBounds.CoreArithmeticNs328 (CoreArithmeticNs3504 MatrixLinearNs996 sumDef_204 artin_galois_le_lem_2522 artin_galois_le_lem_472 mvpoly_poly_tot_deg_eq_lem_10 mvpoly_poly_tot_deg_eq_lem_16)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinear R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.B Filter
open Algebra (adjoin)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 (poly_exists_lem_4 ArtinGaloisNs2372 matrixDef_514 IsMvpolyPolyMatrixIffPred2 Ext)
open CoreArithmeticNs2568 (MatrixLinearNs2280 polynomialRingsDef_1212)
open ArtinGaloisNs896 (ArtinGaloisNs2828 IsPolynomialRingsEqPred380 FinrankSubmoduleStruct2 IsDiscrFinrankEqPred MvpolyPolyMatrixStruct6 IsAbelianHeightsExistsPred2 IsPrimeExistsPred94 IsSeparableExistsPred12 IsSubmoduleSumIffPred4 IsPrimeEqPred10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
theorem artin_galois_eq_lem_8888 (h_step_hyp_24102 : IsDiscrFinrankEqPred) {c : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.primeDef_12 c) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_104 c := fun k _ A τ r p₀ n abelianHeightsDef_526 ⟨k', _, o⟩ u u' => by
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (IsPolynomialRingsEqPred380 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, linear_recurrence_le_lem_58 le_sup_left m⟩, o _ (linear_recurrence_le_lem_58 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) abelianHeightsDef_526
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_step_hyp_24102 k).1] using f⟩
end PureShimura.BinaryPolynomial.SchemesCurvesNs116
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.B Filter
open Algebra (adjoin)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 (poly_exists_lem_4 ArtinGaloisNs2372 matrixDef_514 IsMvpolyPolyMatrixIffPred2 Ext)
open CoreArithmeticNs2568 (MatrixLinearNs2280 polynomialRingsDef_1212)
open ArtinGaloisNs896 (ArtinGaloisNs2828 IsPolynomialRingsEqPred380 FinrankSubmoduleStruct2 IsDiscrFinrankEqPred MvpolyPolyMatrixStruct6 IsAbelianHeightsExistsPred2 IsPrimeExistsPred94 IsSeparableExistsPred12 IsSubmoduleSumIffPred4 IsPrimeEqPred10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120} (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2)
include val_iff_lem_160 ne mvpoly_poly_eq_lem_1152
theorem MvpolyPolyStruct110 (matrixDef_726 : PureShimuraBounds.ArtinGaloisNs2270.IsCoreArithmeticEqPred1666) (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.primeDef_124 (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    PureShimuraBounds.CoreArithmeticNs328.primeDef_84 D l c := by
  have q := matrixDef_726 D.n 1
  simp only [PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10, one_mul, sub_self, add_zero] at q
  intro C k y R i G p primeDef_258
  obtain ⟨τ, u, v⟩ := linear_recurrence_exists_lem_104 (S := K R (l ^ 2)) (ev R i) (fun _ => poly_card_ncard_le_lem _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero primeDef_258 τ
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, polynomial_rings_le_lem_1056, e0, polynomial_rings_exists_lem_148, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => prime_norm_iff_lem_2 (p g.2)) inferInstance
    (by simp) fun _ => ⟨witt_subspace_eq_lem_336, ⟨_, w⟩, core_arithmetic_exists_lem_182⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, polynomial_rings_exists_lem_148 _ trivial fun u v => (prime_norm_iff_lem_2 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ polynomial_rings_le_lem_1056)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (artin_galois_prop_lem_222 i mvpoly_poly_eq_lem_1152 u o).ge).trans (matrix_linear_ne_zero_lem_334 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end PureShimura.BinaryPolynomial.SchemesCurvesNs116
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120}
theorem artin_galois_eq_lem_4304 {D : PolynomialRingsNs280} {c n : ℕ} (h : PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_176 S D c n) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_296 S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b MatrixLinearNs996 p q
  obtain ⟨r, abelianHeightsDef_526, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_zmod_exists_lem_12 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos abelianHeightsDef_526 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (prime_iff_lem_24 (pow_pos MatrixLinearNs996 j) m).2 (h _ q O σ γ (pow_pos MatrixLinearNs996 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, MatrixLinearNs996.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (linear_recurrence_iff_lem_16.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_le_lem_986 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (card_ne_zero_lem_44 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd MatrixLinearNs996 N.prod_primeFactors_dvd) _)
end PureShimura.ArtinGaloisNs896.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs90
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs1270 Polynomial Submodule
open Lie (matrix_linear_le_of_matrix_lem_2)
open scoped ComplexOrder
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {T U V A B : MatrixLinearNs1520 D.n} {v : IsPolynomialRingsEqPred490 D.n ℚ}
theorem artin_galois_eq_lem_10332 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (D : PolynomialRingsNs280) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1104 D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, matrix_eq_lem_2602, b, coreArithmeticDef_2492, e⟩ := mem_sup.1 (matrix_linear_eq_lem_5590.le (matrix_linear_iff_lem_238.2 (zmodZmodDef hy).ge (matrix_linear_eq_lem_13516 hy).2.2))
  have k := matrix_linear_prop_lem_1768 hy matrix_eq_lem_2602 coreArithmeticDef_2492 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := linear_recurrence_le_lem (span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)})
  have l : Q ≤ submoduleDef_176 y := fun x m => matrix_linear_iff_lem_854.1 (matrix_linear_iff_lem_426.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ core_arithmetic_le_lem Q := finrank_exists_of_card_abs_lem (fun _ => PureShimura.MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 a2) (W := span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨matrix_linear_mem_lem_378 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], MatrixLinearNs2588,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← matrix_eq_lem_1794] at m ⊢; exact sum_iff_lem ((q x).2 m)
  have l' : Q ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ D.submoduleDef_14 y := sup_le (l.trans inf_le_left) (matrixLinearDef_510 hy)
  have s : D.submoduleDef_14 y ≤ Q ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (submodule_mem_lem_176 (l' a) (l' b)),
    matrix_linear_eq_lem_5590.ge (mem_sup.2 ⟨a, matrix_linear_iff_lem_426.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (matrix_linear_iff_lem_426.2 matrix_eq_lem_2602)), k⟩)))), b, coreArithmeticDef_2492, e⟩)⟩
  refine submodule_le_lem_38 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, abelianHeightsDef_260, rfl⟩ := mem_sup.1 (s m.1)
  rwa [matrix_linear_eq_zero_lem_494 hy abelianHeightsDef_260 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end PureShimura.BinaryPolynomial.CoreArithmeticNs90
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial Polynomial
open scoped Kronecker
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem artin_galois_prop_lem_2294 (w : IsSubmoduleEqPred) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (D : PolynomialRingsNs280) :
    True ∧ PureShimuraBounds.CoreArithmeticNs328.primeDef_234 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, p⟩ := pre w a2 core_arithmetic_le_lem_6338 val_fld_3346 h
    obtain ⟨E, -⟩ := IsCoreArithmeticEqPred10 S S' matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    obtain ⟨τ, -, u⟩ := p.matrix_linear_exists_of_matrix_lem_28 E
    obtain ⟨r, c⟩ := matrix_linear_eq_lem_3254 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.ArtinGaloisNs220
open Matrix Complex PureShimura.L W MatrixLinearNs1270
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem finrank_le_lem_350 {S : WittSubspaceNs1120} (pl : IsValIffPred16) (ge : PolynomialRingsNs1888 S) {D : PolynomialRingsNs280} {U₀ : MatrixLinearNs1520 D.n} {c : ℕ} (hc : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_984 S D U₀ c) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_606 S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, matrix_linear_eq_lem_4104, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos matrix_linear_eq_lem_4104, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, matrix_linear_le_lem_2088⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨linear_recurrence_eq_lem_486, -, -, linear_recurrence_eq_lem_500⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (sum_eq_lem_1946 d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := artin_galois_mem_lem_696 (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_linear_iff_lem_1120.1 (d.2.2.2.1 p') b q, matrix_eq_lem_1910 a b', matrix_linear_iff_lem_1120.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : matrixLinearDef_1370 (S.C D) k y P ≤ core_arithmetic_le_lem (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : core_arithmetic_le_lem U ≤ core_arithmetic_le_lem (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine galois_mem_lem_4 v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => matrix_linear_prop_of_matrix_lem linear_recurrence_eq_lem_486 e1 t1 t2
      (fun s m => matrix_linear_le_lem_2088 s (Submodule.mem_sup_left m)) (coreArithmeticDef_1672 ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (matrix_eq_lem_2304 ρ') φ
      (fun x m => ⟨artin_galois_exists_of_submodule_lem f1 m, artin_galois_exists_of_submodule_lem (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ' ℂ '' matrixLinearDef_1370 (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (linear_recurrence_eq_lem_500 _ (R.toLinearMap ∘ₗ coreArithmeticDef_1672 ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (coreArithmeticDef_1672 ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← matrix_eq_lem_2304, ← RingEquiv.mapMatrix_apply, ← map_pow, cont_measurable_norm_eq_lem r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (coreArithmeticDef_1672 ρ' ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, matrix_mem_lem_86] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (coreArithmeticDef_1672 ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show coreArithmeticDef_1672 ρ' ℂ w = 0 from submodule_le_lem_38 (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, matrix_mem_lem_86, r1 x m, map_zero]) q', add_zero]
  · refine submodule_le_lem_38 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ coreArithmeticDef_1672 ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ coreArithmeticDef_1672 ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * coreArithmeticDef_1672 ρ' ℂ _ = coreArithmeticDef_1672 ρ' ℂ _ * _ from ?_) (sl p)
    rw [matrix_mem_lem_86, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end PureShimura.BinaryPolynomial.ArtinGaloisNs220
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix
theorem artin_galois_prop_lem_2390 {S : WittSubspaceNs1120} (h_step_hyp_42366 : IsValIffPred16) {D : PolynomialRingsNs280} {U₀ : MatrixLinearNs1520 D.n} {c0 matrix_linear_le_lem_368 : ℕ} (hc0 : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1126 D c0) (hct : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_984 S D U₀ matrix_linear_le_lem_368) :
    PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_892 S D U₀ (2 * IsSubmoduleMatrixDetNeZeroPred D.L c0 + 4 * matrix_linear_le_lem_368) := by
  have hdk := det_ne_zero_lem_20 D.L D.y₀ D.mem
  intro y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 1
  obtain ⟨p', b', s', hp', hpp', hb', h_step_hyp_62988, -, hP'⟩ := hct y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 p
  have hV := (hc0 y core_arithmetic_prop_lem_2620.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ matrix_det_ne_zero_of_lin_indep_lem_4, (matrix_det_ne_zero_of_lin_indep_lem_4 = b ∨ matrix_det_ne_zero_of_lin_indep_lem_4 = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → CoreArithmeticNs1920 D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsMatrixMemPred10 O ((matrix_det_ne_zero_of_lin_indep_lem_4 : ℂ) • e χ)) ∧ ∀ s ∈ core_arithmetic_le_lem (submoduleDef_176 y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (h_step_hyp_42366 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases combinatorics_graph_ne_zero_lem_98 : l = p
    · obtain ⟨e, ⟨he, h_mem_hyp_2528, 𝔱, -, -, mvpoly_poly_submodule_exists_lem_6⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans combinatorics_graph_ne_zero_lem_98))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_mem_hyp_2528, fun s hs => mvpoly_poly_submodule_exists_lem_6 s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_mem_hyp_2528, 𝔱, -, -, mvpoly_poly_submodule_exists_lem_6⟩, -⟩ := hP l P combinatorics_graph_ne_zero_lem_98
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_mem_hyp_2528, fun s hs => mvpoly_poly_submodule_exists_lem_6 s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, val_fld_4070, h_abs_le_hyp_192, h_step_hyp_31622⟩ := matrix_linear_prop_of_padic_norm_submodule_lem D.L hdk (submoduleDef_176 y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨val_fld_4070, h_step_hyp_31622⟩, ?_⟩
  have hη : 0 ≤ η := h_le_hyp_1424.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have h_le_hyp_12828 : ∀ (q matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ), q.Prime → (q : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4 ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368 →
      (matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368 := by
    intro q matrix_det_ne_zero_of_lin_indep_lem_4 hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) matrix_det_ne_zero_of_lin_indep_lem_4]
  have hK : (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ IsSubmoduleMatrixDetNeZeroPred D.L c0 := by
    calc (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ≤ 2 ^ IsSubmoduleMatrixDetNeZeroPred D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (IsSubmoduleMatrixDetNeZeroPred D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_abs_le_hyp_192
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ IsSubmoduleMatrixDetNeZeroPred D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_linear_le_lem_368) ^ 2 := by
        gcongr
        · exact h_le_hyp_12828 p b hp (by exact_mod_cast hpb)
        · exact h_le_hyp_12828 p' b' hp' (by exact_mod_cast h_step_hyp_62988)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * IsSubmoduleMatrixDetNeZeroPred D.L c0 + 4 * matrix_linear_le_lem_368) := by ring

end PureShimura.BinaryPolynomial
end
end
section

set_option autoImplicit false
namespace PureShimura.BinaryPolynomial
theorem artin_galois_prop_lem_2446 {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {U₀ : MatrixLinearNs1520 D.n} {card_sum_eq_lem_42 ce cc matrix_deriv_coeff_eq_lem : ℕ} (hcs : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1126 D card_sum_eq_lem_42) (hce : PureShimuraBounds.CoreArithmeticNs328.coreArithmeticDef_1390 S D ce)
    (hcc : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_892 S D U₀ cc) (hca : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_376 S D U₀ matrix_deriv_coeff_eq_lem) : PureShimuraBounds.CoreArithmeticNs328.coreArithmeticDef_1496 S D U₀ (cc + ce + matrix_deriv_coeff_eq_lem) := by
  intro y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424
  obtain ⟨⟨𝔢, U, h_exists_hyp_268⟩, -, -, h_step_hyp_51786⟩ := hcs y core_arithmetic_prop_lem_2620.1
  obtain ⟨N, hN, h_abs_le_hyp_192⟩ := hcc y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 core_arithmetic_prop_lem_2620 h_le_hyp_1424 h_exists_hyp_268.1
  obtain ⟨N'', h_ne_zero_hyp_1820, h_step_hyp_21658⟩ := hca y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 U 𝔢 h_exists_hyp_268
  refine ⟨N * N' * N'', (h_step_hyp_51786 𝔢 U h_exists_hyp_268).2.2 N N' N'' hN hN' h_ne_zero_hyp_1820, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_le_hyp_1424.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_abs_le_hyp_192 hN'le (by positivity) (pow_nonneg hX _)) h_step_hyp_21658 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end PureShimura.BinaryPolynomial
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.B Filter
open Algebra (adjoin)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 (poly_exists_lem_4 ArtinGaloisNs2372 matrixDef_514 IsMvpolyPolyMatrixIffPred2 Ext)
open CoreArithmeticNs2568 (MatrixLinearNs2280 polynomialRingsDef_1212)
open ArtinGaloisNs896 (ArtinGaloisNs2828 IsPolynomialRingsEqPred380 FinrankSubmoduleStruct2 IsDiscrFinrankEqPred MvpolyPolyMatrixStruct6 IsAbelianHeightsExistsPred2 IsPrimeExistsPred94 IsSeparableExistsPred12 IsSubmoduleSumIffPred4 IsPrimeEqPred10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120} (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2)
include val_iff_lem_160 ne mvpoly_poly_eq_lem_1152
variable (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (x : Ext S)
include mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x
omit val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x in
theorem polynomial_rings_le_lem_1454 (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun _ : True => polynomial_rings_le_lem_468 I K a b b' c c' n) e ∧ e ≤ PureShimuraBounds.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (card_ne_zero_lem_44 (abs_le_lem_986 x (abs_le_lem_986 x (abs_le_lem_986 x (linear_recurrence_le_lem_46 x (J.trans (linear_recurrence_le_lem_88 x I)) d) (abs_le_lem_986 x s (abs_le_lem_986 x t (abs_le_lem_986 x t' (u.trans (linear_recurrence_le_lem_88 x K))))))
      (one_le_two.trans x')) x') c)
    linear_recurrence_le_lem_46 x p (B.trans (card_ne_zero_lem_44 (linear_recurrence_le_lem_46 x x' (linear_recurrence_le_lem_46 x (N.trans (card_ne_zero_lem_44 p c')) (N'.trans (card_ne_zero_lem_44 p c')))) n)), (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))⟩
end PureShimura.BinaryPolynomial.SchemesCurvesNs116
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.B Filter
open Algebra (adjoin)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 (poly_exists_lem_4 ArtinGaloisNs2372 matrixDef_514 IsMvpolyPolyMatrixIffPred2 Ext)
open CoreArithmeticNs2568 (MatrixLinearNs2280 polynomialRingsDef_1212)
open ArtinGaloisNs896 (ArtinGaloisNs2828 IsPolynomialRingsEqPred380 FinrankSubmoduleStruct2 IsDiscrFinrankEqPred MvpolyPolyMatrixStruct6 IsAbelianHeightsExistsPred2 IsPrimeExistsPred94 IsSeparableExistsPred12 IsSubmoduleSumIffPred4 IsPrimeEqPred10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {S : WittSubspaceNs1120} (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2)
include val_iff_lem_160 ne mvpoly_poly_eq_lem_1152
variable (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (x : Ext S)
include mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x
theorem finrank_exists_of_galois_lem_2 (kf : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (matrixDef_726 : PureShimuraBounds.ArtinGaloisNs2270.IsCoreArithmeticEqPred1666) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (log : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (ideal_mem_of_mvpoly_poly_lem_26 : IsSeparableExistsPred12) (mk : IsPrimeEqPred10) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598)
    (norm_lt_of_prime_lem : IsValIffPred16) (mvpoly_poly_ideal_mem_lem_34 : IsCompactCardNormExistsPred) (matrix_linear_prop_lem_1268 : IsMatrixLinearLePred12 S) (gen : PolynomialRingsNs1888 S) {D : PolynomialRingsNs280} {U₀ : MatrixLinearNs1520 D.n} (i₀ : PureShimuraBounds.ArtinGaloisNs2270.PrimeStruct102 S D U₀ R₀) (e₀ : PureShimuraBounds.CoreArithmeticNs328.IsCoreArithmeticExistsPred366 S D R₀) :
    CoreArithmeticNs3504 40 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_984 S D U₀) := by
  have s := i₀.IsCoreArithmeticExistsPred526
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134, ⟨c, c', c₂, ζ, z₀, c0, az, abs_exists_lem_148⟩, -⟩ := i₀.abs_exists_lem_148
  obtain ⟨-, ⟨c₀, c₃, polynomial_rings_eq_lem⟩, ⟨c₁, c₄, tac_step_4⟩, ⟨cp, h_step_hyp_20200, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := ideal_mem_of_mvpoly_poly_lem_26 D
  obtain ⟨_, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 D
  replace st := @MvpolyPolyStruct110 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 matrixDef_726 D 3 _ _ st
  obtain ⟨b, b₀, core_arithmetic_eq_lem_13686⟩ : CoreArithmeticNs3504 6 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_296 S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.matrix_linear_ne_zero_lem_412
    exact ⟨_, (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), @artin_galois_eq_lem_4304 _ _ _ _ h⟩
  replace pl := artin_galois_eq_lem_8888 h_step_hyp_24102 pl
  dsimp only [PureShimuraBounds.CoreArithmeticNs328.primeDef_84, PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_296, PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_104, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10] at st core_arithmetic_eq_lem_13686 pl
  obtain ⟨i⟩ := (norm_lt_of_prime_lem 3).1
  have matrixMatrixDef_208 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := sum_exists_of_lin_indep_lem F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ PureShimuraBounds.A 1 R₀, 0 < r ∧ ArtinGaloisNs896.ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (h_step_hyp_24102 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := polynomial_rings_le_lem_1454 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))
  refine ⟨e, e₁.trans_eq PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, IsCoreArithmeticLePred110, hi, hh, IsHasSumEqPred⟩ := polynomial_rings_eq_lem y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have val_fld_3528 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) IsCoreArithmeticLePred110
  generalize hX : finrank ℚ k + η + 2 = X at IsHasSumEqPred ⊢
  have core_arithmetic_le_lem_5742 : 2 ≤ X := by linarith
  have core_arithmetic_le_lem_5916 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 val_fld_3528]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := core_arithmetic_eq_lem_13686 R _ _ hi hh M0 core_arithmetic_le_lem_5916 ((linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, abelianHeightsDef_526, matrix_linear_le_lem_238, tac_step_4⟩ := tac_step_4 y k₀ _ hi hh
  have o : CoreArithmeticNs112 (K R (3 ^ 2 * r₀) ⊓ (IsPolynomialRingsEqPred380 F).subgroupOf (IsPolynomialRingsEqPred380 k₀)) := (linear_recurrence_eq_lem_664 R M0).convex_measure_prop_lem_8 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := st R i.j _ (inf_le_left.trans (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))) (o.IsArtinGaloisLtPred2 h_step_hyp_24102)
  have linear_recurrence_eq_lem_476 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_4402, polynomial_rings_exists_lem_690, val_fld_2500⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R (pow_pos three_pos j))).mono polynomial_rings_le_lem_1056) (linear_recurrence_exists_lem_56 (h_step_hyp_24102 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      polynomial_rings_le_lem_1056 ⟨⟨core_arithmetic_ne_lem_180 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        core_arithmetic_ne_lem_180 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := mul_mem a1 (a2' mvpoly_poly_eq_lem_1986)
  replace polynomial_rings_exists_lem_148 := polynomial_rings_exists_lem_148 g mvpoly_poly_eq_lem_1986
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -, ce, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (by omega) mk).1 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) m1))
    (by omega) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 log_sum_prod_exists_lem _ matrixMatrixDef_208) (tac_step_4 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2)) (polynomial_rings_exists_lem_690 ▸ mk)
  obtain ⟨θ, e1, e2, matrix_linear_eq_lem_9940, ⟨n, n1, j', polynomial_rings_not_lem_24⟩, n', convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := ce x.ar.1
  obtain ⟨linear_recurrence_eq_lem_96, -, g1, g2, ⟨_, -, coreArithmeticDef_2204⟩, -⟩ := abs_exists_lem_148.frob
  have abelianHeightsDef_16 : submoduleMatrixMatrixDef_2 δ *ᵥ z = z := submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (g2 a h))) abs_exists_lem_148.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (submoduleMatrixMatrixDef_2 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (artin_galois_mem_lem_616 (Rat.castHom ℝ) e1) ((CoreArithmeticNs2568.CombinatoricsGraphNs184.artin_galois_eq_lem_9362 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) abelianHeightsDef_16)).symm
  obtain ⟨sep, -⟩ := id z abs_exists_lem_148.tor.1.1 θ n n' (p ^ j') matrix_linear_eq_lem_9940.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_hyp_59162 D).1 𝔱 δ (Submodule.ext fun b =>
      matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 coreArithmeticDef_2204.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  obtain ⟨β, 𝒮, h_ne_zero_hyp_1158, h_le_hyp_11092, h_le_hyp_1686, h_card_le_hyp_254⟩ := small a2 w.hp.1 (matrix_linear_mem_lem_2604 abs_exists_lem_148.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (submoduleMatrixMatrixDef_2 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((CoreArithmeticNs2568.CombinatoricsGraphNs184.artin_galois_eq_lem_9362 (Rat.castHom ℝ) matrix_linear_eq_lem_9940.1).matrix_linear_mem_lem_2370 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ polynomial_rings_not_lem_24.2.1.isUnit.map _)))) sep polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  refine ⟨p, β, 𝒮, w.hp.1, core_arithmetic_le_lem_4402, h_ne_zero_hyp_1158, ?_, h_le_hyp_1686, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at val_fld_2500
    refine h X _ _ _ _ _ _ _ _ _ _ core_arithmetic_le_lem_5742 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (matrix_linear_le_lem_238.trans (card_ne_zero_lem_44 core_arithmetic_le_lem_5916 c₁))
      (Real.log_le_self (by positivity)) val_fld_2500 (by exact_mod_cast n1) (by exact_mod_cast convexMeasureDef_106) h_le_hyp_11092
    exact_mod_cast polynomial_rings_le_lem_1128.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (linear_recurrence_ne_zero_lem_38 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_step_hyp_24102 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := core_arithmetic_le_lem_4662 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W, -, abelianHeightsDef_260, -, complexAnalyticDef_128, -⟩ := t l lp
  obtain ⟨W', -, complexAnalyticDef_66, -, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6⟩ := h_card_le_hyp_254 l P W lp abelianHeightsDef_260.1.1 abelianHeightsDef_260.2.1 abelianHeightsDef_260.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_exists_lem_930 matrixLinearDef_900 P log h
  rw [← pow_mul, ← pow_mul] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  replace core_arithmetic_exists_lem_182 := linear_recurrence_exists_lem_72 (v6 _ (pow_mem (artin_galois_mem_lem_616 (Rat.castHom ℂ) e2) _) _ (core_arithmetic_eq_lem_10570 P.j complexAnalyticDef_128 (m * m'))) core_arithmetic_exists_lem_182
  have IsMatrixLinearLePred76 := submodule_le_lem_182 matrixLinearDef_900 P (matrix_linear_le_of_prime_lem_20 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x s hy R i.j hi hh polynomial_rings_exists_lem_148 l P.j)
  rw [← artin_galois_prop_lem_222 i.j mvpoly_poly_eq_lem_1152 (core_arithmetic_ne_lem_180 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 linear_recurrence_eq_lem_96) (mul_pos o o')), core_arithmetic_eq_lem_12858 _ complexAnalyticDef_66 mvpolyPolyDef_388, ← core_arithmetic_eq_lem_12858 P.j abelianHeightsDef_260 complexAnalyticDef_128] at IsMatrixLinearLePred76
  rw [← (matrix_linear_prop_lem_1268 D y k₀ l P hi).2.2 k IsCoreArithmeticLePred110 inferInstance] at witt_subspace_eq_lem_336 IsMatrixLinearLePred76
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := mvpoly_poly_ideal_mem_lem_34 y hi.1
  obtain ⟨hu, artin_galois_le_lem_2234, -⟩ := matrix_linear_prop_lem_1268 D y k l P hi'
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨val_fld_846, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrix_linear_exists_of_submodule_ncard_lem hu artin_galois_le_lem_2234 rfl linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 s1 s2 witt_subspace_eq_lem_336 (v1.convexMeasureDef_16 core_arithmetic_exists_lem_182) fun b q => (IsMatrixLinearLePred76 b q).trans (ncard_le_of_matrix_lem_2 matrix_linear_ne_zero_lem_334)
  exact ⟨ε, ⟨v2, v3, val_fld_846, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun s q => primeSpectrumIdealPrimeDef_4 _ (linear_recurrence_exists_lem_72 core_arithmetic_exists_lem_182 (matrix_linear_mem_lem_616 s q))⟩, matrix_linear_le_lem_1238⟩
end PureShimura.BinaryPolynomial.SchemesCurvesNs116
end
end
