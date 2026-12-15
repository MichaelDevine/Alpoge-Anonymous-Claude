import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs618MatrixLinearNs942

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs618
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54)
open MatrixLinearNs806 (matrix_norm_iff_of_prime_lem artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2)
open CoreArithmeticNs1734.K (core_arithmetic_le_lem_6248)
variable {D : PolynomialRingsNs280} {n M N Q R p j : ℕ} {γ β : matrixLinearDef_768 D.n} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {U U' : CoreArithmeticNs1920 D.n ℤ}
theorem matrix_linear_mem_of_sum_lem_6 {b k : ℕ} {z : CoreArithmeticNs1920 D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → CoreArithmeticNs1920 D.n ℤ} (ha : ∀ i, PureShimuraBounds.PolynomialRingsNs410 b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (Y i))) :
    PureShimuraBounds.Ab b fun _ V => ∀ N (U : CoreArithmeticNs1920 D.n ℤ), MatrixLinearNs942 N U → ∀ i j, (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) * z - z * coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) : CoreArithmeticNs1920 D.n ℂ) i j ∈ CoreArithmeticNs1746 V N := by
  replace he : z = ∑ t, a t • coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 (Y t)) := he
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_12162 fun t => PureShimuraBounds.M.matrix_linear_mem_lem_436 (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact witt_subspace_ne_zero_lem_262 (h t) (artin_galois_mem_lem_350 (c _ (hY t)) i j)
theorem matrix_linear_eq_lem_2332 {ℱ : ℕ → ℕ} (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) {R : ℕ} (s₀ : PureShimuraBounds.ArtinGaloisNs818 D R) :
    PureShimuraBounds.Ab (ℱ R) fun _ V => ∀ N (U : CoreArithmeticNs1920 D.n ℤ), MatrixLinearNs942 N U → CoreArithmeticNs782 V N U := by
  obtain ⟨e, matrix_linear_eq_lem_2184, -, -⟩ := tensor_liouville_eq_lem D
  have ce := (MatrixLinearNs826.MatrixLinearNs1796.combinatoricsGraphDef_12 matrix_linear_eq_lem_2184).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, h_mem_hyp_3916, he₀⟩ := en D R e s₀ matrix_linear_eq_lem_2184
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (Y₀ i)) := he₀
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (matrix_linear_mem_of_sum_lem_6 ha₀ h_mem_hyp_3916 he₀) (PureShimuraBounds.M.matrix_linear_eq_lem_12162 fun q : _ × _ => PureShimuraBounds.M.matrix_linear_mem_lem_436 (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x wittSubspaceDef_836 IsNormNormLePred => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.matrix_linear_eq_zero_lem_210 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ mvpoly_poly_eq_lem_10 (e.col k)) (g := 0) ?_ i
    rw [L.matrix_eq_lem_1910, neg_eq_zero, ← mulVec_single_one]
    have := (matrix_linear_eq_lem_2184.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact IsNormNormLePred y h
    | zero => rw [show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.sum_eq_zero_lem_176, zero_mulVec]
    | add s t _ _ h h' => rw [show mvpoly_poly_eq_lem_10 (s + t) = mvpoly_poly_eq_lem_10 s + mvpoly_poly_eq_lem_10 t from funext fun _ => Complex.ofReal_add _ _, L.matrix_linear_eq_lem_7480, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show mvpoly_poly_eq_lem_10 (s • t) = (s : ℂ) • mvpoly_poly_eq_lem_10 t from funext fun _ => Complex.ofReal_mul _ _, L.matrix_linear_eq_zero_lem_1314, smul_mulVec, h, smul_zero])
  have artin_galois_eq_lem_1126 := artin_galois_mem_lem_1150 (artin_galois_mem_lem_632 U) wittSubspaceDef_836
  refine ⟨coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x, fun i => sub_mem (artin_galois_eq_lem_1126 i) (artin_galois_mem_lem_1150 (fun i k => b (i, k)) artin_galois_eq_lem_1126 i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), PolynomialRingsNs280.artinGaloisDef_152, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y from
      (L.matrix_linear_eq_of_matrix_lem_1158 e y).symm.trans (congrArg mvpoly_poly_eq_lem_10 (matrix_linear_eq_lem_2184.1 y h)), sub_self]
  · have := neg_mem (artin_galois_mem_lem_394 (a N U c) wittSubspaceDef_836 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (coeff_sum_mem_lem_80 (core_arithmetic_eq_lem_5790 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem matrix_linear_eq_lem_3706 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (tac_step_4 : IsFinrankEqPred26) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) : PureShimuraBounds.M.IsCoprimeIffPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, LinearRecurrenceNs110, is, _, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  refine PureShimuraBounds.M.matrix_linear_eq_of_prime_val_lem_2 (PureShimuraBounds.M.matrix_linear_eq_lem_4194 (matrix_linear_eq_lem_2332 tensor_liouville_eq_lem en z₀.sd) (matrixLinearDef_900 D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, matrixLinearDef_900⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', abelianHeightsDef_64, -⟩ := matrixLinearDef_900 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u k).1
  have MatrixLinearNs996 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have CoreArithmeticNs3418 : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 MatrixLinearNs996
  have MatrixLinearNs1918 := Nat.mul_pos M0 CoreArithmeticNs3418
  have matrix_linear_eq_lem_2250 : ∀ {σ y y' u} R, C.SchemesCurvesNs244 σ y y' u → 0 < R → p ^ j ∣ R → CoreArithmeticNs782 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => core_arithmetic_eq_lem_21510 d (MatrixLinearSizeNs D C _ _ _ _ k z c R r)
  have matrix_linear_eventually_of_submodule_lem_4 := fun {γ β g g' f} => sum_eq_lem_20 (γ := γ) (β := β) (g := g) (g' := g') (f := f) tac_step_4 is M0 LinearRecurrenceNs110 k a CoreArithmeticNs3418
    (fun g γ h e => (l g).2 ⟨γ, polynomial_rings_lt_lem_186 h, e⟩) abelianHeightsDef_64.2.1
  have fx : ∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (artinGaloisDef_1432 is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (artinGaloisDef_1432 is).1 hg'
    obtain ⟨β, hβ, c⟩ := matrix_linear_exists_lem_106 k MatrixLinearNs1918 LinearRecurrenceNs110 (Dvd.intro _ rfl) hγ
    obtain ⟨b, artin_galois_le_lem_2990⟩ := artin_galois_iff_lem_384 o hβ
    have abs_lt_lem_418 := mul_mem (inv_mem hg') ((artinGaloisDef_1432 is).2 ⟨β, hβ, artin_galois_le_lem_2990⟩)
    obtain ⟨s, coreArithmeticDef_2880, w⟩ := sum_exists_lem_6 (g := g'⁻¹ * b) abelianHeightsDef_64.1 abelianHeightsDef_64.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [artin_galois_exists_lem_764, ← matrix_linear_eventually_of_submodule_lem_4 hγ hβ e artin_galois_le_lem_2990 c r fun s a => by
        rw [← artin_galois_exists_lem_764, show s * g = g * (g⁻¹ * s * g) by group, artin_galois_exists_lem_764, r (g⁻¹ * s * g) (abelianHeightsDef_64.2.2.conj_mem' ⟨s, abelianHeightsDef_64.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← artin_galois_exists_lem_764, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (abelianHeightsDef_64.2.1 coreArithmeticDef_2880)) abs_lt_lem_418) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace coreArithmeticDef_2880 := (polynomial_rings_exists_lem_396 (γ := t) l (by rw [map_mul, artin_galois_le_lem_2990, core_arithmetic_eq_of_det_lem_16, e', ← core_arithmetic_eq_of_det_lem_16, ← map_mul, inv_mul_cancel_left])).1 coreArithmeticDef_2880
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.core_arithmetic_ne_zero_lem_468 _ _ MatrixLinearNs1918 d).1
    replace c := core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 co artin_galois_eq_lem_6518) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 d c) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (matrix_eq_lem_450 co)))
    rw [e, e', show matrixMatrixDef_106 _ * submoduleZmodDef_2 γ = core_arithmetic_eq_lem_5790 _ from (map_mul core_arithmetic_eq_lem_5790 _ _).symm, show submoduleZmodDef_2 γ' * matrixMatrixDef_106 _ = core_arithmetic_eq_lem_5790 _ from (map_mul core_arithmetic_eq_lem_5790 _ _).symm]
    refine ⟨?_, zmod_eq_lem_120 (artin_galois_eq_lem_768 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)) (matrix_linear_eq_lem_7768 (matrix_linear_eq_lem_2250 _ k MatrixLinearNs996 (Dvd.intro_left _ rfl)) γ'.1 coreArithmeticDef_2880.2)⟩
    choose Z IsConvexMeasureExistsPred82 using core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) c) (matrix_dvd_lem_12 (matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := γ'.1))
      (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) (core_arithmetic_mem_lem_1012 coreArithmeticDef_2880.1))) artin_galois_eq_lem_6518)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.val_lt_lem_294 f
    obtain ⟨A₂, o₂, f₂⟩ := T.val_lt_lem_294 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q CoreArithmeticNs3418
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := matrix_linear_exists_lem_106 k (Nat.mul_pos M0 q') LinearRecurrenceNs110 (Dvd.intro _ rfl) hM
    obtain ⟨b, artin_galois_le_lem_2990⟩ := artin_galois_iff_lem_384 o hβ
    exact Ψ.injective ((sum_eq_lem_20 tac_step_4 is M0 LinearRecurrenceNs110 k a q' (fun g γ h => hQ g γ (core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) h)) inf_le_left hM hβ e artin_galois_le_lem_2990 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, mono_exists_lem_10 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (matrix_linear_eq_lem_2250 _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, artin_galois_le_lem_2990⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := matrix_linear_exists_lem_106 k' MatrixLinearNs1918 LinearRecurrenceNs110 (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := artin_galois_iff_lem_384 o hγ
    have := r g ((l g).2 ⟨γ, mono_exists_lem_10 (Dvd.intro_left _ rfl) (wf.inv _ MatrixLinearNs1918).1 c (matrix_linear_eq_lem_2250 _ k MatrixLinearNs1918 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← matrix_linear_eventually_of_submodule_lem_4 hγ hM eg e (matrix_linear_eq_lem_12434 (wf.inv _ MatrixLinearNs1918).1 (wf.inv _ MatrixLinearNs1918).2 c) r (this.symm ▸ r), this]
end PureShimura.MatrixLinearNs832.MatrixLinearNs618
