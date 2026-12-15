import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.MatrixLinear.PolynomialRingsNs1402Iff160
import Proofs.ArtinGalois.ArtinGaloisNs3178MatrixLinearEq
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsIff
import Proofs.PolynomialRings.PolynomialRingsNs2008MatrixLinearExists

set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial hiding funext
open PolynomialRingsNs1402 MatrixLinearNs2160.MatrixLinearNs718.J
theorem matrix_linear_eq_lem_2958 : PolynomialRingsStruct298 → IsPolynomialRingsMemPred24 → IsPolynomialRingsEqPred454 := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m matrix_linear_le_lem_2338 artin_galois_prop_of_ideal_lem_22 V y D ⟨hV, un, v3, matrix_linear_le_lem_1238⟩ polynomial_rings_iff_lem_218
  obtain ⟨c, -, hc⟩ := o.val_fld_4270
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m matrix_linear_le_lem_2338 q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m matrix_linear_le_lem_2338 q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance
  have ideal_iff_lem_78 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, h_step_hyp_15034, prop_fld_2348⟩ := ProjectiveVarieties.W.PolynomialRingsNs2008.prod_eq_lem_460 o.sat m
  obtain ⟨ψ, hψ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have convexMeasureDef_464 : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (matrix_linear_eq_of_mvpoly_poly_lem_12 _).symm.trans ((artin_galois_prop_of_ideal_lem_22.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12] at v3 matrix_linear_le_lem_1238
  generalize I.comap (map O.subtype) = J at matrix_linear_le_lem_2338 v3 matrix_linear_le_lem_1238 st ideal_iff_lem_78
  subst st
  have can : WittSubspaceNs614 n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := matrix_linear_le_lem_2338.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => prop_fld_2348 l ((artin_galois_prop_of_ideal_lem_22.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have polynomial_rings_exists_lem_116 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, sum_prop_of_coeff_lem, IsSchemesCurvesNeZeroPred10⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have matrix_linear_mem_lem_1776 : ∀ l, z l l = 1 := fun l => (sum_prop_of_coeff_lem l l).trans (div_self (x0 l))
  have matrixDef_896 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← IsSchemesCurvesNeZeroPred10, ArtinGaloisNs3178.matrix_linear_eq_of_mvpoly_poly_lem_4 ψ h, inv_pow, div_eq_inv_mul]
  have h_step_hyp_1026 : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [matrixDef_896 l _ _ (hd j), convexMeasureDef_464, zero_div]
  have core_arithmetic_eq_lem_20772 : ∀ l, ∀ f ∈ IsAbsExistsPred10 (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((matrix_linear_mem_lem_1776 l).symm.trans (congrFun h l)), h_step_hyp_1026 l⟩)).2
  have abs_sum_eq_lem_10 : ∀ l, ∀ f ∈ IsAbsExistsPred10 (IsAbsExistsPred10 (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, core_arithmetic_eq_lem_20772 l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, matrix_linear_mem_lem_1776, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize IsAbsExistsPred10 (IsAbsExistsPred10 (gen G) ⊔ Ideal.span {C π}) = P at v3 matrix_linear_le_lem_1238 abs_sum_eq_lem_10
  have coeffDef_70 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [matrixDef_896 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (coeffDef_70 l f k h).1).eq_of_not_lt (mt (coeffDef_70 l f k h).2.1 a)
  have h_step_hyp_10892 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (coeffDef_70 l (X j) 1 (isHomogeneous_X _ j)).1
  have h_mem_hyp_2670 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (coeffDef_70 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have artin_galois_eq_lem_7100 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := PolynomialRingsNs1402.matrix_linear_mem_of_mvpoly_poly_lem_134 U x0
    simp only [← sum_prop_of_coeff_lem] at hl
    obtain ⟨φ, w, -, b, e⟩ := artin_galois_eq_lem_6632 ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.val_fld_5140 N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (matrix_linear_mem_lem_1776 l))) fun j => Subtype.ext ((e _).trans (h_step_hyp_1026 l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have matrix_linear_prop_of_val_lem_8 : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), mvpolyPolyMvpolyDef G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (IsDerivExistsPred14 D u) ≤ V.valuation (IsDerivExistsPred14 D fun k => z l (S k)) := fun l S ι κ a r u hu => PolynomialRingsNs1402.bound D fun i => by
    have k := matrix_linear_mem_of_mvpoly_poly_lem_64 D ψ h_mem_hyp_2670 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_step_hyp_10892 l) (fun i => G (ι i)) κ (fun i => h_step_hyp_1026 l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => PolynomialRingsNs1402.val_iff_lem_160 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, matrix_linear_mem_lem_1776, show PolynomialRingsNs1402.val_iff_lem_160 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, e⟩ := matrix_linear_le_lem_1238 _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← matrixDef_896 l f s mvpoly_poly_eq_lem_1986, ← matrixDef_896 l g s polynomial_rings_eq_lem_4406]
    exact mvpoly_poly_ne_zero_lem_320 D (a := ⟨_, (coeffDef_70 l f s mvpoly_poly_eq_lem_1986).1⟩) (b := ⟨_, (coeffDef_70 l g s polynomial_rings_eq_lem_4406).1⟩) (polynomial_rings_eq_lem_6610.1 (v1 l g s polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, inf_place_fld_8, -, u₀, r₀⟩ := artin_galois_eq_lem_7100 V h_mem_hyp_2670
  have c₀ := matrix_linear_prop_of_val_lem_8 l₀ S₀ ι₀ inf_place_fld_8 (fun h => ((coeffDef_70 l₀ _ _ (hm ι₀ inf_place_fld_8)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := matrix_det_ne_zero_of_val_lem D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) polynomial_rings_iff_lem_218.dual
  have IsCoreArithmeticExistsPred468 := nz u0 (c₀ u hu)
  refine ⟨_, IsCoreArithmeticExistsPred468, c₀, fun M g tac_step_4 le U hU => ?_⟩
  have h_mem_hyp_3532 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, h_eq_hyp_3806, artinGaloisDef_738, r⟩ := artin_galois_eq_lem_7100 U h_mem_hyp_3532
  refine ⟨fun k => z l (S k), fun k => h_eq_hyp_3806 _, ?_⟩
  rw [one_mul]
  have h_step_hyp_38630 : UniformBounds.ArtinGaloisNs1316 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ PolynomialRingsNs1892.expDef_4 n) := by
    have := PolynomialRingsNs1892.polynomial_rings_iff_lem_218 (PolynomialRingsNs1892.expDef_4 n) polynomial_rings_iff_lem_218
    rwa [show y ∘ PolynomialRingsNs1892.expDef_4 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (IsDerivExistsPred14 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← IsSchemesCurvesNeZeroPred10] at e
    simp only [sum_prop_of_coeff_lem] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨polynomial_rings_exists_lem_116, convexMeasureDef_464⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_hyp_38630
      (PolynomialRingsNs1892.tac_step_4 (PolynomialRingsNs1892.expDef_4 n) tac_step_4) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (matrix_linear_mem_lem_1994 ir hU i) h_eq_hyp_3806 artinGaloisDef_738
  have h_step_hyp_29110 : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => h_mem_hyp_3532 _) h_eq_hyp_3806
  obtain ⟨δ0, -, h_step_hyp_19110⟩ := polynomial_rings_eq_lem_6610.1 artinGaloisDef_738
  have le' := matrix_linear_prop_of_val_lem_8 l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := abs_sum_eq_lem_10 l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (mvpolyPolyMvpolyDef G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (h_step_hyp_29110 t) h_step_hyp_19110)) r _ fun k => h_step_hyp_10892 l₀ (S₀ k)
  have h_step_hyp_18308 := nz IsCoreArithmeticExistsPred468 le'
  have h_eq_hyp_422 := (val_iff_lem_76 h_step_hyp_18308 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨h_le_hyp_10430, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have submoduleMatrixSubmoduleDef : IsAbsExistsPred10 (gen (complexAnalyticDef_134 O.subtype G)) = I := by
    rw [h_le_hyp_10430]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans ideal_iff_lem_78.le)).trans h_step_hyp_15034.le) (ideal_iff_lem_78.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ArtinGaloisNs3178.mvpoly_poly_exists_lem_126 (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have artin_galois_le_lem_508 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.val_fld_1066 N _ d' K R _ (complexAnalyticDef_134 O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨polynomial_rings_exists_lem_116, fun f k h => (SetLike.ext_iff.1 submoduleMatrixSubmoduleDef f).trans (artin_galois_prop_of_ideal_lem_22.1 f k h)⟩ (x0 l)
  have matrix_linear_le_lem_1332 := o.val_fld_5812 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have zmodZmodDef_114 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (sum_prop_of_coeff_lem l j).symm⟩
  have h_eq_hyp_2080 : eval₂ ψ (z l) (mvpolyPolyMvpolyDef G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) zmodZmodDef_114
  obtain ⟨s, hs⟩ := norm_integral_eq_of_measurable_lem _ h_eq_hyp_2080 δ0 fun W a b => (val_iff_lem_76 h_step_hyp_18308 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (zmodZmodDef_114 j)) (polynomial_rings_eq_lem_6610.2 ⟨δ0, a _ h_eq_hyp_2080, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (sum_prop_of_coeff_lem l j)⟩) hs
  obtain ⟨t, ht⟩ := PolynomialRingsNs1402.witt_subspace_prop_lem_2 (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (coeffDef_70 l _ _ (hm ι κ)).1 s) h_eq_hyp_422) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := ideal_iff_lem_88 ψ (matrix_linear_mem_lem_1776 l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := abs_sum_eq_lem_10 l f ((coeffDef_70 l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [val_iff_lem_76 h_step_hyp_18308 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem h_step_hyp_19110 s) (h_step_hyp_29110 t)
end ProjectiveVarieties.B
