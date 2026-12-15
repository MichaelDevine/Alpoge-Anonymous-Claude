import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.PolynomialRingsNs1402Iff160
import Proofs.ArtinGalois.ArtinGaloisNs3178MatrixLinearEq
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsIff
import Proofs.MatrixLinear.CoreArithmeticNs2152MatrixLinearExists
import Proofs.MatrixLinear.CoreArithmeticNs3146AttributePrimeEventually
import Proofs.MatrixLinear.MatrixLinearNs352MatrixLinearEq

set_option autoImplicit false
namespace ProjectiveVarieties.D
open MvPolynomial hiding funext
open IsLocalRing ProjectiveVarieties.B ProjectiveVarieties.B.PolynomialRingsNs1402 MatrixLinearNs2160.MatrixLinearNs718.J
theorem matrix_linear_eq_lem_4566 : CoreArithmeticStruct100 → IsPrimeExistsPred → IsPolynomialRingsPropPred2 → IsArtinGaloisEqPred1808 := by
  intro o matrix_linear_le_lem_368 pr N n d a b K _ _ O I m matrix_linear_le_lem_2338 R _ _ x V y D artin_galois_prop_of_ideal_lem_22 ⟨hV, v3, matrix_linear_le_lem_1238⟩ polynomial_rings_iff_lem_218
  obtain ⟨-, -, prop_fld_2348, e₀, cn⟩ := matrix_linear_le_lem_368 N n d a b K O I m matrix_linear_le_lem_2338
  have nN : n + 1 ≤ N := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.2 inferInstance
  have ideal_iff_lem_78 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have h_step_hyp_15034 : IsAbsExistsPred10 I = I := le_antisymm (W.CoreArithmeticNs3146.prime_eventually_lem m).2 (CombinatoricsGraphNs6.ideal_le_lem_92 I)
  obtain ⟨ψ, hψ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have matrix_eq_zero_lem_168 : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (MatrixLinearNs352.IsPolyCoeffNatDegNeZeroPred O.subtype k f ▸ ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b m).2.1 _ h k)
  have MatrixLinearNs1768 : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (matrix_linear_eq_of_mvpoly_poly_lem_12 x f).symm.trans ((artin_galois_prop_of_ideal_lem_22.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => prop_fld_2348 l (CombinatoricsGraphNs6.ideal_le_lem_92 _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((artin_galois_prop_of_ideal_lem_22.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have prime_val_lt_lem_8 : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.CoreArithmeticNs2152.matrix_linear_prop_lem_1844 matrix_linear_le_lem_2338.smooth
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12] at v3 matrix_linear_le_lem_1238
  generalize I.comap (map O.subtype) = J at v3 matrix_linear_le_lem_1238 ideal_iff_lem_78 matrix_eq_zero_lem_168 MatrixLinearNs1768 can cn
  have polynomial_rings_eq_lem_3520 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, ArtinGaloisNs2186 J (φ.comp (residue O)) w → ∀ f ∈ mvpolyPolyDef_276 J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem_26 _ φ w).2 ((CombinatoricsGraphNs6.matrix_linear_iff_of_ideal_lem_6 _ J φ w).2 h)).2 _ q)
  generalize mvpolyPolyDef_276 J = P at v3 matrix_linear_le_lem_1238 cn polynomial_rings_eq_lem_3520
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have polynomial_rings_exists_lem_116 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, sum_prop_of_coeff_lem, IsSchemesCurvesNeZeroPred10⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have matrix_linear_mem_lem_1776 : ∀ l, z l l = 1 := fun l => (sum_prop_of_coeff_lem l l).trans (div_self (x0 l))
  have matrixDef_896 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← IsSchemesCurvesNeZeroPred10, MatrixLinearNs352.matrix_linear_eq_of_mvpoly_poly_lem_4 ψ _ _ h, inv_pow, div_eq_inv_mul]
  have core_arithmetic_eq_lem_20772 : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [matrixDef_896 l _ _ h, MatrixLinearNs1768 f q k h, zero_div]
  have coeffDef_70 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [matrixDef_896 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : CombinatoricsGraphNs8 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (coeffDef_70 l f k h).1).eq_of_not_lt (mt (coeffDef_70 l f k h).2.1 a)
  have h_step_hyp_10892 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (coeffDef_70 l (X j) 1 (isHomogeneous_X _ j)).1
  have h_mem_hyp_2670 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (coeffDef_70 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have primeSpectrumIdealPrimeDef_4 : ∀ l (w : R), ∃ (c : K) (f g : CombinatoricsGraphNs8 N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, e⟩ := matrix_linear_le_lem_1238 w
    exact ⟨c, f, g, v1 l f s mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516, v1 l g s polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690, by
      rw [matrixDef_896 l f s mvpoly_poly_eq_lem_1986, matrixDef_896 l g s polynomial_rings_eq_lem_4406, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have artin_galois_eq_lem_7100 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → CombinatoricsGraphNs8 N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := PolynomialRingsNs1402.matrix_linear_mem_of_mvpoly_poly_lem_134 U x0
    simp only [← sum_prop_of_coeff_lem] at hl
    obtain ⟨φ, w, -, b, e⟩ := artin_galois_eq_lem_6632 ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (matrix_linear_mem_lem_1776 l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : CombinatoricsGraphNs8 N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := MatrixLinearNs352.all matrix_eq_zero_lem_168 (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (polynomial_rings_eq_lem_6610.1 (un f s r t)).1 (core_arithmetic_eq_lem_20772 l₀ f q s r)
    obtain ⟨l, convexMeasureDef_642⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := MatrixLinearNs352.artin_galois_eq_lem_7100 o.val_fld_5140 o.gen _ matrix_eq_zero_lem_168 can x' l convexMeasureDef_642 on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have submoduleDef_176 : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, sum_prop_of_coeff_lem, sum_prop_of_coeff_lem, sum_prop_of_coeff_lem, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (polynomial_rings_eq_lem_3520 k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [submoduleDef_176]
      exact mul_mem (polynomial_rings_eq_lem_6610.1 u1).2.2 (hl j)
    · rw [submoduleDef_176, MatrixLinearNs352.matrix_linear_eq_of_mvpoly_poly_lem_4 ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have matrix_linear_prop_of_val_lem_8 : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → CombinatoricsGraphNs8 N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (IsDerivExistsPred14 D u) ≤ V.valuation (IsDerivExistsPred14 D fun k => z l (S k)) := fun l S F κ linear_recurrence_eq_lem_96 a r u hu => PolynomialRingsNs1402.bound D fun i => by
    have k := matrix_linear_mem_of_mvpoly_poly_lem_64 D ψ h_mem_hyp_2670 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_step_hyp_10892 l) F κ linear_recurrence_eq_lem_96 a
      (M := Submodule.span V (Set.range fun k => PolynomialRingsNs1402.val_iff_lem_160 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, matrix_linear_mem_lem_1776, show PolynomialRingsNs1402.val_iff_lem_160 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, e⟩ := primeSpectrumIdealPrimeDef_4 l (u i)
    have h_mem_hyp_3274 : c ∈ O := prime_val_lt_lem_8 c (MatrixLinearNs352.IsAbelianHeightsLePred24 (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, h_mem_hyp_3274⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, h_mem_hyp_3274⟩]
    exact mvpoly_poly_ne_zero_lem_320 D (a := ⟨_, mul_mem (h_mem_hyp_2670 _) (polynomial_rings_eq_lem_6610.1 mvpoly_poly_eq_lem_1986).2.1⟩) (b := ⟨_, (polynomial_rings_eq_lem_6610.1 polynomial_rings_eq_lem_4406).2.1⟩) (polynomial_rings_eq_lem_6610.1 polynomial_rings_eq_lem_4406).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, inf_place_fld_8, f₀, -, -, u₀, r₀⟩ := artin_galois_eq_lem_7100 V h_mem_hyp_2670
  have c₀ := matrix_linear_prop_of_val_lem_8 l₀ S₀ F₀ inf_place_fld_8 (fun j => core_arithmetic_eq_lem_20772 _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := MatrixLinearNs352.matrix_det_ne_zero_of_val_lem (V := V) D (fun w => by
    obtain ⟨c, f, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, e⟩ := primeSpectrumIdealPrimeDef_4 l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, div_one]) polynomial_rings_iff_lem_218.dual
  have IsCoreArithmeticExistsPred468 := nz u0 (c₀ u hu)
  refine ⟨_, IsCoreArithmeticExistsPred468, c₀, fun M g tac_step_4 le U hU => ?_⟩
  have h_mem_hyp_3532 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, h_eq_hyp_3806, artinGaloisDef_738, h_step_hyp_23610, r⟩ := artin_galois_eq_lem_7100 U h_mem_hyp_3532
  refine ⟨fun k => z l (S k), fun k => h_eq_hyp_3806 _, ?_⟩
  rw [one_mul]
  have h_step_hyp_38630 : UniformBounds.ArtinGaloisNs1316 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ PolynomialRingsNs1892.expDef_4 n) := by
    have := PolynomialRingsNs1892.polynomial_rings_iff_lem_218 (PolynomialRingsNs1892.expDef_4 n) polynomial_rings_iff_lem_218
    rwa [show y ∘ PolynomialRingsNs1892.expDef_4 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (mvpolyPolyMvpolyDef F id κ)) = 1 →
      W.valuation g ≤ W.valuation (IsDerivExistsPred14 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← IsSchemesCurvesNeZeroPred10] at e
    simp only [sum_prop_of_coeff_lem] at b ⊢
    exact (o.val_fld_6150 N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨polynomial_rings_exists_lem_116, fun j => MatrixLinearNs1768 _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_hyp_38630
      (PolynomialRingsNs1892.tac_step_4 (PolynomialRingsNs1892.expDef_4 n) tac_step_4) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, h_step_hyp_19110⟩ := polynomial_rings_eq_lem_6610.1 artinGaloisDef_738
  have le' := matrix_linear_prop_of_val_lem_8 l S F κ (fun j => core_arithmetic_eq_lem_20772 _ _ (f1 j).1 _ (f1 j).2) h_step_hyp_23610 r _ fun k => h_step_hyp_10892 l₀ (S₀ k)
  have h_step_hyp_18308 := nz IsCoreArithmeticExistsPred468 le'
  have h_eq_hyp_422 := (val_iff_lem_76 h_step_hyp_18308 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := MatrixLinearNs352.complex_analytic_eq_lem_98 O.subtype matrix_eq_zero_lem_168
  have mvpolyPolyDef_250 : ArtinGaloisNs1996 (complexAnalyticDef_134 O.subtype G) x := ⟨polynomial_rings_exists_lem_116, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg IsAbsExistsPred10 ideal_iff_lem_78).trans h_step_hyp_15034)) f).trans (artin_galois_prop_of_ideal_lem_22.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ArtinGaloisNs3178.mvpoly_poly_exists_lem_126 (top_le_iff.1 (artin_galois_prop_of_ideal_lem_22.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have artin_galois_le_lem_508 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.val_fld_1066 N _ d₁ K R _ (complexAnalyticDef_134 O.subtype G) x l (fun j => (g1 j).2.map _)
    (MatrixLinearNs352.matrix_linear_prop_lem_10 o.gen o.schemes_curves_ne_zero_lem_170 (fun j => (g1 j).2.map _) (MatrixLinearNs352.matrix_linear_eq_of_ideal_lem _ can g2) mvpolyPolyDef_250) mvpolyPolyDef_250 (x0 l)
  have matrix_linear_le_lem_1332 := o.val_fld_5812 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have zmodZmodDef_114 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (sum_prop_of_coeff_lem l j).symm⟩
  have h_eq_hyp_2080 : eval₂ ψ (z l) (mvpolyPolyMvpolyDef F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) zmodZmodDef_114
  obtain ⟨s, hs⟩ := norm_integral_eq_of_measurable_lem _ h_eq_hyp_2080 δ0 fun W a b => (val_iff_lem_76 h_step_hyp_18308 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (zmodZmodDef_114 j)) (polynomial_rings_eq_lem_6610.2 ⟨δ0, a _ h_eq_hyp_2080, b⟩))
  have sV := mul_mem (pow_mem (polynomial_rings_eq_lem_6610.1 h_step_hyp_23610).2.1 s) h_eq_hyp_422
  rw [val_iff_lem_76 h_step_hyp_18308 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem h_step_hyp_19110 s) ?_
  rw [← funext (sum_prop_of_coeff_lem l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, matrix_linear_le_lem_842, e⟩ := ideal_iff_lem_88 (algebraMap K R) (matrix_linear_mem_lem_1776 l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, matrix_linear_mem_lem_1776, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have h_eq_hyp_4904 := (isHomogeneous_X_pow l e₀).mul matrix_linear_le_lem_842
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV h_eq_hyp_4904 ⊢
  have core_arithmetic_ne_lem_176 : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← IsSchemesCurvesNeZeroPred10, aeval_def, MatrixLinearNs352.matrix_linear_eq_of_mvpoly_poly_lem_4 _ _ _ h, ← aeval_def, (artin_galois_prop_of_ideal_lem_22.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [core_arithmetic_ne_lem_176 f' q h_eq_hyp_4904]
    exact zero_mem _
  obtain ⟨c, f₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := cn f' _ (Nat.le_add_right _ _) h_eq_hyp_4904 q
  have e2 := core_arithmetic_ne_lem_176 _ polynomial_rings_eq_lem_3516 (h_eq_hyp_4904.sub ((mvpoly_poly_eq_lem_1986.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, matrix_linear_eq_of_mvpoly_poly_lem_12, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (prime_val_lt_lem_8 c (MatrixLinearNs352.IsAbelianHeightsLePred24 (v1 l f₁ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) sV))) (eval₂_mem (fun _ _ => h_mem_hyp_3532 _) h_eq_hyp_3806)
end ProjectiveVarieties.D
