import Proofs.PolynomialRings.MMatrixLinearNs814
import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.PolynomialRings.MatrixLinearNs2644SubmodulePrimeAbs
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.KCoreArithmeticNs2252
import Proofs.PolynomialRings.PolynomialRingsNs1070PolynomialRingsLe
import Proofs.PolynomialRings.ROpt
import Proofs.ArtinGalois.ConstantZeroCoreArithmeticNs2670

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.MatrixLinearNs2644
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 Matrix MvPolynomial Set PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274
open Algebra (adjoin subset_adjoin adjoin_le)
open PureShimura.PolynomialRingsNs2190 (artin_galois_eq_lem_10032 card_le_of_matrix_lem_2)
open PureShimura.ArtinGaloisNs1350.constantZero (polynomial_rings_iff_lem_318 mvpoly_poly_exists_lem_94)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem polynomial_rings_le_lem_956 (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem IsSubmoduleIffPred42 : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem mvpoly_poly_card_le_lem_30 (b : ContainsSpecialLinear R) : ContainsSpecialLinear (A j R) := b.trans (polynomial_rings_le_lem_956 j R)
theorem small {β : Type} [MatrixLinearNs44 ℂ β] (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ A 1 R) {x : β} (h : ArtinGaloisNs2632 ℂ (A 2 (A 1 R)) () x) : IsArtinGaloisEqPred1018 ℂ (A 4 R) x :=
  CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β _ (mvpoly_poly_card_le_lem_30 (mvpoly_poly_card_le_lem_30 b)) (Nat.zero_le _) (c.trans (polynomial_rings_le_lem_956 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 R P) : ∃ G : MvPolynomial σ AlgebraicNumbers, map (algebraMap AlgebraicNumbers ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem mvpoly_poly_card_ne_zero_lem_12 {G : MvPolynomial σ AlgebraicNumbers} (h : PolynomialRingsNs8 R (map (algebraMap AlgebraicNumbers ℂ) G)) : PolynomialRingsNs8 R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap AlgebraicNumbers ℂ).injective] using h.1,
    fun μ => K.MatrixLinearNs2644.polynomial_rings_eq_of_coeff_lem_18 (algebraMap AlgebraicNumbers ℂ) (coeff_map (algebraMap AlgebraicNumbers ℂ) G μ ▸ h.2 μ)⟩
theorem core_arithmetic_eq_lem_300 (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : PolynomialRingsNs8 R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    PolynomialRingsNs8 (A 4 R) Q := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨n⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) p
  have q := mvpoly_poly_coeff_mem_lem_2 ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (mvpolyPolyDef_182 : CoreArithmeticNs2062 σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ mvpoly_poly_coeff_eq_zero_lem_10 _ z))
  obtain ⟨Q', rfl⟩ := d
  have artin_galois_mem_lem_526 : {c : CoreArithmeticNs2062 σ R → ℂ | (combinatorics_graph_eq_lem_5482 c).coeff (mvpolyPolyDef_182 μ) = 1 ∧ combinatorics_graph_eq_lem_5482 c ∣ Q * Q'}.Finite :=
    (mvpoly_poly_coeff_dvd_lem_4 P0 (mvpolyPolyDef_182 μ)).preimage (f := combinatorics_graph_eq_lem_5482) fun c _ c' _ z => funext fun m => by rw [← coeff_eq_zero_lem_318 c, z, coeff_eq_zero_lem_318]
  have w := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit (CoreArithmeticNs2062 σ R → ℂ) _ (mvpoly_poly_card_le_lem_30 b) (Nat.zero_le _) (polynomial_rings_le_of_abs_lem_2 b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : CoreArithmeticNs2062 σ R → ℂ, ∀ w : σ → ℂ,
    eval w (combinatorics_graph_eq_lem_5482 u.2) * eval w (combinatorics_graph_eq_lem_5482 c) = eval w (Q * Q')) (polynomial_rings_prop_of_abs_lem_6 b) () () (fun m => Q.coeff (mvpolyPolyDef_182 m)) ⟨e, fun m => Q'.coeff (mvpolyPolyDef_182 m), fun w => by
      rw [q, mvpoly_poly_coeff_mem_lem_2 ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine artin_galois_mem_lem_526.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(coeff_eq_zero_lem_318 c μ).trans u, combinatorics_graph_eq_lem_5482 c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ polynomial_rings_mem_of_card_lem_2 (fun m => small b (polynomial_rings_le_of_abs_lem_2 b _) w.1 (m, ())) ((polynomial_rings_le_of_abs_lem_2 b _).trans (polynomial_rings_le_lem_956 3 _))
section
variable (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : IsArtinGaloisEqPred1512 R V)
include b n hV
theorem convex_measure_eq_zero_lem_18 : (IsArtinGaloisEqPred1512 (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ diff_deriv_eq_lem ℂ (κ → ℂ) ≤ A 1 R := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) hV).comp
  exact ⟨polynomial_rings_prop_of_abs_lem_6 b, polynomial_rings_le_of_abs_lem_2 b _⟩
variable (l : r ≤ R)
include l
theorem convexMeasureDef_34 : (IsArtinGaloisEqPred1512 (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ diff_deriv_eq_lem ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) hV).comp
  exact ⟨polynomial_rings_prop_of_abs_lem_6 b, polynomial_rings_le_of_abs_lem_2 b _⟩
theorem deriv_eq_lem_18 {g : (κ → ℂ) × ℂ → ℂ} (h : MatrixLinearNs2040 ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (IsArtinGaloisEqPred1512 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ diff_deriv_eq_lem ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨l⟩
  have : ∀ x y, CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) hV).comp
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) h).comp
  exact ⟨polynomial_rings_prop_of_abs_lem_6 b, polynomial_rings_le_of_abs_lem_2 b _⟩
omit hV in
theorem combinatorics_graph_eq_lem_46 {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : IsArtinGaloisEqPred1512 R V) : (IsArtinGaloisEqPred1512 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ diff_deriv_eq_lem ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) hV).comp
  exact ⟨polynomial_rings_prop_of_abs_lem_6 b, polynomial_rings_le_of_abs_lem_2 b _⟩
end

variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem polyIdealPrimeDef : CardStruct106 := PureShimuraBounds.K.PolynomialRingsNs1070.polyIdealPrimeDef CoreArithmeticNs186.core_arithmetic_eq_lem_19180 CoreArithmeticNs186.polynomialRingsDef_528 CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 CoreArithmeticNs186.core_arithmetic_eq_lem_8224 CoreArithmeticNs186.polynomial_rings_eq_lem_1386
omit [Fintype σ] in
theorem witt_subspace_eq_lem_746 (y : T.X) (u : σ → T.R) (G : MvPolynomial σ AlgebraicNumbers) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap AlgebraicNumbers ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem artin_galois_le_lem_1072 (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ polynomial_rings_eq_lem_4492 m y := funext fun b => by
  simp [mulVec, dotProduct, polynomial_rings_eq_lem_4492]
theorem polynomial_rings_eq_lem_7418 (f : T.R) : IsIntegral (adjoin AlgebraicNumbers (range m.z)) f :=
  (m.artin_galois_mem_lem_254 f).map_of_comp_eq (Subring.inclusion (m.core_arithmetic_le_lem_2526 (S := (adjoin AlgebraicNumbers (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem polynomial_rings_eq_lem_1652 {S : Subalgebra AlgebraicNumbers T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  artin_galois_eq_lem_10032 (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars AlgebraicNumbers) (range_subset_iff.2 h) u) (polynomial_rings_eq_lem_7418 m f)
include m in
theorem gen : ∃ ξ : T.X, GeneralPosition ξ := by
  have : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType AlgebraicNumbers (adjoin AlgebraicNumbers (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.polynomial_rings_eq_lem_5622 (k := AlgebraicNumbers) (B := adjoin AlgebraicNumbers (range m.z))
  obtain ⟨y, -⟩ := constantZero.polynomial_rings_eq_lem_3212 m
  obtain ⟨c, u, v⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin AlgebraicNumbers (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ AlgebraicNumbers, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.matrix_linear_nonempty_lem_12 fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun linear_recurrence_eq_lem_96 => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (polynomial_rings_eq_lem_7418 m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero linear_recurrence_eq_lem_96)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem polynomial_rings_prop_lem_1506 (a : AlgebraicIndependent AlgebraicNumbers x) (c : ∀ i, IsIntegral (adjoin AlgebraicNumbers (range x)) (m.z i)) (f : T.R) :
    (aeval (R := AlgebraicNumbers) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := AlgebraicNumbers) x).toRingHom.toAlgebra
  (polynomial_rings_eq_lem_1652 m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem convex_measure_eq_lem_120 {f : T.R} (i : (aeval (R := AlgebraicNumbers) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := i
  refine (Polynomial.finite_setOf_isRoot (witt_subspace_eq_lem_336.map (aeval (R := AlgebraicNumbers) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) core_arithmetic_exists_lem_182).trans (map_zero _)))
theorem witt_subspace_eq_lem_6 (b : ContainsSpecialLinear R) (l : r ≤ R) (a : AlgebraicIndependent AlgebraicNumbers x) (i : ∀ f, (aeval (R := AlgebraicNumbers) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : GeneralPosition ξ) (h : ArtinGaloisNs2632 ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, PolynomialRingsNs8 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbers] T.R) f = 0 := by
  let := (aeval (R := AlgebraicNumbers) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) AlgebraicNumbers) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) AlgebraicNumbers) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨l⟩
  have polynomial_rings_eq_lem_3516 : ContainsSpecialLinear (A 2 (A 1 R)) := mvpoly_poly_card_le_lem_30 (mvpoly_poly_card_le_lem_30 b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (polynomial_rings_le_of_abs_lem_2 b _).trans (polynomial_rings_le_lem_956 2 _)
  have p' := polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_34 (τ := (Fin r × Unit) ⊕ Unit) n1 ((polynomial_rings_le_of_abs_lem_2 b _).trans (polynomial_rings_le_lem_956 2 _)) (K.P.IsCoreArithmeticEqPred2 polynomial_rings_eq_lem_3516)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => mvpoly_poly_eq_lem_2430 (K.P.IsCoreArithmeticEqPred2 polynomial_rings_eq_lem_3516) _) p) (mvpoly_poly_le_lem_174 polynomial_rings_eq_lem_3516)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, coreArithmeticDef_776⟩ := lift p'
  rw [← coreArithmeticDef_776] at p' v
  have d : minpoly (MvPolynomial (Fin r) AlgebraicNumbers) f ∣ optionEquivLeft AlgebraicNumbers _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (witt_subspace_eq_lem_746 ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := AlgebraicNumbers) x).toRingHom f).comp
      (optionEquivLeft AlgebraicNumbers (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := AlgebraicNumbers) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, coreArithmeticDef_482⟩ := (optionEquivLeft AlgebraicNumbers (Fin r)).surjective (minpoly (MvPolynomial (Fin r) AlgebraicNumbers) f)
  have s : PolynomialRingsNs8 (A 8 R) Q := mvpoly_poly_card_ne_zero_lem_12 (core_arithmetic_eq_lem_300 (mvpoly_poly_card_le_lem_30 polynomial_rings_eq_lem_3516) (n1.trans (polynomial_rings_le_lem_956 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft AlgebraicNumbers (Fin r))).1 (coreArithmeticDef_482 ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff AlgebraicNumbers Q _ 0, coreArithmeticDef_482, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← coreArithmeticDef_482]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff AlgebraicNumbers Q j μ).symm ▸ s.2 _⟩
variable (b : ContainsSpecialLinear R) (n : Fintype.card m.κ ≤ R) (hV : IsArtinGaloisEqPred1512 R (· ∈ range (polynomial_rings_eq_lem_4492 m)))
include b n hV
theorem mvpoly_poly_irred_eq_zero_lem_4 (l : r ≤ R) (N : MatrixLinearNs814 m R π x) (f : T.R) {ξ} (G : GeneralPosition ξ) (h : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, PolynomialRingsNs8 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbers] T.R) f = 0 := by
  have i := polynomial_rings_prop_lem_1506 N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ polynomial_rings_eq_lem_4492 m y := fun y => by rw [N.eq]; exact artin_galois_le_lem_1072 m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := deriv_eq_lem_18 b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact witt_subspace_eq_lem_6 b l N.ind i f G ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (mvpoly_poly_card_le_lem_30 b) c2 (polynomial_rings_le_of_abs_lem_2 b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, matrix_linear_le_lem_2040⟩ := K.R.opt P
    obtain ⟨ρ, polynomial_rings_le_lem_1078⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (matrix_linear_le_lem_2040 ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => convex_measure_eq_lem_120 (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := polynomial_rings_eq_lem_4492 m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← polynomial_rings_le_lem_1078, z, Polynomial.eval_zero])).2 ((polynomial_rings_le_lem_1078 _ _).trans v)))).1
theorem matrix_sum_exists_lem_10 : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ MatrixLinearNs814 m (A 6 R) π x := by
  have complexAnalyticDef_58 : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := card_abs_exists_of_mvpoly_poly_lem_2 (k := AlgebraicNumbers) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := convexMeasureDef_34 b n hV (l.trans n)
    have I := ((polyIdealPrimeDef _ _ _ _ ((of π).map Int.cast) (mvpoly_poly_card_le_lem_30 b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (polynomial_rings_le_lem_956 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [complexAnalyticDef_58] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap AlgebraicNumbers ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun matrixLinearDef_936 => z ((artin_galois_exists_lem_598 T.ev T.ind matrixLinearDef_936 fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, artin_galois_le_lem_1072 m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (artin_galois_le_lem_1072 m (of π) y).symm, witt_subspace_eq_lem_746, u, map_zero]
  obtain ⟨π₀, h⟩ := mvpoly_poly_exists_lem_94 m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (card_le_of_matrix_lem_2 a fun _ => (polynomial_rings_eq_lem_1652 m c₀ _).isAlgebraic) (card_le_of_matrix_lem_2 a₀ fun _ => (polynomial_rings_eq_lem_1652 m c _).isAlgebraic)
  have core_arithmetic_le_lem_4402 : ContainsSpecialLinear (A 5 R) := mvpoly_poly_card_le_lem_30 b
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (Fintype.card m.κ) 0 := ⟨n.trans (polynomial_rings_le_lem_956 5 R)⟩
  refine ⟨of π, _, le_trans (card_le_of_matrix_lem_2 (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (polynomial_rings_le_of_abs_lem_2 core_arithmetic_le_lem_4402 _)), complexAnalyticDef_58 π, a, c⟩
  rw [EquivLike.range_comp]
  exact (polynomial_rings_eq_lem_7418 m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include g
theorem polynomial_rings_eq_lem_2612 : IsMvpolyPolyMatrixExistsPred20 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun _ _ R h _ _ _ l N f _ G t => (mvpoly_poly_irred_eq_zero_lem_4 h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (core_arithmetic_le_lem_2526 g (by omega) R), fun i => polynomial_rings_eq_lem_1320 (u.2.2.2.1 i) (core_arithmetic_le_lem_2526 g (by omega) R), u.2.2.2.2⟩
theorem polynomial_rings_eq_lem_4580 (matrixLinearDef_1292 : IsMatrixExistsPred116 F) : IsMvpolyPolyIrredExistsPred6 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun T m R ⟨b, n, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (polynomial_rings_le_lem_956 9 R).trans (g.le R)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) T.n 0 := ⟨linear_recurrence_eq_lem_500⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (polynomial_rings_le_of_abs_lem_2 b _).trans (core_arithmetic_le_lem_2526 g (n := 1) (by omega) R)
  have h := matrixLinearDef_1292 T m _ ⟨b.trans (u R), n.trans (u R), linear_recurrence_eq_lem_486.trans (u R), linear_recurrence_eq_lem_500.trans (u R), linear_recurrence_eq_lem_320.trans (u R), K.P.matrix_linear_eq_lem_5486 hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show PolynomialRingsNs90 m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨polynomial_rings_eq_lem_1320 p.1 (u R), p.2⟩, q.2.2.2⟩
  have polynomial_rings_eq_lem_4406 : ContainsSpecialLinear (F (F R)) := (b.trans (u R)).trans (u _)
  have sqrtNormIntegralDef : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := polynomial_rings_prop_lem_1506 a c
  obtain ⟨c1, c2⟩ := combinatorics_graph_eq_lem_46 polynomial_rings_eq_lem_4406 ((n.trans (u R)).trans (u _)) sqrtNormIntegralDef h
  have e := (core_arithmetic_le_lem_2526 g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (witt_subspace_eq_lem_6 polynomial_rings_eq_lem_4406 sqrtNormIntegralDef a i f G ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (mvpoly_poly_card_le_lem_30 polynomial_rings_eq_lem_4406) c2 (polynomial_rings_le_of_abs_lem_2 polynomial_rings_eq_lem_4406 _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (convex_measure_eq_lem_120 (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => polynomial_rings_eq_lem_1320 (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem polynomial_rings_eq_lem_3066 : IsMatrixAbsExistsPred4 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := matrix_sum_exists_lem_10 b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers (adjoin AlgebraicNumbers (range x))).injective
  have u := polynomial_rings_le_lem_956 6 R
  obtain ⟨s, h⟩ := deriv_val_exists_of_mvpoly_poly_lem (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182, -, matrix_linear_ne_zero_lem_334⟩ := mvpoly_poly_irred_eq_zero_lem_4 (mvpoly_poly_card_le_lem_30 b) (n.trans u) (K.P.matrix_linear_eq_lem_5486 hV u) (l.trans u) N (m.z i) G (poly_nat_deg_eq_lem_22 (R := A 5 R) (mvpoly_poly_card_le_lem_30 b)
      (n.trans (polynomial_rings_le_lem_956 5 R)) (mvpoly_poly_eq_lem_2430 (K.P.IsCoreArithmeticEqPred2 (mvpoly_poly_card_le_lem_30 b)) i) (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (c := 1) (Int.ofNat_le.2 (K.P.IsCoreArithmeticEqPred2 (k := 1) (mvpoly_poly_card_le_lem_30 b))) (K.P.IsCoreArithmeticEqPred2 (mvpoly_poly_card_le_lem_30 b))))
      (by simp) (by simp [polynomial_rings_eq_lem_4492]))
    refine ⟨_, (witt_subspace_eq_lem_336.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans core_arithmetic_exists_lem_182,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ matrix_linear_ne_zero_lem_334)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have core_arithmetic_le_lem_4402 : ContainsSpecialLinear (A 14 R) := mvpoly_poly_card_le_lem_30 b
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 core_arithmetic_le_lem_4402) (Fintype.card m.κ) 0 := ⟨n.trans (polynomial_rings_le_lem_956 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (core_arithmetic_le_lem_2526 g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((polynomial_rings_le_of_abs_lem_2 core_arithmetic_le_lem_4402 _).trans (IsSubmoduleIffPred42.trans_le (core_arithmetic_le_lem_2526 g (by omega) R)))), (h i).2⟩⟩
theorem polynomial_rings_eq_lem_218 : IsPolynomialRingsExistsPred142 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := polynomial_rings_eq_lem_3066 g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := convex_measure_eq_zero_lem_18 b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.ideal_mem_of_mvpoly_poly_lem_12 (L := ℂ) ((((polyIdealPrimeDef _ _ _ _ () (mvpoly_poly_card_le_lem_30 b) (Nat.zero_le _) (n.trans (polynomial_rings_le_lem_956 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨polynomial_rings_eq_lem_1320 (mvpoly_poly_card_ne_zero_lem_12 v.2) (IsSubmoduleIffPred42.trans_le (core_arithmetic_le_lem_2526 g (by omega) R)), polynomial_rings_iff_lem_318 fun y => (witt_subspace_eq_lem_746 y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (witt_subspace_eq_lem_746 y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (mvpoly_poly_card_le_lem_30 b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => polynomial_rings_le_lem_1476 (small b c2 t j) (core_arithmetic_le_lem_2526 g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := polynomial_rings_eq_lem_1652 m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers (adjoin AlgebraicNumbers (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end PureShimuraBounds.M.MatrixLinearNs2644
