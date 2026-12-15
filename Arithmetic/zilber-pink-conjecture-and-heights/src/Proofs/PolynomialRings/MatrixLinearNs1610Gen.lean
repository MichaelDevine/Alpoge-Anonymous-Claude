import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.PolynomialRings.MatrixLinearNs1610Iff160
import Proofs.PolynomialRings.MatrixLinearNs1610CoeffNatDeg
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1610
open Matrix MvPolynomial PureShimura ArtinGaloisNs2270 PureShimuraBounds.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) (n : Fintype.card ι ≤ R) (h : IsArtinGaloisEqPred1512 R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, PolynomialRingsNs8 (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (Fintype.card ι) 0 := ⟨n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 abs_lt_lem_418) h).comp
  have := ((CoreArithmeticNs186.polyIdealPrimeDef Unit ι (A 1 R) (fun p => Z p.2) () (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _) (IsIdealAbsExistsPred n) (polynomial_rings_prop_of_abs_lem_6 abs_lt_lem_418)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [core_arithmetic_le_lem_2860] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : MvpolyPolyStruct108 := fun κ τ _ _ Z u R abs_lt_lem_418 n h c ⟨P, p0, p1⟩ => by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 abs_lt_lem_418) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (IsIdealAbsExistsPred (by omega)) (polynomial_rings_prop_of_abs_lem_6 abs_lt_lem_418) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq core_arithmetic_le_lem_2860)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact val_mem_lem (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem primeIntegralPrimeDef_4 : IsMvpolyPolyDetIffPred := fun Ω _ _ N submoduleAbsDef_18 _ ι _ G b Z R j P Q abs_lt_lem_418 n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, IsMvpolyPolyPropPred196 submoduleAbsDef_18 G b P Q ↔ eval (fun t => submoduleAbsDef_18.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * idealSubmoduleDef submoduleAbsDef_18 a (G t) = ∑ r, aeval G (Q t r) * idealSubmoduleDef submoduleAbsDef_18 a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G submoduleAbsDef_18.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 10) abs_lt_lem_418
  obtain ⟨P', Q', u, x0, x1⟩ := IsMatrixSumEqPred2 (𝓕 := {f : MvPolynomial ι ℂ // PolynomialRingsNs8 (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) B) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (by omega))) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (by omega))) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (by omega))) (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 h (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl)))
    (fun t => core_arithmetic_eq_lem_17296 (a0 t) (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl))) (fun f t => PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (PolynomialRingsNs1080.deriv_supp_mem_of_mvpoly_poly_lem_2 f.2.1 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 B) t) (((witt_subspace_le_lem_560 B).matrix_linear_le_lem_32 0 4).trans (polynomial_rings_le_lem_248 B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (polynomial_rings_prop_of_has_deriv_lem submoduleAbsDef_18 c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860] at u
  exact ⟨P', Q', ⟨PolynomialRingsNs274.polynomial_rings_eq_lem_1320 u.1 (core_arithmetic_le_lem_5182 (by decide)), fun t r => PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (u.2 t r) (core_arithmetic_le_lem_5182 (by decide))⟩, pj.2 ⟨x0, fun t a =>
    deriv_coeff_eq_zero_of_diff_has_deriv_lem submoduleAbsDef_18 c hG d (fun J k f => gen abs_lt_lem_418 (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1610
