import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs3056ConvexMeasureIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
open PureShimura Matrix PureShimuraBounds.PolynomialRingsNs274 Submodule IntermediateField
open PureShimura.Top (CoreArithmeticNs2402 CoreArithmeticNs228)
open PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056 (coreArithmeticDef_224 T artin_galois_iff_lem_334 artin_galois_le_lem_3274 submodule_eq_zero_lem_10 artin_galois_exists_lem_416 artin_galois_le_lem_1556 matrix_linear_iff_lem_466 artin_galois_eq_lem_7212 matrix_linear_mem_of_mvpoly_poly_lem_134)
variable {F G : Sc} {R : ℕ} {D : PolynomialRingsNs280} {E : CoreArithmeticNs2402} {p : CoreArithmeticNs228 D E}

theorem artin_galois_eq_lem_966 (g : PolynomialRingsNs712 F) (al : p.CoreArithmeticNs186) (s : ArtinGaloisNs818 D R) : WittSubspaceNs628 (F (F R)) (coreArithmeticDef_224 (T p)) := fun x m => by
  obtain ⟨sl, schemesCurvesDef_666⟩ := artin_galois_iff_lem_370.1 s
  have z := (K.CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Fin D.n) (F R) (Set.range fun q : LinearRecurrenceNs94 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (mvpoly_poly_eq_lem_10 D.y₀)) q.2) (abs_lt_lem_418 g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact matrix_eq_lem_2300 g sl (fun i => coeff_ne_zero_lem_18 q.1.toRingHom (coeff_ne_zero_lem_18 Complex.ofRealHom (schemesCurvesDef_666 i))) q.2 k.1)).1
  have U : ∀ y : IsPolynomialRingsEqPred490 D.n ℚ, y ∈ coreArithmeticDef_224 (T p) ↔ ∀ l ∈ Set.range fun q : LinearRecurrenceNs94 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (mvpoly_poly_eq_lem_10 D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (artin_galois_iff_lem_334 al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ coreArithmeticDef_224 (T p) | LinearRecurrenceNs128 (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ coreArithmeticDef_224 (T p) | LinearRecurrenceNs128 (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact polynomial_rings_le_of_abs_lem_8 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (artin_galois_le_lem_1810 g (F R) (k := 1)))) (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 g (abs_lt_lem_418 g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (g : PolynomialRingsNs712 F) (cont_eq_zero_lem : IsTendstoEventuallyPred2 F) (IsMvpolyPolyCoeffEventuallyPred : IsPolynomialRingsEqPred18 F) (s : ArtinGaloisNs818 D R) (al : p.CoreArithmeticNs186) (n0 : 0 < D.n) :
    ArtinGaloisNs708 (F^[5] R) D E CoreArithmeticNs228.CoreArithmeticNs186 := by
  obtain ⟨𝔱, b⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 a2 D ⟨E, p, al⟩
  obtain rfl := artin_galois_le_lem_3274 a2 al b
  have sl := (artin_galois_iff_lem_370.1 s).1
  have t := artin_galois_eq_lem_966 g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : PolynomialRingsNs90 (F^[4] R) E := artin_galois_le_lem_1556 a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).matrix_linear_le_lem_378.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (cont_eq_zero_lem _ _ (artin_galois_le_lem_900 g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (matrix_eq_lem_2300 g (sl.mono (up g R 0 2)) fun i => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => IsMvpolyPolyCoeffEventuallyPred D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (submodule_eq_zero_lem_10 b) (t.mono (up g R 2 4)) sf
    fun a m i => artin_galois_exists_lem_416 a2 m j i
  refine ⟨artin_galois_eq_lem_10188 (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    core_arithmetic_eq_lem_18274 := fun j => ⟨matrix_linear_iff_lem_466 (p.core_arithmetic_eq_lem_18274 j).1 (hP j).2.2, (p.core_arithmetic_eq_lem_18274 j).2.1, (p.core_arithmetic_eq_lem_18274 j).2.2.1, (hP j).2.1 ▸ (p.core_arithmetic_eq_lem_18274 j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, PureShimura.Lie.IsMatrixLinearExistsPred280 (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem IsCoreArithmeticExistsPred526 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : ArtinGaloisNs3068 F G) (cont_eq_zero_lem : IsTendstoEventuallyPred2 F) (IsMvpolyPolyCoeffEventuallyPred : IsPolynomialRingsEqPred18 F) : IsValExistsPred30 G := fun D R s sl => by
  have g := h.1
  have linear_recurrence_eq_lem_500 : ∀ 𝔱, CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱 → ArtinGaloisNs1806 (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨artin_galois_eq_lem_10188 (h.mvpoly_poly_tot_deg_ne_zero_lem R 0) s, b, (artin_galois_le_lem_3274 a2 al b).symm ▸ (artin_galois_eq_lem_966 g al s).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2), (artin_galois_iff_lem_370.1 s).2.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)⟩
  have linear_recurrence_eq_lem_844 := fun E (p : CoreArithmeticNs228 D E) al n0 => (pre (p := p) a2 g cont_eq_zero_lem IsMvpolyPolyCoeffEventuallyPred s al n0).mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 5)
  refine ⟨(matrix_linear_mem_of_mvpoly_poly_lem_134 a2 D sl).imp linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_500, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => linear_recurrence_eq_lem_844 E p al n0, linear_recurrence_eq_lem_844⟩
  have i : PolynomialRingsNs410 (G R) Complex.I := K.P.poly_coeff_eq_zero_lem_24 (s.1.trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, artin_galois_eq_lem_10188 (h.mvpoly_poly_tot_deg_ne_zero_lem R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      artin_galois_eq_lem_7212 (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2610
