import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.ArtinGalois.ArtinGaloisNs1664ArtinGaloisExists
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.PolynomialRings.MatrixLinearNs1644MatrixLinearLe
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.PolynomialRingsNs758
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial PureShimuraBounds.MatrixLinearNs1644
open TensorLiouvilleNs194 (ArtinGaloisNs2926)
open K (CoreArithmeticNs1070 CoreArithmeticNs2824 coreArithmeticDef_2880 polynomial_rings_mem_lem_620 absDef)

theorem core_arithmetic_eq_lem_13414 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (polyIdealPrimeDef : K.CardStruct106) (fl : K.IsPolyDiscrFinrankExistsPred2) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) : IsArtinGaloisExistsPred424 := fun b B => by
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := fl _ {z | PolynomialRingsNs410 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 14) z} ((coreArithmeticDef_2880 B).abs_lt_lem_418 14) fun _ h => h
  refine ⟨ζ, fun D Γ le w ι _ Z r e linear_recurrence_eq_lem_476 l ⟨polynomial_rings_iff_lem_218, sep, ⟨S, s1, s2⟩, supp_coeff_eq_lem_16⟩ reg => ?_⟩
  have combinatoricsGraphDef_88 := fun G : MvPolynomial (Fin r) ℂ => combinatoricsGraphDef_88 (c := (coreArithmeticDef_2880 B).convex_measure_le_lem_54 15) (G := G) norm_le_lem_130 a3 (absDef (coreArithmeticDef_2880 B) _ 20) (absDef (coreArithmeticDef_2880 B) _ 20)
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (Fintype.card ι) 0 := ⟨((Fintype.card_congr e).symm.trans (Fintype.card_fin r)).trans_le (le_of_add_le_right l)⟩
  have d' : IsArtinGaloisEqPred1512 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 5) fun p : Unit × (ι → ℂ) => p.2 ∈ ArtinGaloisNs2926 D.X Z :=
    (((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) supp_coeff_eq_lem_16).comp (Unit × (ι → ℂ)) (·.2) _).up (by decide)).h
  have I : vanishingIdeal ℂ (ArtinGaloisNs2926 D.X Z) = Ideal.span {f ∈ vanishingIdeal ℂ (ArtinGaloisNs2926 D.X Z) | PolynomialRingsNs8 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 14) f} :=
    ((polyIdealPrimeDef Unit ι _ _ () ((coreArithmeticDef_2880 B).abs_lt_lem_418 5) (absDef (coreArithmeticDef_2880 B) _ 5) (absDef (coreArithmeticDef_2880 B) _ 5) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  obtain ⟨d, d0, derivDef_58, up, deriv_norm_integral_le_lem_2⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  choose θ f1 f2 using fun s => deriv_norm_integral_le_lem_2 _ _ (polynomial_rings_iff_lem_218 (e s)).1 (polynomial_rings_iff_lem_218 (e s)).2.1 (polynomial_rings_iff_lem_218 (e s)).2.2
  have res : ∀ y (t : ℂ), (t • Z y ∘ e) ∘ e.symm = t • Z y := fun y t => funext fun i => congrArg (t * Z y ·) (e.apply_symm_apply i)
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero w (d0 y F h)
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → (θ · F) = (d F ^ w)⁻¹ • Z y ∘ e := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ cone_2 D.L D.y₀ θ W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Z y ∘ e := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (polynomial_rings_lt_lem_158 y F h)), by rw [mul_smul, ← linear_recurrence_eq_lem_228 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (derivDef_58 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (polynomial_rings_lt_lem_158 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 y F h)]; rfl⟩⟩
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p ∈ S, (t • Z y ∘ e) (e.symm p) ≠ 0 := fun y u t t0 => (s1 y u).imp fun p h =>
    ⟨h.1, (congrFun (res y t) p).trans_ne (mul_ne_zero t0 h.2)⟩
  choose H h1 h2 using fun s => combinatoricsGraphDef_88 (X s) (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 ((coreArithmeticDef_2880 B).abs_lt_lem_418 14)) s)
  have matrixLinearDef_486 := PolynomialRingsNs274.matrix_linear_le_lem_576 20 b
  refine ⟨θ, ⟨(le_of_add_le_right l).trans matrixLinearDef_486, ⟨w, linear_recurrence_eq_lem_476, (le_of_add_le_left l).trans matrixLinearDef_486, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, artin_galois_eq_zero_lem_728 (PolynomialRingsNs274.polynomial_rings_le_lem_1476 a1 ((coreArithmeticDef_2880 B).up (i := 15) (j := 20))),
    {H | MatrixLinearNs466 (A 20 b) H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ (t • Z y ∘ e)) H = 0}, (H ∘ e.symm) '' S, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun y u => Set.ext fun x => (cn _ x).trans
      ⟨fun ⟨y, a, _, k⟩ => ⟨y, a, k⟩, fun ⟨y, a, k⟩ => ⟨y, a, a.symm ▸ u, k⟩⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨i, P, Q, p, q, n, h⟩ := reg j φ ((mvpolyPolyIdealDef_138 D _ le).1 ⟨_, a⟩) a.2.1 y u
    refine ⟨i, rename e.symm P, rename e.symm Q, p.rename_isHomogeneous, q.rename_isHomogeneous, ?_, fun J F hF => ?_⟩
    · rw [eval_rename, res, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q]
      exact mul_ne_zero (pow_ne_zero _ t0) n
    have v := polynomial_rings_lt_lem_158 J F hF
    rw [linear_recurrence_eq_lem_228 J F hF, eval_rename, eval_rename, res, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q, ← h J hF.1, ← c J F hF, pow_mul, pow_add, inv_pow _ j]
    generalize d F ^ w = z at v ⊢
    field_simp
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, -, n⟩ := nz y u t t0
    exact n (congrFun e0 _).symm
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    exact sep J a J' a' ⟨t, t0, (one_smul ℂ _).symm.trans ((res J' 1).symm.trans ((congrArg (· ∘ e.symm) e1).trans (res J t)))⟩
  · rintro _ (h | ⟨i, -, rfl⟩)
    exacts [h.1, h1 _]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, n.1, rfl⟩, (h2 _ _).not.2 ((eval_X _).trans_ne n.2)⟩⟩
  · rintro ⟨h, _, ⟨p, m, rfl⟩, n⟩
    have g : vanishingIdeal ℂ (ArtinGaloisNs2926 D.X Z) ≤ RingHom.ker (eval (x ∘ e.symm)) := I.trans_le (Ideal.span_le.2 fun f v =>
      let ⟨H, s, k⟩ := combinatoricsGraphDef_88 _ (PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 e.symm.injective v.2)
      (eval_rename _ _ _).symm.trans ((k x).1 (h H ⟨s, fun y u t t0 => (k _).2 (by
        rw [eval_rename, res]; exact v.1 _ ⟨y, u, t, t0, rfl⟩)⟩)))
    obtain ⟨y, u, t, t0, k⟩ := s2 (x ∘ e.symm) ⟨p, m, (eval_X (f := x) (e.symm p)).symm.trans_ne ((h2 (e.symm p) x).not.1 n)⟩ fun i P q z => g (by
      rintro _ ⟨y, u, t, -, rfl⟩
      exact (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q t _).trans (mul_eq_zero_of_right _ (z y u)))
    exact ⟨y, u, u, t, t0, funext fun s => (congrArg x (e.symm_apply_apply s)).symm.trans (congrFun k (e s))⟩

theorem core_arithmetic_prop_lem_2 : PolynomialRingsNs1500 := by
  classical
  rintro n L J r θ Λ R ζ Γ V ⟨-, ⟨k, linear_recurrence_eq_lem_476, -, -, h⟩, -⟩ le ⟨T, t, e⟩
  obtain ⟨𝒢, g⟩ : (vanishingIdeal ℂ (cone_2 L J θ V)).FG := IsNoetherian.noetherian _
  obtain ⟨d, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := TensorLiouvilleNs194.ArtinGaloisNs1664.artin_galois_exists_lem_134 (insert ζ (𝒢.biUnion coeffs))
  refine ⟨𝒢.sup totalDegree, d, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 _ (Finset.mem_insert_self _ _), 𝒢, fun G m =>
    ⟨Nat.cast_le.2 (Finset.le_sup (f := totalDegree) m), fun ν => ?_⟩, Set.ext fun y => ⟨fun w => ⟨(e.subset w).1, ?_⟩,
      fun w => e.superset ⟨w.1, fun f m B u => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact linear_recurrence_eq_lem_500 _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩))
  · rintro G m x ⟨_, rfl, v⟩
    exact g.le (Ideal.subset_span m) x ⟨_, w, v⟩
  obtain ⟨j, a⟩ := t f m
  obtain ⟨C, c⟩ := a.bdd
  have x : (θ · B) = fun i => 1 * θ i B := funext fun _ => (one_mul _).symm
  obtain ⟨i, P, Q, p, -, z, q⟩ := h j (f ^ k) ⟨a.holo.pow k, fun J B u g d => by
      rw [pow_mul']; exact (mul_pow _ _ _).symm.trans (congrArg (· ^ k) (a.wt J B u g d)), fun γ v J B u => congrArg (· ^ k) (a.inv γ (le v) J B u),
    C ^ k, fun J B u => by
      rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (c J B u) k⟩ (θ · B) ⟨y, w.1, B, u, 1, one_ne_zero, x⟩
  have : P ∈ RingHom.ker (eval (θ · B)) := (g.ge.trans (Ideal.span_le.2 fun G m => w.2 G m _ ⟨y, rfl, B, u, 1, one_ne_zero, x⟩)) (by
    rintro _ ⟨y', v, B', u', s, -, rfl⟩
    refine (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p s (θ · B')).trans (mul_eq_zero_of_right _ ?_)
    rw [← q y' B' u', Pi.pow_apply, (e.subset v).2 f m B' u', zero_pow linear_recurrence_eq_lem_476.ne', zero_mul])
  exact pow_eq_zero_iff linear_recurrence_eq_lem_476.ne' |>.1 ((mul_eq_zero.1 ((q y B u).trans this)).resolve_right z)
end PureShimuraBounds.PolynomialRingsNs2102.PolynomialRingsNs758
