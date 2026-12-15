import Proofs.SchemesCurves.MatrixLinearNs2568SumEq12

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open Subring (inclusion closure)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : CoreArithmeticNs226 p} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l}
open IsLocalRing
variable (A : W.SchemesCurvesNs726 H N) (P : W.PolynomialRingsNs172 N v)
include A P
theorem lin_indep_exists_lem [Fact p.Prime] (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (cmp : IsMatrixLinearEqPred1446) (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (abs_exists_lem_488 : SchemesCurvesStruct180) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) {𝒢} (G : W.IsArtinGaloisExistsPred202 N 𝒢) (L : ConvexMeasureNs412 M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.ArtinGaloisNs2300 v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) → ∃ a x, (δ a).ArtinGaloisNs1958 x y := by
  obtain ⟨S, r, le, -⟩ := core_arithmetic_eq_of_matrix_lem_476 D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := polynomial_rings_eq_lem_1544 schemes_curves_eq_lem_1186 cmp schemes_curves_exists_lem_148 abs_exists_lem_488 polynomial_rings_iff_lem_290 (A.measurableDef_2 j).1 r.measurableDef_2 P.pr.1 v (fun _ _ φ => ∃ g, MatrixLinearNs2048.MatrixLinearNs62 (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, core_arithmetic_exists_lem_2 h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.measurableDef_2.1, ⟨g, h.measurableDef_2.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.ArtinGaloisNs1088 y ((polynomialRingsDef_562 v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans schemes_curves_le_lem_326) (inf_le_right.trans (schemes_curves_le_lem_360 A.schemes_curves_le_lem_56)))
  have polynomial_rings_eq_lem_1228 : W.S j ⊔ IsAbelianHeightsLePred24 W.F v.V.toSubring ≤ W.MatrixLinearNs1510 y v.V.toSubring := sup_le (fun a m => (schemes_curves_iff_lem_132 h.convex_measure_mem_lem_12).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (abelian_heights_le_lem_778 fun c m => (schemes_curves_iff_lem_132 h.convex_measure_mem_lem_12).2 ⟨_, m, A.polynomial_rings_iff_lem_382 h.convex_measure_mem_lem_12 c⟩)
  obtain ⟨ε', t⟩ := schemes_curves_le_lem_30 (S := S) v fun a m =>
    have e := matrix_linear_eq_lem_6814 h.convex_measure_mem_lem_12 ⟨a, A.val_le_lem_98 h.convex_measure_mem_lem_12 h.le (schemes_curves_le_lem_360 (sup_le_sup_left (schemes_curves_le_lem_304 le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (schemes_curves_iff_lem_132 h.convex_measure_mem_lem_12).1 (polynomial_rings_eq_lem_1228 n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem coreArithmeticDef_18 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (cmp : IsMatrixLinearEqPred1446) (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) (push : IsDerivBijExistsPred2) (abs_exists_lem_488 : SchemesCurvesStruct180) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (pt : ArtinGaloisNs26) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) : IsCoprimeExistsPred8 := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => schemes_curves_eq_lem_518 A P, fun M j S h ε y R _ φ g x c t measurableDef_2 is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((schemes_curves_iff_lem_66 A schemes_curves_eq_lem_1186 φ).2 measurableDef_2) p _ _ _ φ _ _ x ε P.pr.1 h.measurableDef_2 inferInstance (poly_ideal_prime_mem_lem_2 v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ core_arithmetic_exists_lem_2 is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using lin_indep_exists_lem A P schemes_curves_eq_lem_1186 cmp schemes_curves_exists_lem_148 abs_exists_lem_488 polynomial_rings_iff_lem_290 core_arithmetic_eq_of_matrix_lem_476 G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := schemes_curves_eq_lem_518 A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).ArtinGaloisNs1958 x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ measurableDef_2 e1 e2 using fun a => val_exists_lem A schemes_curves_eq_lem_1186 (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (polynomial_rings_iff_lem_290 _ _ _ φ measurableDef_2).2 (((maximalIdeal v.V).comap (matrix_linear_eventually_lem_148 A v.V)).map (polynomialRingsDef_1050 A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := zmodZmodDef A P schemes_curves_eq_lem_1186 abs_exists_lem_488 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, ideal_exists_lem_60 t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end PureShimura.PolynomialRingsNs526.MatrixLinearNs2568
