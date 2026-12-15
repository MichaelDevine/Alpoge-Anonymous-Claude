import Proofs.ArtinGalois.UDetEq278

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open NumberField PureShimura.H.PolynomialRingsNs2178 Classical

theorem matrix_linear_eq_lem_14106 (mono : IsArtinGaloisExistsPred304) {κ : Type} [Fintype κ] (G : MatrixLinearNs556 κ) : ∃ (Ψ : Finset G.K) (N e : ℕ) (h : MvPolynomial κ ℤ), 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ insert 0 Ψ, ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 G.x) ∧ (∀ o, G.M * G.ξ o ∈ insert 0 Ψ) ∧ (∀ a, ∃ t : Fin G.n → G.K, CoreArithmeticNs786 Ψ N e a t) ∧ aeval G.ξ h ≠ 0 ∧
    ∀ pt : mvpolyPolyDef_588 G.x →+* ℂ, aeval (fun o => val pt (G.ξ o)) h ≠ 0 → ∀ ψ ∈ Ψ, val pt ψ ≠ 0 := by
  obtain ⟨Ψ, N, e, sub, MatrixLinearNs996, e0, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) G.bas.1 fun φ h => by
    obtain ⟨a, h⟩ := Finset.mem_erase.1 h
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨a, G.int o⟩
  obtain ⟨F, artinGaloisDef_144, hF⟩ := PolynomialRingsNs856.polynomial_rings_exists_lem_412 Ψ fun ψ h => (hΨ ψ h).2
  obtain ⟨h, artin_galois_eq_lem_8148⟩ := tensor_liouville_mem_lem_40 (mvpolyPolyDef_146 G.ξ).range G.matrix_linear_eq_of_mvpoly_poly_lem_274 (f := F) le_rfl
  replace artin_galois_eq_lem_8148 : aeval G.ξ h = G.M ^ F.totalDegree * mvpolyPolyDef_146 G.x F := artin_galois_eq_lem_8148
  refine ⟨Ψ, N, e, h, MatrixLinearNs996, e0, Finset.forall_mem_insert _ _ _ |>.2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2⟩, fun o => Finset.mem_insert.2
    (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2 ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩)), tow,
    artin_galois_eq_lem_8148 ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')) ((map_ne_zero_iff _ (inj_eq_lem_172 G.bas.1)).2 artinGaloisDef_144), fun pt a ψ b c => a ?_⟩
  rw [← mvpoly_poly_mem_lem_304 pt G.artin_galois_le_lem_2152, artin_galois_eq_lem_8148, ← div_mul_cancel₀ (mvpolyPolyDef_146 G.x F) (hΨ ψ b).1, ← mul_assoc,
    artin_galois_mem_lem_24 pt (mul_mem (pow_mem (natCast_mem _ _) _) (artin_galois_mem_lem_1018 (hF ψ b))) (artin_galois_mem_lem_1018 (hΨ ψ b).2), c, mul_zero]

theorem matrix_linear_le_lem_1930 : IsMatrixLinearEqPred1704 := by
  intro core_arithmetic_eq_lem_22208 eqn mono loc hB hH D C ζ z m₀ matrix_linear_le_lem_378
  choose Ψ N e h MatrixLinearNs996 e0 hΨ artin_galois_le_lem_2234 tow h0 nz using matrix_linear_eq_lem_14106 mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen polynomial_rings_iff_lem_290 using fun c₀ => matrix_linear_eq_zero_lem_982 core_arithmetic_eq_lem_22208 z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (linear_recurrence_le_lem (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → MatrixLinearNs2764 C (linear_recurrence_le_lem (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × MatrixLinearNs556 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ MatrixLinearNs2764 C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (linear_recurrence_le_lem (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun core_arithmetic_ne_zero_lem_70 c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (MatrixLinearNs1768 (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => core_arithmetic_eq_lem_18438 (m := m) (m₀ := m₀) loc hB hH z matrix_linear_le_lem_378 i.1.2 (MatrixLinearNs996 _) (e0 _) (hΨ _) (artin_galois_le_lem_2234 _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)).mul (((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const (C.r 3 + 1)).mul .polynomial_rings_eq_lem_6).pow c)
  refine ⟨m, d + c, fun y k η U N₀ P v 𝒬 core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr BinaryPolynomial hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomial).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have val_fld_3528 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (CoreArithmeticNs96.card_prop_lem_14 (W := ConvexMeasureGenNs C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, linear_recurrence_le_lem (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, linear_recurrence_le_lem (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, schemes_curves_prop_lem_1272, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := schemes_curves_prop_lem_1272.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, a1, a2, pt, a3⟩ := polynomial_rings_iff_lem_290 c₀ _ ⟨y, core_arithmetic_prop_lem_2620.1, (g p b).1, rfl⟩
    have o : MatrixLinearNs2764 C fun c => G.j (G.ξ (some c)) := (off c₀ y core_arithmetic_prop_lem_2620.1 (g p b).1).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, artin_galois_eq_zero_lem_6]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η U N₀ v _ s pt core_arithmetic_prop_lem_2620 hs matrix_det_le_of_cont_lem hpr (BinaryPolynomial.trans PP) (hk.trans PP) (g p b).1 a3
      (nz G pt (by rwa [funext a3])) fun p b => (g p b).2).mono (fun _ h => h.mono val_fld_3528 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg val_fld_3528 P0.le]

end PureShimura.H.U
