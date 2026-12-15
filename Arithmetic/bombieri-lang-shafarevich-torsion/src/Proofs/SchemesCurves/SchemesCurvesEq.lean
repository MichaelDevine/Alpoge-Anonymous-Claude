import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.SchemesCurvesNs128CoreArithmeticExists
import Proofs.SchemesCurves.SchemesCurvesNs128MvpolyPolyCoeff
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix CanonicalHeights.P.SchemesCurvesNs128 in
open CoreArithmeticNs1650.CoreArithmeticNs2796 (CoreArithmeticNs2664 val_lt_lem_128) in
theorem CanonicalHeights.P.schemes_curves_eq_lem_420 (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) (core_arithmetic_eq_lem_3584 : CanonicalHeights.IsMatrixDetExistsPred54) : CanonicalHeights.IsAbelianHeightsExistsPred80 := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (mvpolyPolySuppDef_10 K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := CoreArithmeticNs1650.CoreArithmeticNs2796.artin_galois_not_lem_34 (g := A.dim) (IsIntegralExistsPred A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : CoreArithmeticNs2664 (IsIntegralExistsPred A) e → Fin m → Prop := fun P j => ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.U j
  let val : CoreArithmeticNs2664 (IsIntegralExistsPred A) e → Fin m → Fin m → ℂ := fun P j i => SchemesCurvesNs36.ev P.artinGaloisDef_16 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => polynomial_rings_iff_lem_290 P.artinGaloisDef_16 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (SchemesCurvesNs36.ev P.artinGaloisDef_16 (c.U j)) (c.self j)).trans (matrix_linear_prop_of_mvpoly_poly_lem_276 P.artinGaloisDef_16 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => polynomial_rings_eq_of_mvpoly_poly_lem_288 P.artinGaloisDef_16 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, hΛ, lt, pr, matrix_linear_eq_zero_of_norm_lem_2, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ :=
    tor core_arithmetic_eq_lem_3584 u (SchemesCurvesNs36.schemes_curves_eq_lem_1756 K (IsIntegralExistsPred A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.artin_galois_prop_lem_1672 (c.U j) (c.s j i)
  let ι : CoreArithmeticNs1034 A →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) e := SchemesCurvesNs36.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl
  obtain ⟨G, hG⟩ := core_arithmetic_eq_lem_7616 u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨linear_recurrence_eq_lem_486, n, n0, linear_recurrence_eq_lem_500⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, t1, t2, fun z P h => ?_, matrix_linear_le_lem_2088, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := artin_galois_eq_of_matrix_lem dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact SchemesCurvesNs36.inj_prop_lem_106 (IsIntegralExistsPred A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := finrank_exists_of_card_abs_lem (u (N *ᵥ z)) fun σ k => CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_lem_3554 k (matrix_linear_mem_lem_902 u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := mvpoly_poly_coeff_mem_lem (IsIntegralExistsPred A) e rfl P (U := c.U i) p
    have h5 := matrix_linear_lt_lem_352 z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := matrix_linear_lt_lem_352 z i p
    obtain ⟨P, hP⟩ := finrank_exists_of_card_abs_lem (u (N *ᵥ z)) fun σ k => by
      have q : mem (val_lt_lem_128 (IsIntegralExistsPred A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, SchemesCurvesNs36.ev (val_lt_lem_128 (IsIntegralExistsPred A) (fun z _ => k z) (u (N *ᵥ z))).artinGaloisDef_16 (c.U i) s =
          (σ : ℂ →+* ℂ) (SchemesCurvesNs36.ev (u (N *ᵥ z)).artinGaloisDef_16 (c.U i) s) := mvpoly_poly_coeff_mem_lem (IsIntegralExistsPred A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (polynomial_rings_exists_lem e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
