import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.ArtinGaloisNs188MatrixEq1402
import Proofs.PolynomialRings.PolynomialRingsNs226MvpolyPolyExists
import Proofs.ArtinGalois.ProjectiveVarietiesSuppCoeffEq
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.MatrixLinearNs1486

theorem PolynomialRingsNs2342.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → CombinatoricsGraphNs8 N K} (l : c ≤ c') (l' : H ≤ H') :
    FinrankCoeffTotDegStruct n c H G → FinrankCoeffTotDegStruct n c' H' G := fun ⟨L, R, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => ArtinGaloisNs1378.mvpolyPolyDef_182 l' (h α)⟩

theorem PolynomialRingsNs2342.absMeasurableDef {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → CombinatoricsGraphNs8 N A) (P) : mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) P = f (mvpolyPolyCoeffDef_14 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [mvpolyPolyCoeffDef_14, complexAnalyticDef_134, coeff_map] : mvpolyPolyCoeffDef_14 (complexAnalyticDef_134 f G) = f.comp (mvpolyPolyCoeffDef_14 G)) P

theorem polynomial_rings_eq_lem_5758 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsPolynomialRingsExistsPred294 → IsMvpolyPolyFinrankExistsPred22 → IsAbelianHeightsExistsPred240 → IsMvpolyPolyExistsPred118 → IsMvpolyPolyExistsPred310 → IsDiscrFinrankAbsExistsPred26 := by
  intro o complexAnalyticDef_42 fb mvpolyPolyDef_720 convexMeasureDef_662 gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, artin_galois_eq_of_matrix_lem⟩ := PolynomialRingsNs226.convex_measure_eq_lem (Fin N) (Fin q) d
  obtain ⟨e⟩ := complexAnalyticDef_42 N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have tac_step_4 : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), IsPolynomialRingsExistsPred106 (N - (n + 1)) O (convex_measure_eq_lem_120 G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (mvpolyPolyCoeffDef_14 G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (convex_measure_eq_lem_120 G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [convex_measure_eq_lem_120, complexAnalyticDef_134, coeff_map]; rfl) (exists_congr fun l => by rw [convex_measure_eq_lem_120, PolynomialRingsNs2342.absMeasurableDef]; rfl)
  obtain ⟨c, hc⟩ := o.ideal_prime_exists_lem_2 ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y) →
    (E.MatrixLinearNs2764 M fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O (convex_measure_eq_lem_120 G y)) → FinrankCoeffTotDegStruct n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (convex_measure_eq_lem_120 G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact PolynomialRingsNs2342.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases polynomialRingsDef_452 : IsAbelianHeightsExistsPred108 n d (convex_measure_eq_lem_120 G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) polynomialRingsDef_452⟩
    obtain ⟨fa, R, _, _, x, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := polynomialRingsDef_452
    obtain ⟨pt, -, -, up⟩ := convexMeasureDef_662 N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, h_eq_hyp_8246, polynomial_rings_prop_lem_664, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 matrix_det_prod_eq_lem_42
    obtain ⟨u₀, w, u0, hw⟩ := ArtinGaloisNs188.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', core_arithmetic_eq_lem_20322, h1⟩ := mvpolyPolyDef_720 K ι e.t p m y (fun l => mvpolyPolyCoeffDef_14 G (e.φ l)) τ π top ind h_eq_hyp_8246 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O (convex_measure_eq_lem_120 G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (mvpolyPolyCoeffDef_14 G (e.φ l))) = 1 :=
        and_congr_right fun h => (tac_step_4 K O y).trans (and_iff_right fun _ _ => convex_measure_mem_lem_12 v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j coreArithmeticDef_2204 matrix_det_prod_eq_lem_42).1 (matrix_det_prod_eq_lem_42.2.2.trans g2) polynomial_rings_prop_lem_664
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_eq_hyp_7434, h3⟩ := abelian_heights_le_lem_14 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 core_arithmetic_eq_lem_20322) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, sqrtNormIntegralDef⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine PolynomialRingsNs2342.up h_eq_hyp_7434 sqrtNormIntegralDef (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => ArtinGaloisNs1378.mvpolyPolyDef_182 (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((tac_step_4 F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.val_fld_6696 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem K G' p.1.1
  exact hc K y hr M M0 p go

end ProjectiveVarieties.B
