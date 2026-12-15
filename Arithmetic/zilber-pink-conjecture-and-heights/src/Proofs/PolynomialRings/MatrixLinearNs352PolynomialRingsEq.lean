import Proofs.ArtinGalois.QMatrixLinearNs942
import Proofs.ArtinGalois.MatrixLinearNs352CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668
import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.MatrixLinearNs352
open PureShimura PureShimura.PolynomialRingsNs280 PureShimuraBounds.U.CoreArithmeticNs16

theorem polynomial_rings_eq_lem_5700 {n r M R k : ℕ} {L : MatrixMatrixSumStruct n} {J J' : Fin n → ℝ} (m : J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) {θ' : Fin r → MatrixLinearNs718 L J' → ℂ} {ζ C c} (a : ArtinGaloisNs80 L J' θ' M R ζ)
    (b : ConvexMeasureNs48 L J' θ' M ζ C k) (d : IsSubmoduleAbsExistsPred L J' θ' M c) : ∃ θ : Fin r → MatrixLinearNs718 L J → ℂ, ArtinGaloisNs80 L J θ M R ζ ∧ ConvexMeasureNs48 L J θ M ζ C k ∧ IsSubmoduleAbsExistsPred L J θ M c := by
  have h := artin_galois_mem_lem_216 L m
  have h' := artin_galois_eq_lem_982 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) (core_arithmetic_eq_of_matrix_lem_476 L J) θ M R ζ ∧
      artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (matrixLinearDef_510 L J) θ = artinGaloisDef_870 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J') (matrixLinearDef_510 L J') θ' := by
    rw [← h, ← h', ← artin_galois_eq_lem_1026 h]
    exact ⟨θ', (artin_galois_iff_lem_412 L).1 a, rfl⟩
  refine ⟨θ, (artin_galois_iff_lem_412 L).2 p, ?_⟩
  unfold ConvexMeasureNs48 FewOptimal IsMvpolyPolyCoeffExistsPred22 IsSubmoduleAbsExistsPred IsMvpolyPolyAbsExistsPred52 at *
  rw [show cone_2 L J θ = cone_2 L J' θ' from q, ← h, ← artin_galois_eq_lem_1026 h, ← artin_galois_eq_lem_8240 h h', ← artin_galois_eq_lem_4770 h h', ← artin_galois_eq_lem_5036 h h',
    ← artin_galois_eq_lem_7182 h, ← artin_galois_eq_lem_9218 h]
  exact ⟨b, d⟩
theorem matrix_linear_eq_lem_6312 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ ackermannBound s := by
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (F (s + 65536)) := b.trans (PureShimuraBounds.J.core_arithmetic_le_lem_8 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds.J.IsPolynomialRingsEqPred900 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (mvpoly_poly_eq_lem_1986.trans (PureShimuraBounds.J.core_arithmetic_le_lem_8 g _))).trans ((k ((h _ mvpoly_poly_eq_lem_1986).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds.J.polynomial_rings_eq_lem_24 20 (by omega)))
theorem polynomial_rings_eq_lem_382 : Q.IsMatrixLinearEqPred862 := fun sp fr cm F ok artin_galois_le_lem_818 eq => by
  intro n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have r := PureShimuraBounds.J.core_arithmetic_le_lem_8 g
  have matrix_linear_exists_lem_1100 : ∀ {x}, s ≤ x → ConvexMeasurePermNs L x := fun o => ⟨matrix_linear_le_lem_2338.1.trans o, fun a j k => (matrix_linear_le_lem_2338.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D (F (s + 65536)) := ⟨b.trans (r _), matrix_linear_exists_lem_1100 (le_self_add.trans (r _)), core_arithmetic_eq_lem_9840⟩
  have l : ConvexMeasureSitesNs M (F (s + 65536)) := ⟨M0, LinearRecurrenceNs110, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  obtain ⟨a, a1, q, θ, ζ, z, mvpolyPolyDef_182, t, submoduleDef_248⟩ := artin_galois_le_lem_818 D _ M _ sd (core_arithmetic_le_lem_4224 D) l
  have k := abs_ne_zero_lem_140 g ok.matrixLinearDef_1292.2 s
  have k' := artin_galois_le_lem_36 (ackermannBound s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := polynomial_rings_eq_lem_5700 mvpolyPolyDef_950 (mvpoly_poly_eq_lem_754 (b := ackermannBound s) mvpolyPolyDef_182 (by omega)) (fin sp fr M0 LinearRecurrenceNs110 z mvpolyPolyDef_182 t (ok.matrix_linear_eq_lem_14106 D _ M _ sd (core_arithmetic_le_lem_4224 D) l)
    (ok.artinGaloisDef_132 D _ M _ sd (core_arithmetic_le_lem_4224 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _)) (k.trans k') (by omega))
    (c := fun ω => ackermannBound (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := submoduleDef_248 _ T (b'.trans (g.mono o)) (eq D _ M _ (MatrixLinearNs1292.artin_galois_eq_lem_10188 o sd) (core_arithmetic_le_lem_4224 D) ⟨M0, LinearRecurrenceNs110, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (matrix_linear_eq_lem_6312 g ok.matrixLinearDef_1292.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, MatrixLinearNs466 _ P → MatrixLinearNs466 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds.F.MatrixLinearNs352
