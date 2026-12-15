import Proofs.CoreArithmetic.XCoreArithmeticMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.XCoreArithmeticEqPart13
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N N' d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N}
  {P P' Q Q' : ArtinGaloisNs1088 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : CoreArithmeticNs1920 e.s.N A}
theorem core_arithmetic_eq_lem_12020 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) ArtinGaloisNs1148 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (k.core_arithmetic_eq_lem_264 ((core_arithmetic_exists_lem_334 aut).core_arithmetic_eq_lem_264 (core_arithmetic_exists_lem_334 MatrixLinearNs1452.core_arithmetic_eq_lem_24160))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := linear_recurrence_exists_lem_90 (e := e) κ.coeff_nat_deg_sum_iff_lem l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).IsCoreArithmeticEqPred2
  have w := u _ o
  have w' := u ℂ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l j fun _ => trivial)
  rw [(v _ ⊤ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  have q : ∀ {δ : CoreArithmeticNs1920 e.s.N ℤ} {k k₀ : CoreArithmeticNs1920 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, combinatorics_graph_mem_lem_60 j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (combinatorics_graph_mem_lem_60 j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact matrix_eq_lem_2352 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
variable (core_arithmetic_eq_lem_15832 : IdealStruct8 e)
include core_arithmetic_eq_lem_15832
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_1452 (κ : WittSubspaceNs754 e) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticExistsPred36 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (s : 𝔞.AbelianHeightsNs16 P Q) {g} (u : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AbelianHeightsNs16 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) := by
  have w : ∀ h G, e.CoreArithmeticNs2910 ⊤ 𝔞.b h G → e.CoreArithmeticNs2910 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (core_arithmetic_eq_lem_15016 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, MatrixLinearNs718 P h 𝔞.b → MatrixLinearNs718 (P.matrix_linear_exists_lem g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (core_arithmetic_eq_lem_1400.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (core_arithmetic_eq_lem_15016 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, z, k, z', k', artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', schemes_curves_eq_lem_3746 t g, schemes_curves_eq_lem_3746 t' g, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, z, k, z', k', artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, ⟨T.1, core_arithmetic_eq_lem_9418 T.2 g⟩,
    ⟨T'.1, (core_arithmetic_eq_lem_15016 κ u N).symm ▸ core_arithmetic_eq_lem_9418 T'.2 g⟩, l⟩
end PureShimura.CoreArithmeticNs1734.X
