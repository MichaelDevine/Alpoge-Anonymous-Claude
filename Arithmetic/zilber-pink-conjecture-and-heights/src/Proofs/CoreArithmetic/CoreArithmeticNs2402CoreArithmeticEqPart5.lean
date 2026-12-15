import Proofs.CoreArithmetic.CoreArithmeticNs2402MvpolyPolyCoeff
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticEq
import Proofs.CoreArithmetic.XCoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X
abbrev IsCoreArithmeticEqPred814 : Prop := CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e => CoreArithmeticNs1810 p e.H e.μ ⊤
theorem core_arithmetic_eq_lem_25226 (ty : IsIdealExistsPred38) (fb : IsIdealExistsPred2) (artinGaloisDef_1108 : IsIdealExistsPred10) : IsCoreArithmeticEqPred814 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (core_arithmetic_prop_lem_3628 (core_arithmetic_eq_lem_19418 ty fb artinGaloisDef_1108)).mono fun _ ⟨_, h⟩ => h)
theorem abs_lt_lem_186 (W : IsCoreArithmeticEqPred814) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsCoreArithmeticMemPred24 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 linear_recurrence_eq_lem_228 ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.ideal_exists_lem_98 o (matrix_eq_lem_36 W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.core_arithmetic_eq_of_ideal_lem_4 o (matrix_eq_lem_36 W.hp.1 W.hp.2 t.1) (det_eq_lem_190 t.1.1 (core_arithmetic_eq_lem_1586 pr.up β₀)) (matrix_det_deriv_eq_lem_10 m₁ β₀ (computable_le_lem_16 _)) (witt_subspace_eq_of_ideal_lem_12 t₁ β₀ (computable_le_lem_16 _))
    (by rw [← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 f₁ _) (t₂ φ₀).1 (t₂ φ₀) (polynomial_rings_eq_lem_2758 (polynomial_rings_eq_lem_5472 t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.polynomial_rings_prop_lem_878 M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, matrix_linear_eq_lem_7702 b β linear_recurrence_eq_lem_228⟩ ⟨φ₀, l₀, matrix_linear_eq_lem_7702 b₁ β linear_recurrence_eq_lem_228⟩ (mvpoly_poly_coeff_eq_lem_106 u β)
    (wittSubspaceDef_846 (matrix_det_eq_zero_lem_2 pr.polynomialRingsDef_124 ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β linear_recurrence_eq_lem_228) (IsCoreArithmeticEqPred1214 f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, ideal_le_lem_14 t₁, fun k q h => abs_dvd_lem st (mvpolyPolyIdealDef_138 p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (artin_galois_eq_lem_8756 β q ▸ this k q h)⟩)
theorem core_arithmetic_eq_lem_14236 (W : IsCoreArithmeticEqPred814) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred) : IsIdealCoprimeExistsPred6 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up ( (W.core_arithmetic_eq_lem_264 (core_arithmetic_exists_lem_680 witt_subspace_eq_lem_1904)).mono fun {_ _ p _} e ⟨W, _, witt_subspace_eq_lem_1904⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, abelianHeightsDef_16, IsConvexMeasureExistsPred82⟩ diff_matrix_det_eq_lem i u π hi hu hπ => by
  obtain ⟨mvpolyPolyDef_182, iA, -, ad⟩ := witt_subspace_eq_lem_1904 r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j diff_matrix_det_eq_lem
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', matrix_linear_eq_lem_1882⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha'
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha' l₀
  have := pd'.2.2.1
  have E := W.tac_step_4 _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : IsPolynomialRingsEqPred490 _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, mvpolyPolyDef_182 (by omega) (IsConvexMeasureExistsPred82 c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.linear_recurrence_eq_lem_504, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (polynomial_rings_prop_lem_392 k1' i)
    (IsCoreArithmeticEqPred1214 matrix_linear_eq_lem_1882 i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 k1'), Matrix.map_mul, ← mul_assoc]
      exact matrix_linear_le_lem_816 (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (abelianHeightsDef_16 s t h))) (IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.ideal_exists_lem_98 o pd' (i.comp f') z₁ f₁
  have U := det_eq_lem_190 r.core_arithmetic_dvd_lem_44.1.1 (core_arithmetic_eq_lem_1586 (core_arithmetic_eq_lem_4844 (linear_recurrence_eq_lem_872 k1') up linear_recurrence_eq_lem_486) r.ι)
  have mvpoly_poly_eq_lem_1066 : ∀ t ev, r.PolynomialRingsNs1928 d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := IsCoreArithmeticEqPred1214 f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.core_arithmetic_eq_of_ideal_lem_4 o (matrix_eq_lem_36 W.hp.1 W.hp.2 r.core_arithmetic_dvd_lem_44.1) U (matrix_det_deriv_eq_lem_10 m₁ _ (le π _ hπ)) (witt_subspace_eq_of_ideal_lem_12 t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (polynomial_rings_eq_lem_2758 (polynomial_rings_eq_lem_5472 r.core_arithmetic_dvd_lem_44.1 s))
  have s' : ArtinGaloisNs2456 e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, ideal_le_lem_14 t₁, s', fun t ev h => ok.tac_step_34 M c a ha a' ha' N κ _ _ _
    (mvpoly_poly_eq_lem_1066 t ev h ▸ mvpoly_poly_eq_lem_1232 ev (polynomial_rings_prop_of_inj_lem_6 _ Subtype.val_injective (polynomial_rings_eq_lem_5472 r.core_arithmetic_dvd_lem_44.1 s')))⟩)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
