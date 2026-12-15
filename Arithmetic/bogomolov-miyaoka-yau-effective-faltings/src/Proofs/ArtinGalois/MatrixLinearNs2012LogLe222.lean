import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.ArtinGaloisNs1182ArtinGaloisMem
import Proofs.SchemesCurves.SchemesCurvesNs522StatementTypeBridge

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522 ArtinGaloisNs1182

namespace ArtinGaloisNs2316

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem log_le_lem_222 (d : Derivation K L L) (P : CoreArithmeticNs226 K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.artin_galois_ne_zero_lem_570
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.nat_deg_exists_lem v, P.nat_deg_exists_lem v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.sum_eq_zero_lem_206 v0, ← exp_zsmul]
    simp
  have polynomial_rings_lt_lem_158 : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (abs_le_lem_1042 P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (artin_galois_ne_zero_lem_778 P).le).trans (schemes_curves_le_lem_428 d P hw.le)

theorem core_arithmetic_le_lem_104 {d : Derivation K L L} (hd : d ≠ 0) (P : CoreArithmeticNs226 K L) {κ a : L} (linear_recurrence_eq_lem_476 : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.nat_deg_exists_lem τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have mvpolyPolyDef_862 : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (schemes_curves_le_lem_428 d P hf)) ((q _ _).2 (h₁ _ (artin_galois_ne_zero_lem_778 P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 linear_recurrence_eq_lem_476).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, mvpolyPolyDef_862]
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun c v => (log_le_lem_222 d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (schemes_curves_le_lem_428 d P core_arithmetic_eq_lem_15176)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.artin_galois_ne_zero_lem_570.1, P.sum_eq_zero_lem_206 (div_ne_zero_iff.1 linear_recurrence_eq_lem_476).2, exp_le_exp, neg_le_neg_iff]
    exact (P.val_lt_lem_2 (div_ne_zero_iff.1 linear_recurrence_eq_lem_476).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (schemes_curves_ne_zero_lem_194 hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.MatrixLinearNs30 E m) :
    Nonempty (P.MatrixLinearNs30 K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := matrix_linear_eq_lem_478 (E' := K) σ.C
  exact ⟨schemesCurvesDef_708 σ e hp he⟩

end ArtinGaloisNs2316
open ArtinGaloisNs2316

theorem matrix_linear_exists_lem_434 (h : WittSubspaceStruct262) : MatrixLinearNs2012.MatrixLinearNs708 := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.degree_2 ∧ Nonempty (P.MatrixLinearNs30 K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(coreArithmeticDef_1770 F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : CoreArithmeticNs2252 K C.field := ⟨(core_arithmetic_eq_lem_13762.val_fld_5968 K C).1⟩
  obtain ⟨t, i, hi, IsConvexMeasureExistsPred82, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.val_fld_4738 Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := CoreArithmeticNs1900.matrixLinearDef_750 C
  have off : x.polynomial_rings_prop_lem_22 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).polynomial_rings_prop_lem_22 ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.val_fld_6218 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (IsConvexMeasureExistsPred82 ▸ e))
  obtain ⟨π, πi, hπ⟩ := polynomial_rings_eq_lem_5426 C
  obtain ⟨ι, h1, h2, h3⟩ := core_arithmetic_eq_lem_1570.val_fld_248 F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.val_fld_4098 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : CoreArithmeticNs226 K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (ArtinGaloisNs3082 core_arithmetic_eq_lem_13762 _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v core_arithmetic_eq_lem_15176 => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [finrank_mem_lem_8 h.closure (IsCombinatoricsGraphIffPred16 K C).2.2.1, ((core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_21906 F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((core_arithmetic_eq_lem_1570.polynomial_rings_le_lem_78 K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := core_arithmetic_eq_lem_13762.val_fld_5968 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, abs_le_lem_1042 Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.val_fld_2266 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((core_arithmetic_le_lem_104 hd Q s.1 m₁ h₁ h₂).1 v core_arithmetic_eq_lem_15176))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.val_fld_2266 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((core_arithmetic_le_lem_104 hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (IsConvexMeasureExistsPred82.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (core_arithmetic_le_lem_104 hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (IsConvexMeasureExistsPred82.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(schemes_curves_ne_zero_lem_194 hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
