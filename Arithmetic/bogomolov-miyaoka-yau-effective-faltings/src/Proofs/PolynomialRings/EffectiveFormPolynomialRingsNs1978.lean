import Proofs.SchemesCurves.SchemeSettingFinrankLogLt
import Proofs.PolynomialRings.SchemeSettingComputableBounds
import Proofs.WittSubspace.ParshinMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module NumberField IsDedekindDomain SmoothCurve Parshin Parshin.SchemeSetting

def PolynomialRingsNs1978 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) S (a : ℝ), 2 ≤ C.genus →
  C.IsPolyPrimeSpectrumIdealMemPred S → finrank ℚ F * A (C.genus + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ MatrixLinearNs1476 (8 * C.genus - 8) z G ∧ logHeightSuppCoeffDef G ≤ bound S a a a

theorem PolynomialRingsNs1978.mono {A : ℕ → ℕ} (c : Computable A) (h : PolynomialRingsNs1978 A) :
    ∃ B, Computable B ∧ Monotone B ∧ PolynomialRingsNs1978 B := by
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, le⟩ := ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem c
  refine ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.genus + finrank ℚ F) ≤ B (C.genus + finrank ℚ F) := le _
  gcongr

theorem PolynomialRingsNs1978.polynomial_rings_eq_of_computable_lem_12 {A : ℕ → ℕ} (c : Computable A) (h : PolynomialRingsNs1978 A) : IsMvpolyPolyFinrankExistsPred86 := by
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, h⟩ := h.mono c
  have matrix_linear_le_lem_412 := ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem artinGaloisDef_92
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.genus + d)) two good (by
    have := coreArithmeticDef_2210 (Nat.add_le_add_left deg C.genus)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem discr_log_abs_le_lem_22 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem sum_le_of_abs_lem_22 {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem polynomial_rings_eq_lem_4220 {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : BoundsWith g d ε A) : BoundsWith g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ discr_log_abs_le_lem_22
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu_2 C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : nu_2 C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (sum_le_of_abs_lem_22 fin fun l => by have := n l; gcongr)) le_rfl

theorem core_arithmetic_eq_lem_4654 (s : IsSchemesCurvesLePred) (f : ValAbsStruct2) (h : PolynomialRingsNs966) : ComputableBounds := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => polynomial_rings_eq_lem_4220 le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.core_arithmetic_eq_lem_10868, this.IsConvexMeasureLePred100, this.abelian_heights_eq_lem_2630⟩

theorem core_arithmetic_eq_lem_18744 (e : PrimeSpectrumIdealValStruct6) (f : ValAbsStruct2) (h : IsIdealNormIdealDiscrExistsPred4) {A : ℕ → ℕ} (c : Computable A)
    (p : PolynomialRingsNs1978 A) : IsMvpolyPolyIdealNormExistsPred := by
  obtain ⟨B, artinGaloisDef_92, coreArithmeticDef_2210, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (artinGaloisDef_92.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm mvpolyPolyDef_720 => ?_⟩
  have e1 : nu_2 C = convexMeasureDef_14 C := funext fun l => (e F C l).1.symm
  rw [e1] at mvpolyPolyDef_720 ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (mvpolyPolyDef_720 l hl)
  have D := discr_log_abs_le_lem_22 (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.genus + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := coreArithmeticDef_2210 (Nat.add_le_add_left deg C.genus)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 matrix_linear_eq_lem_4104]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) matrix_linear_eq_lem_4104
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end Arithmetic2.EffectiveForm
