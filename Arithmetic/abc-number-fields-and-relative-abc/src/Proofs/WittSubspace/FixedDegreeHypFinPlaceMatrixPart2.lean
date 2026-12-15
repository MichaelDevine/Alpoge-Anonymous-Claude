import Proofs.WittSubspace.FixedDegreeDefsCoreArithmeticDeg
import Proofs.WittSubspace.FixedDegreeDefsIndexPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open Arithmetic2.One (lead MatrixStruct32)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def IsFinPlaceMatrixPropPred (d : WittSubspaceFactorsNs F s r) (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.PolynomialRingsNs10 g ∧ ArtinGaloisNs1958 𝓛 c d.x V A ∧ (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ IsInfPlaceMatrixExpExistsPred d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  IsInfPlaceFinPlacePropPred d.K d.D d.W d.x d.J d.u d.inf_place_fld_8 d.κ₁ S ∧
  IsFinPlaceMatrixPropPred6 d.x V (fun w => finPlaceMatrixDef_2 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = artinGaloisDef_40 0 2 g

def IsFinPlaceDetNeZeroPred (d : WittSubspaceFactorsNs F s r) (g : ℕ) (ch : WittSubspaceStruct172 s r φ) : Prop :=
  (∀ f, (ch.shape f).IsLinearRecurrenceEqZeroPred d.W) ∧
  (∀ κ, κ.IsLinearRecurrenceEqZeroPred d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.matrixDef_10 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ artinGaloisDef_40 0 2 g * ht (d.x ch.l₁)

def logSumFinPlaceDef (d : WittSubspaceFactorsNs F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def WittSubspaceFactorsNs.wittSubspaceDef_534 (d : WittSubspaceFactorsNs F s r) [Fintype φ] (ch : WittSubspaceStruct172 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceInfPlaceDef ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j).2 i i)))
end Hyp

def IsFinPlacePropPred4 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    WittSubspaceFactorsNs F s r → ℕ → ℕ → ℕ → WittSubspaceStruct172 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : WittSubspaceFactorsNs F s r)
    (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : WittSubspaceStruct172 s r φ), IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S → IsFinPlaceDetNeZeroPred d g ch → P F s r φ d k θ g ch S

def CoreArithmeticNs2782 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : WittSubspaceFactorsNs F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixMatrixDef_194 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.matrixDef_10 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def IsWittSubspaceEqPred594 : Prop := IsCoreArithmeticLePred296 → IsSumLePred28 (artinGaloisDef_40 0 1) → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.sum_exists_of_abs_lem ch).CoreArithmeticNs2644 d.W d.T θ (artinGaloisDef_40 0 2 g)

def MatrixLinearNs2766 : Prop := ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.sum_exists_of_abs_lem ch).MatrixLinearNs364 (d.mvpolyPolyCoeffDef ch e) d.D d.W d.T e d.t

def IsWittSubspaceNeZeroPred40 : Prop := ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.sum_exists_of_abs_lem ch).WittSubspaceNs36 (d.mvpolyPolyCoeffDef ch e) (· ≠ 0)

def WittSubspaceNs728 : Prop := IsCoreArithmeticLePred296 → IsSumLePred28 (artinGaloisDef_40 0 1) → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.sum_exists_of_abs_lem ch).IsWittSubspaceEqPred6 (d.mvpolyPolyCoeffDef ch e) (ht · ≤ artinGaloisDef_40 0 2 g * d.J)

def PolynomialRingsNs830 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : WittSubspaceFactorsNs F s r) (k θ g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : WittSubspaceStruct172 s r φ), IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S →
  IsFinPlaceDetNeZeroPred d g ch → ∀ e i, primePrimeDef (fun i => subst c (𝓛.ρ i)) (d.mvpolyPolyCoeffDef ch e) i = 0

def IsInfPlaceLePred : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.sum_exists_of_abs_lem ch).wittSubspaceDef_20 (d.mvpolyPolyCoeffDef ch e) j (d.finPlaceInfPlaceDef ch w) i) ≤ 1

def WittSubspaceNs314 : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.sum_exists_of_abs_lem ch).wittSubspaceDef_20 (d.mvpolyPolyCoeffDef ch e) j (d.finPlaceDef_4 ch w) i) ≤ 1

def IsFinrankLogSumLePred : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinPlacePropPred4
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), logSumFinPlaceDef d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_26 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * finrankLogDef_14 F)) ≤ d.wittSubspaceDef_534 ch j

def IsLogSumLePred6 : Prop := IsFinPlacePropPred4 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logDef_26 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * finrankLogDef_14 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.defect j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.power_2 j * d.logDef_26

def WittSubspaceNs604 : Prop := MatrixStruct32 → ArtinGaloisNs58 → IsFinrankLogSumLePred → IsLogSumLePred6 → WittSubspaceNs464 →
  IsFinPlacePropPred4 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ infPlaceFinPlaceDef_2 ((d.mvpolyPolyCoeffDef ch e).β (some j)) (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch)

def IsFinrankLePred72 : Prop := InfPlaceFinPlaceFinrankStruct → IsFinPlacePropPred4 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ infPlaceFinPlaceDef_2 ((d.mvpolyPolyCoeffDef ch e).β none) (d.finPlaceInfPlaceDef ch) (d.finPlaceDef_4 ch)

def ArtinGaloisBoundsNs : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.One (MatrixStruct32)

theorem core_arithmetic_prop_lem_1288 (hz : MatrixStruct24) (hh : WittSubspaceNs1190)
    (hb : ArtinGaloisBoundsNs) (hfc : CoreArithmeticNs2782) (hn : IsWittSubspaceEqPred594) (hfi : MatrixLinearNs2766)
    (hu : IsWittSubspaceNeZeroPred40) (he : WittSubspaceNs728) (hrel : PolynomialRingsNs830) (hinf : IsInfPlaceLePred)
    (hfin : WittSubspaceNs314) (primeSpectrumIdealDef_6 : WittSubspaceNs604) (hg : IsFinrankLogSumLePred) (hm : IsLogSumLePred6)
    (hx : WittSubspaceNs464) (IsTensorLiouvillePropPred10 : IsFinrankLePred72) (h_ne_hyp_284 : InfPlaceFinPlaceFinrankStruct) : IsWittSubspaceEqPred102 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u inf_place_fld_8 κ₁ S ν L hk hs hK h_step_hyp_27566
    h_eq_hyp_5894 hKW hθ hT h_nat_deg_le_hyp_114 hL h_le_hyp_8720 matrix_eq_zero_lem_168 hxJ artin_galois_eq_lem_4258 h_eq_hyp_646 h_card_le_hyp_208 artin_galois_exists_of_submodule_matrix_lem h_eq_hyp_8506
  obtain ⟨h_lt_hyp_224, hsg, h_lt_hyp_1466⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_eq_hyp_5894 hKW hT h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_lt_hyp_1466 (Nat.cast_nonneg _)) h_le_hyp_8720.ne_zero h_le_hyp_8720.dual)
      artin_galois_eq_lem_4258
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_lt_hyp_224 hsg h_le_hyp_8720 h_eq_hyp_646 matrix_eq_zero_lem_168 artin_galois_eq_lem_4258
  let d : WittSubspaceFactorsNs F s r := ⟨K, D, W, T, y, artinGaloisDef_40 0 2 g, J, x, ν, L, u, inf_place_fld_8, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_le_hyp_8720.ne_zero h_le_hyp_8720.dual artin_galois_exists_of_submodule_matrix_lem.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_step_hyp_4362, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_eq_hyp_4560 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : WittSubspaceNs8 (Fin s ⊕ Fin r)).IsLinearRecurrenceEqZeroPred W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have coeff_ne_zero_of_val_lem : Nonempty φ := ⟨(hsurj _ h_eq_hyp_4560 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : WittSubspaceNs8 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.IsLinearRecurrenceEqZeroPred W then (hsurj κ' h τ').choose else Classical.choice coeff_ne_zero_of_val_lem
  let ch : WittSubspaceStruct172 s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : IsFinPlaceMatrixPropPred d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_step_hyp_27566, h_eq_hyp_5894, hKW, hθ, hT, h_nat_deg_le_hyp_114, hL, h_le_hyp_8720, matrix_eq_zero_lem_168, hxJ, artin_galois_eq_lem_4258, h_eq_hyp_646, h_card_le_hyp_208, artin_galois_exists_of_submodule_matrix_lem, h_eq_hyp_8506,
      rfl⟩
  have hc : IsFinPlaceDetNeZeroPred d g ch := by
    refine ⟨h_step_hyp_4362, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_mem_hyp_1784 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.IsLinearRecurrenceEqZeroPred W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_mem_hyp_1784]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.sum_exists_of_abs_lem ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.mvpolyPolyCoeffDef ch e, d.finPlaceInfPlaceDef ch, d.finPlaceDef_4 ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact IsTensorLiouvillePropPred10 h_ne_hyp_284 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact primeSpectrumIdealDef_6 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

def IsCoreArithmeticEqPred3024 : Prop := IsCoreArithmeticLePred296 → IsLogSumLePred6

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66

def WittSubspaceNs698 : Prop := IsCoreArithmeticLePred296 → IsInfPlaceLePred

def IsCoreArithmeticEqPred1042 : Prop := IsCoreArithmeticLePred296 → IsFinrankLogSumLePred

def IsCoreArithmeticEqPred124 : Prop := IsCoreArithmeticLePred296 → WittSubspaceNs604

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_lem_2818 (hz : MatrixStruct24) (hh : WittSubspaceNs1190)
    (hb : ArtinGaloisBoundsNs) (hfc : CoreArithmeticNs2782) (hn : IsWittSubspaceEqPred594) (hfi : MatrixLinearNs2766)
    (hu : IsWittSubspaceNeZeroPred40) (he : WittSubspaceNs728) (hrel : PolynomialRingsNs830) (hinf : WittSubspaceNs698)
    (hfin : WittSubspaceNs314)
    (primeSpectrumIdealDef_6 : IsCoreArithmeticEqPred124) (hg : IsCoreArithmeticEqPred1042) (hm : IsCoreArithmeticEqPred3024) (hx : WittSubspaceNs464)
    (IsTensorLiouvillePropPred10 : IsFinrankLePred72) (h_ne_hyp_284 : InfPlaceFinPlaceFinrankStruct) : IsWittSubspaceEqPred102 := fun hF =>
  core_arithmetic_prop_lem_1288 hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (primeSpectrumIdealDef_6 hF) (hg hF) (hm hF) hx IsTensorLiouvillePropPred10 h_ne_hyp_284 hF

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

def DiscrFinrankLogStruct44 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      mvpolyPolyIdealDef_30 B k

def IsCoreArithmeticEqPred1762 : Prop := ∀ r n : ℕ,
  DiscrFinrankLogStruct44 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def IsCoreArithmeticEqPred1194 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → IsCardExistsPred100 → (∀ d, SumStruct66 d (artinGaloisDef_40 d
  3)) →
  MvpolyPolyFinrankStruct4 → AbelianHeightsNs122 → IsCoreArithmeticEqPred1762

theorem core_arithmetic_eq_lem_12354 (h : IsCoreArithmeticEqPred1762) : SharpInequalityFixedDegree := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [mvpolyPolyIdealDef_30, discrFinrankLogDef_4, discr_rat] using this

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
  Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

def coreArithmeticDef_2110 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def coreArithmeticDef_2668 (d L : ℕ) : ℕ := artinGaloisDef_40 d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def absDef_480 (d n L : ℕ) : ℕ := wittSubspaceDef_362 (Arithmetic2.One.wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def IsAbsPropPred10 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => artinGaloisDef_40 d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ absDef_480 d n L * (coreArithmeticDef_2668 d L + 1) ^ (d + 1) *
      IsAbsPropPred10 d n s (L + coreArithmeticDef_2110 d)

def IsAbsPropPred50 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ absDef_480 d n L) (IsAbsPropPred50 d n s (L + coreArithmeticDef_2110 d))

def PolynomialRingsNs1694 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (g g' : ℕ), g ≤ g' → 𝓛.PolynomialRingsNs10 g →
  𝓛.PolynomialRingsNs10 g'

def CoreArithmeticNs3058 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : PolynomialRingsNs116 (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.PolynomialRingsNs10 0 ∧ height_2 c = 1 ∧ ∀ a, IsMvpolyPolyPropPred234 𝓛 c a

def IsCoreArithmeticLePred194 : Prop := ∀ d b : ℕ, b ≤ artinGaloisDef_40 d 3 b

def IsCoreArithmeticLePred12 : Prop := ∀ d b b' : ℕ, b ≤ b' → artinGaloisDef_40 d 3 b ≤ artinGaloisDef_40 d 3 b'

def IsCoreArithmeticLePred160 : Prop := ∀ d L : ℕ, (coreArithmeticDef_2668 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d)

def WittSubspaceNs278 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  (2 ^ 2 ^ absDef_480 d n L : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ absDef_480 d n L) k) ≤
    ht x₀ →
  ∃ (h_step_hyp_10992 : PolynomialRingsNs116 (Fin d) 0) (c' : h_step_hyp_10992.γ → k), h_step_hyp_10992.s = s ∧ h_step_hyp_10992.PolynomialRingsNs10 (2 ^ 2 ^ (L + coreArithmeticDef_2110 d)) ∧
    IsMvpolyPolyPropPred234 h_step_hyp_10992 c' (coeffDef_90 k d x₀) ∧ height_2 c' ≤ ((coreArithmeticDef_2668 d L + 1) ^ (d + 1) : ℕ) *
      height_2 c

def FinrankStruct132 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  (IsAbsPropPred10 d n s L : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (IsAbsPropPred50 d n s L) k) ≤ ht x₀ → False

def DiscrFinrankLogStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ ∧ Y < ht x₀

def IsCoreArithmeticEqPred2804 : Prop := ∀ r n : ℕ,
  DiscrFinrankLogStruct44 r n (2 * IsAbsPropPred10 r n r (r + n + 2)) (IsAbsPropPred50 r n r (r + n + 2))

def IsCoreArithmeticLePred262 : Prop := ∀ d n s L : ℕ,
  IsAbsPropPred10 d n s L ≤ 2 ^ 2 ^ (absDef_480 d n (L + (s + 1) * coreArithmeticDef_2110 d) + s + 2)

def CoreArithmeticNs3242 : Prop := ∀ d n s L : ℕ, IsAbsPropPred50 d n s L ≤ 2 ^ absDef_480 d n (L + s *
  coreArithmeticDef_2110 d)

def IsCoreArithmeticLePred326 : Prop := ∀ d n : ℕ, 1 ≤ d →
  absDef_480 d n (d + n + 2 + (d + 1) * coreArithmeticDef_2110 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def IsCoreArithmeticEqPred1258 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred194
def IsCoreArithmeticEqPred700 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred12
def IsCoreArithmeticEqPred776 : Prop := IsCoreArithmeticLePred296 → IsCoreArithmeticLePred160
def AbelianHeightsNs58 : Prop := WittSubspaceStruct50 → IsCardExistsPred100 → AbelianHeightsNs122 → IsCoreArithmeticLePred194 → IsCoreArithmeticLePred160 →
  PolynomialRingsNs1694 → WittSubspaceNs278
def IsCoreArithmeticEqPred1770 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred194 → WittSubspaceNs278 → (∀ d, SumStruct66 d (artinGaloisDef_40 d 3)) →
  MvpolyPolyFinrankStruct4 → FinrankStruct132
def IsCoreArithmeticEqPred414 : Prop := WittSubspaceStruct50 → CoreArithmeticNs3058 → PolynomialRingsNs1694 → DiscrFinrankLogStruct2 →
  FinrankStruct132 →
  IsCoreArithmeticEqPred2804
def IsCoreArithmeticEqPred1118 : Prop := IsCoreArithmeticLePred12 → IsCoreArithmeticLePred160 → IsCoreArithmeticLePred262
def IsCoreArithmeticEqPred2164 : Prop := WittSubspaceStruct50 → IsCoreArithmeticEqPred2804 → IsCoreArithmeticLePred262 → CoreArithmeticNs3242 →
  IsCoreArithmeticLePred326 →
  IsCoreArithmeticEqPred1762

end Arithmetic2.FixedDegree

end
