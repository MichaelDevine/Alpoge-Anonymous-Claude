import Proofs.WittSubspace.RelativeFormDefsOrderPart2
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510Part2

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht logarithmicRadical)

theorem abs_le_lem_200 (d n L : ℕ) : L < abelianHeightsDef_446 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem abs_le_lem_962 (d n : ℕ) : ∀ s L, L ≤ (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := abs_le_lem_200 d n L; omega : L ≤ abelianHeightsDef_446 d n L + d + 3).trans
        (abs_le_lem_962 d n s _)

theorem abelian_heights_le_lem_136 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_le_lem_436 {σ : Type} {r g g' : ℕ} {𝓛 : PolynomialRingsNs116 σ r} (hg : g ≤ g') (h : 𝓛.PolynomialRingsNs10 g) :
    𝓛.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.1 i), fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.2 i)⟩

def coreArithmeticDef_2 (d : ℕ) : PolynomialRingsNs116 (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem abelian_heights_eq_lem_492 (d g : ℕ) : (coreArithmeticDef_2 d).PolynomialRingsNs10 g :=
  ⟨by
    have : IsEmpty (coreArithmeticDef_2 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [coreArithmeticDef_2], by simp [coreArithmeticDef_2]⟩, fun i => i.elim0⟩

theorem abelian_heights_prop_lem_512 {k : Type} [Field k] (d : ℕ) (c : (coreArithmeticDef_2 d).γ → k) (a : Fin d → k) :
    IsMvpolyPolyPropPred234 (coreArithmeticDef_2 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem abelian_heights_eq_lem_1304 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (coreArithmeticDef_2 d).γ → k) :
    height_2 c = 1 := by
  have : IsEmpty (coreArithmeticDef_2 d).γ := (inferInstance : IsEmpty Empty)
  simp [height_2]

theorem log_height_le_lem_44 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem abelian_heights_le_lem_1166 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem abelian_heights_le_lem_948 {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (matrix_eq_zero_lem_168 : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have MatrixLinearNs2180 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have CoreArithmeticNs646 : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ CoreArithmeticNs646]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) MatrixLinearNs2180
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem core_arithmetic_eq_lem_3342 : AbelianHeightsNs386 := by
  intro hL hN IsConvexMeasureExistsPred82 hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have matrix_linear_eq_lem_588 : ∀ B : ℕ, 1 ≤ mvpolyPolyIdealDef_30 B k := fun B => ((hL k).2 B).1
  have inj_iff_lem_26 : ∀ B B' : ℕ, B ≤ B' → mvpolyPolyIdealDef_30 B k ≤ mvpolyPolyIdealDef_30 B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := log_height_le_lem_44 x₀
  have IsPolynomialRingsExistsPred146 : 0 ≤ logarithmicRadical x₀ + discrFinrankLogDef_4 F := add_nonneg (log_le_lem_490 x₀) (log_le_lem_1510 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + discrFinrankLogDef_4 F) := mul_nonneg (by positivity) IsPolynomialRingsExistsPred146
  have S0 : 0 ≤ (polynomialRingsDef_342 d n : ℝ) * mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [matrix_linear_eq_lem_588 (polynomialRingsDef_644 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + discrFinrankLogDef_4 F) +
      polynomialRingsDef_342 d n * mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k < ht x₀ := by
    simp only [mvpolyPolyIdealDef_30, discrFinrankLogDef_4]; linarith
  have hX : ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical x₀ + discrFinrankLogDef_4 F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [matrixLinearDef_792, div_le_iff₀ (by positivity)]
    linarith
  have card_le_lem_1152 : ∀ (s L : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) → IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) →
      2 ^ 2 ^ (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L ≤ polynomialRingsDef_644 d n →
      (mvpolyPolyDef_6 d n s L : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ log_height_finrank_log_le_lem_8 hst _ matrix_eq_zero_lem_168
      have z := IsConvexMeasureExistsPred82 d k d (2 ^ 2 ^ L) 𝓛 c (coeffDef_90 k d x₀) le_rfl log_height_finrank_log_le_lem_8 hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ height_2 c := by
        unfold height_2; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            log_height_le_lem_44 (c i); linarith
      have : (artinGaloisDef_40 d 3 (2 ^ 2 ^ L) : ℝ) * height_2 c ≤
          (mvpolyPolyDef_6 d n 0 L : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k) := by
        rw [mvpolyPolyDef_6]; exact mul_le_mul_of_nonneg_left (by linarith [matrix_linear_eq_lem_588 (polynomialRingsDef_644 d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL log_height_finrank_log_le_lem_8 hst hE matrix_eq_zero_lem_168
      have hl := abs_le_lem_200 d n L
      have core_arithmetic_le_of_exp_norm_lem : (fun L => abelianHeightsDef_446 d n L + d + 3)^[s + 1] L =
          (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] (abelianHeightsDef_446 d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have h_le_hyp_12880 : 2 ^ 2 ^ abelianHeightsDef_446 d n L ≤ polynomialRingsDef_644 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := abs_le_lem_962 d n s (abelianHeightsDef_446 d n L + d + 3)
        rw [core_arithmetic_le_of_exp_norm_lem]; omega
      have hc0 : 0 ≤ height_2 c := by
        unfold height_2; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            log_height_le_lem_44 (c i); linarith
      have PolynomialRingsNs498 : 0 ≤ height_2 c + mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k := by linarith [matrix_linear_eq_lem_588 (polynomialRingsDef_644 d n)]
      rw [mvpolyPolyDef_6] at matrix_eq_zero_lem_168
      have ConvexMeasureNs1344 : (((2 * (2 ^ 2 ^ abelianHeightsDef_446 d n L + 1) ^ d * mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3) + 2) ^
          2 ^ 2 ^ abelianHeightsDef_446 d n L : ℕ) : ℝ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ 2 ^ abelianHeightsDef_446 d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [inj_iff_lem_26 _ _ h_le_hyp_12880]) (Nat.cast_nonneg _)) matrix_eq_zero_lem_168
      have rel := hS k F d n L (2 * (2 ^ 2 ^ abelianHeightsDef_446 d n L + 1) ^ d * mvpolyPolyDef_6 d n s
          (abelianHeightsDef_446 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 log_height_finrank_log_le_lem_8 hst (by omega) hL hX ConvexMeasureNs1344
      have h_le_hyp_3914 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ abelianHeightsDef_446 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨h_step_hyp_10992, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ abelianHeightsDef_446 d n L) 𝓛 c (coeffDef_90 k d x₀) _
        (witt_subspace_le_lem_436 h_le_hyp_3914 log_height_finrank_log_le_lem_8) hst rel
      have MatrixLinearNs352 := abelian_heights_le_lem_1166 (mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3))
          (2 ^ 2 ^ abelianHeightsDef_446 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3) : ℝ) *
          (height_2 c + mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ PolynomialRingsNs498) matrix_eq_zero_lem_168
        exact_mod_cast MatrixLinearNs352
      refine ih (abelianHeightsDef_446 d n L + d + 3) h_step_hyp_10992 c' (by omega) (by omega)
        (witt_subspace_le_lem_436 (abelian_heights_le_lem_136 _ _) sz') st' (core_arithmetic_le_of_exp_norm_lem ▸ hE) (abelian_heights_le_lem_948 H0 hh' hJ2)
  refine card_le_lem_1152 d (d + n + 2) (coreArithmeticDef_2 d) (fun i => Empty.elim i) rfl le_rfl (abelian_heights_eq_lem_492 _ _)
      (abelian_heights_prop_lem_512 _ _ _)
    le_rfl ?_
  rw [abelian_heights_eq_lem_1304]
  have hF : (polynomialRingsDef_342 d n : ℝ) = 2 * mvpolyPolyDef_6 d n d (d + n + 2) := by
    rw [polynomialRingsDef_342]; push_cast; ring
  have linear_recurrence_eq_lem_96 : (0 : ℝ) ≤ mvpolyPolyDef_6 d n d (d + n + 2) := Nat.cast_nonneg _
  have := matrix_linear_eq_lem_588 (polynomialRingsDef_644 d n)
  calc (mvpolyPolyDef_6 d n d (d + n + 2) : ℝ) * (1 + mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k)
      ≤ mvpolyPolyDef_6 d n d (d + n + 2) * (2 * mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) linear_recurrence_eq_lem_96
    _ = polynomialRingsDef_342 d n * mvpolyPolyIdealDef_30 (polynomialRingsDef_644 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end Arithmetic2.RelativeForm

end

namespace Arithmetic2.RelativeForm
open Arithmetic2.One Arithmetic2.V.WittSubspaceNs66
open AbcStatement (tower)

theorem core_arithmetic_le_lem_428 {d n L : ℕ} (hL : d + 2 ≤ L) :
    abelianHeightsDef_446 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have linear_recurrence_iff_lem_14 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [abelianHeightsDef_446, wittSubspaceDef_372, wittSubspaceDef_38]
  generalize (d + 3).factorial = f at linear_recurrence_iff_lem_14 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) linear_recurrence_iff_lem_14]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left linear_recurrence_iff_lem_14 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem core_arithmetic_le_lem_698 (d n L : ℕ) : L < abelianHeightsDef_446 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem abs_le_lem_1516 (d n s : ℕ) : ∀ L, L ≤ (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := core_arithmetic_le_lem_698 d n L; omega) (ih _)

theorem core_arithmetic_le_lem_4834 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_428 hL))

theorem core_arithmetic_le_lem_1532 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) {d L : ℕ} (hL : d + 2 ≤ L) :
    artinGaloisDef_40 d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : artinGaloisDef_40 d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 d).2.1 (9 ^ 3) _
  have val_fld_5668 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have matrix_linear_eq_lem_5150 : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos matrix_linear_eq_lem_5150

theorem matrix_linear_le_lem_1804 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    mvpolyPolyDef_6 d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => abelianHeightsDef_446 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [mvpolyPolyDef_6, Function.iterate_zero_apply, add_zero]
    exact core_arithmetic_le_lem_1532 witt_subspace_eq_of_mvpoly_poly_lem_350 hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (abelianHeightsDef_446 d n L + d + 3) (by omega)
    have h₂ := abs_le_lem_1516 d n s (abelianHeightsDef_446 d n L + d + 3)
    rw [mvpolyPolyDef_6, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => abelianHeightsDef_446 d n L + d + 3)^[s] (abelianHeightsDef_446 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize mvpolyPolyDef_6 d n s (abelianHeightsDef_446 d n L + d + 3) = F at h₁
    generalize abelianHeightsDef_446 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have h_lt_hyp_2162 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP h_lt_hyp_2162 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have h_eq_hyp_2758 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have core_arithmetic_prop_lem_2620 : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left core_arithmetic_prop_lem_2620 _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem core_arithmetic_eq_lem_12584 : IsPolynomialRingsLePred50 := fun witt_subspace_eq_of_mvpoly_poly_lem_350 d n => by
  have hF := matrix_linear_le_lem_1804 witt_subspace_eq_of_mvpoly_poly_lem_350 d n d (d + n + 2) (by omega)
  have hI := core_arithmetic_le_lem_4834 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have linear_recurrence_iff_lem_14 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at linear_recurrence_iff_lem_14 fd
    have matrixLinearDef_936 : 0 < g := by omega
    have PolynomialRingsNs498 : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos matrixLinearDef_936 _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g linear_recurrence_iff_lem_14
    have mvpolyPolySuppDef_90 : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos matrixLinearDef_936 matrixLinearDef_936)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) PolynomialRingsNs498
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right matrixLinearDef_936 (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * mvpolyPolyDef_6 d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end Arithmetic2.RelativeForm
