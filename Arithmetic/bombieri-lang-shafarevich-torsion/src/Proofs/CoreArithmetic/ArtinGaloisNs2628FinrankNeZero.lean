import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff
import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrank
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44

namespace ArtinGaloisNs2628

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField

def IsFinrankNeZeroPred (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem core_arithmetic_prop_of_finrank_matrix_lem_2 {K M : AlgClosureLoc10} [NumberField K] [NumberField M] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : SchemesCurvesGaloisNs4.dim A ≤ n) (hR : R ≠ 0) (h_le_hyp_3060 : R ≤ n) (h_dvd_hyp_90 : 8 ∣ R)
    {S : Finset (SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K)} (good : ∀ w ∉ S, SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w) {e ε} {X : Ab M e ε (Fin (SchemesCurvesGaloisNs4.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : CoreArithmeticNs1252 (A := IsNormLePred22 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : CoreArithmeticNs92 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A), (8 * m) • P = 0 → γ • P = P) → SchemesCurvesNs922 ε π φ γ) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (y : CoreArithmeticNs2522.WittSubspaceNs800 g R L), y.Ω = W ∧ finrank ℚ L ≤ IsFinrankNeZeroPred n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ SchemesCurvesGaloisNs4.CoreArithmeticNs1746 w (IsFinrankNeZeroPred n).factorial → ∀ γ, SchemesCurvesGaloisNs4.IsCoreArithmeticLePred428 w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.finrankDef_12.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have matrix_linear_le_lem_796 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero h_dvd_hyp_90]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_le_hyp_12796 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) hN matrix_linear_le_lem_796
  have h_dvd_hyp_98 : 8 * m ≠ 0 := by omega
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ h_dvd_hyp_98).2.le.trans ((Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := abelian_heights_exists_lem_34 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_step_hyp_32924, h_step_hyp_62380, h_le_hyp_4024⟩ := artin_galois_iff_of_finrank_ncard_lem Y.Φ (ncard_abs_eq_zero_lem_18 hN).1 (((ncard_abs_eq_zero_lem_18 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_le_hyp_12796 _)) (Y.IsIntegralExistsPred.cont _ hN)
  have mem (b : MatrixLinearNs1568 (Fin g) R) : Y.θ (polynomialRingsDef_1072 b) ∈ L := artin_galois_mem_lem_1382 fun γ =>
    artin_galois_eq_lem_3318 Y.IsIntegralExistsPred (g := ArtinGaloisNs790.tensor_liouville_le_lem_2 h_step_hyp_32924 γ) hR ((h_le_hyp_4024 _).1 γ.2) (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 hR b)
  have deg : finrank ℚ L ≤ IsFinrankNeZeroPred n := (h_step_hyp_62380.trans (Nat.mul_le_mul_left _ (logDef_44.trans
    (Nat.mul_le_mul_left _ (logDef_28.trans (Nat.mul_le_mul hK h_le_hyp_12796)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ IsFinrankNeZeroPred n := Nat.le_add_left n _
  generalize IsFinrankNeZeroPred n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_step_hyp_32924 (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (sum_exists_lem_110 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_step_hyp_32924, fun w hw hf γ h => ?_⟩
  · rw [CoreArithmeticNs2522.matrixMatrixDef_44, show IsConvexMeasureExistsPred2 b = linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) by ext <;> simp [IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072], Y.finrankDef_12.mvpolyPolyDef_720]
    rfl
  obtain ⟨F, h⟩ := h
  let E : CoreArithmeticNs40 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_eq_hyp_6070 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.val_iff_lem_74 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_eq_hyp_7056 := h_eq_hyp_6070 hR h_le_hyp_3060
  have h_dvd_hyp_62 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_eq_hyp_7056 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_dvd_hyp_90)) hp.dvd_of_dvd_pow)
  have h_step_hyp_42908 {a : ℕ} (c : CoreArithmeticNs1746 w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 c)
  have IsMatrixMatrixExistsPred12 (a : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : CoreArithmeticNs92 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_step_hyp_42908 c)
  have h₁ := h_step_hyp_52016 γ (EuclideanPlaneR2.core_arithmetic_eq_lem_6888 E (mt h_step_hyp_42908 h_dvd_hyp_62) h matrix_linear_le_lem_796)
  have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 fun P => IsMatrixMatrixExistsPred12 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_eq_hyp_7056 (c.trans h_dvd_hyp_90)) (h_eq_hyp_6070 hm hmn)
  exact (h_le_hyp_4024 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp IsMatrixMatrixExistsPred12 _ h_dvd_hyp_62)

theorem core_arithmetic_prop_of_finrank_matrix_lem {K M : AlgClosureLoc10} [NumberField K] [NumberField M] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : SchemesCurvesGaloisNs4.dim A ≤ n) (hR : R ≠ 0) (h_le_hyp_3060 : R ≤ n) (h_dvd_hyp_90 : 8 ∣ R)
    {S : Finset (SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K)} (good : ∀ w ∉ S, SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w) {e ε} {X : Ab M e ε (Fin (SchemesCurvesGaloisNs4.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : CoreArithmeticNs1252 (A := IsNormLePred22 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : CoreArithmeticNs92 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A), (8 * m) • P = 0 → γ • P = P) → SchemesCurvesNs922 ε π φ γ) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (y : CoreArithmeticNs2522.WittSubspaceNs800 g R L), y.Ω = W ∧ finrank ℚ L ≤ IsFinrankNeZeroPred n ∧
      Real.log |(discr L : ℝ)| ≤ towerConst (IsFinrankNeZeroPred n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := core_arithmetic_prop_of_finrank_matrix_lem_2 hK hA hR h_le_hyp_3060 h_dvd_hyp_90 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, ideal_norm_ideal_le_of_finrank_lem_2 h₂ S h₃⟩

end ArtinGaloisNs2628
