module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.AbelianHeightsValue2
public import Proofs.PolynomialRings.AbelianHeightsTotDegLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def coreArithmeticDef_1778 (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def coreArithmeticDef_1246 (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def coreArithmeticDef_1024 (N : ℕ) : ℕ := 1 + N ^ 3 * coreArithmeticDef_1246 N

def coreArithmeticDef_1812 (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + coreArithmeticDef_1024 N + N * (N ^ 2 + 1))

def coreArithmeticDef_1932 (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def coreArithmeticDef_2264 (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def coreArithmeticDef_202 (d : ℕ) : ℕ := 2 * d * (d + 1)

def coreArithmeticDef_2686 (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def coreArithmeticDef_2462 (N : ℕ) : ℕ :=
  N * coreArithmeticDef_202 N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + coreArithmeticDef_202 N + 1

def coreArithmeticDef_1348 (N : ℕ) : ℕ := coreArithmeticDef_202 N + N + 3

def coreArithmeticDef_2052 (N : ℕ) : ℕ := N * N + 5 * N

def coreArithmeticDef_428 (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def coreArithmeticDef_894 (N : ℕ) : ℕ := 2 * N * (N + 1)

def coreArithmeticDef_266 (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def coreArithmeticDef_232 (N : ℕ) : ℕ := (N + 1) ^ N

def coreArithmeticDef_2446 (N : ℕ) : ℕ := 3 * N + N * N

def coreArithmeticDef_934 (N : ℕ) : ℕ :=
  N * coreArithmeticDef_2446 N + N * (4 * coreArithmeticDef_2446 N)

def coreArithmeticDef_1594 (N a : ℕ) : ℕ := a * (N + 1) + (coreArithmeticDef_934 N + N + 1)

def coreArithmeticDef_544 (N a : ℕ) : ℕ := 2 * IsPolynomialRingsLePred196 N N N N a * N

def coreArithmeticDef_1106 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def coreArithmeticDef_1064 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def coreArithmeticDef_2352 (N : ℕ) : ℕ := coreArithmeticDef_1064 N * (1 + N + N * N)

def coreArithmeticDef_1460 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def coreArithmeticDef_1780 (c N : ℕ) : ℕ := N + coreArithmeticDef_2352 N + coreArithmeticDef_1460 c N

def coreArithmeticDef_2794 (c N : ℕ) : ℕ := N + N * coreArithmeticDef_1780 c N * (3 * N + 6)

def coreArithmeticDef_1376 (N r : ℕ) : ℕ := 2 * N + r + 1

def coreArithmeticDef_1622 (N p r : ℕ) : ℕ := p * (N * N + 2 * coreArithmeticDef_1376 N r)

def coreArithmeticDef_2202 (N p r : ℕ) : ℕ := (1 + N) * coreArithmeticDef_1622 N p r + N

def coreArithmeticDef_366 (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * coreArithmeticDef_2202 N p r)

def coreArithmeticDef_2092 (N p r : ℕ) : ℕ :=
  p * (N * coreArithmeticDef_366 N p r + 2 * coreArithmeticDef_1376 N r)

def coreArithmeticDef_2458 (N p b r : ℕ) : ℕ :=
  b * (N * (coreArithmeticDef_2092 N p r + coreArithmeticDef_366 N p r) + 2 * coreArithmeticDef_1376 N r)

def coreArithmeticDef_2940 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * coreArithmeticDef_1376 N r) + coreArithmeticDef_1622 N p r + coreArithmeticDef_2202 N p r +
    coreArithmeticDef_2092 N p r + coreArithmeticDef_2458 N p b r

def coreArithmeticDef_2022 (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def coreArithmeticDef_1972 (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def coreArithmeticDef_550 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def coreArithmeticDef_206 (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def coreArithmeticDef_2410 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def coreArithmeticDef_2822 (h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 : ℕ → ℕ) (h_step_hyp_54190 h_step_hyp_60998 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := coreArithmeticDef_2410 F₁ (coreArithmeticDef_2410 h_mvpoly_poly_hyp_96 N)
  let M₃ := coreArithmeticDef_2410 F₃ (coreArithmeticDef_2410 F₂ M₁)
  let M₄ := coreArithmeticDef_2410 F₄ M₃
  let M₅ := max M₄ (h_step_hyp_54190 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_step_hyp_54190 M₄ (c₀ M₃) + h_step_hyp_10224 M₅ + (2 * h_step_hyp_9224 M₅ * (a + a' + 1) + 1) +
    h_step_hyp_60998 M₅ (c₀ M₃) * (a + a' + 1)

def IsCoreArithmeticEqPred1680 : Prop := IsLogHeightFinrankEqZeroPred coreArithmeticDef_1778

def IsCoreArithmeticEqPred2978 : Prop :=
  IsLogHeightDiscrFinrankEqZeroPred coreArithmeticDef_1812

def IsCoreArithmeticEqPred2470 : Prop := IsLogHeightDiscrFinrankExistsPred18 coreArithmeticDef_1932

def IsCoreArithmeticEqPred262 : Prop := IsPrimeSpectrumLogHeightIdealExistsPred coreArithmeticDef_2264

def IsCoreArithmeticEqPred510 : Prop :=
  IsLogHeightPadicValFinrankExistsPred coreArithmeticDef_2686 coreArithmeticDef_2462

def IsCoreArithmeticEqPred1802 : Prop :=
  IsLogHeightDiscrFinrankExistsPred6 coreArithmeticDef_1348

def IsCoreArithmeticEqPred2440 : Prop := IsLogHeightFinrankExpExistsPred2 coreArithmeticDef_2052

def IsCoreArithmeticEqPred2874 : Prop := IsExpNormEqZeroPred coreArithmeticDef_428

def IsCoreArithmeticEqPred2358 : Prop := IsFinrankExpNormExistsPred2 coreArithmeticDef_894

def IsCoreArithmeticEqPred360 : Prop := IsLogHeightFinrankCoeffExistsPred coreArithmeticDef_266

def IsCoreArithmeticEqPred1326 : Prop := IsMatrixExistsPred98 coreArithmeticDef_232

def IsCoreArithmeticEqPred1608 : Prop :=
  PrimeStruct106 coreArithmeticDef_934 (fun _ => 0) coreArithmeticDef_1594

def IsCoreArithmeticEqPred268 : Prop := IsPrimeExistsPred178 coreArithmeticDef_544 (fun _ _ => 0)

def IsCoreArithmeticEqPred2580 : Prop :=
  ∀ FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 : ℕ → ℕ, IsLogHeightDiscrFinrankExistsPred6 FP → IsLogHeightDiscrFinrankExistsPred18 IsFinrankExistsPred178 →
    IsLogHeightFinrankExpExistsPred2 IsMvpolyPolyIdealEqZeroPred12 → IsExpNormEqZeroPred coreArithmeticDef_1042 → IsLogHeightDiscrFinrankEqZeroPred MatrixLinearNs1232 →
    IsLogHeightFinrankExistsPred16 (WittSubspaceNs254.bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232)

def IsCoreArithmeticEqPred212 : Prop :=
  ∀ b h : ℕ → ℕ, IsFinrankExpNormExistsPred2 b → IsLogHeightFinrankCoeffExistsPred h →
    IsLogHeightFinrankLePred (coreArithmeticDef_1106 b h)

def IsCoreArithmeticEqPred58 : Prop :=
  ∀ h : ℕ → ℕ, IsLogHeightFinrankCoeffExistsPred h → IsLogHeightFinrankLePred18 fun N => coreArithmeticDef_2794 (h N) N

def IsCoreArithmeticEqPred276 : Prop :=
  ∀ c₀ coreArithmeticDef_1042 FP IsFinrankExistsPred178 FS MatrixLinearNs1232 : ℕ → ℕ, IsLogHeightPadicValFinrankExistsPred c₀ coreArithmeticDef_1042 → IsPrimeSpectrumLogHeightIdealExistsPred FP →
    IsPrimeSpectrumIdealFinrankExistsPred2 IsFinrankExistsPred178 → IsExpNormEqZeroPred FS → IsLogHeightDiscrFinrankEqZeroPred MatrixLinearNs1232 →
    IsLogHeightFinrankLePred2 c₀ fun N => coreArithmeticDef_2940 N (coreArithmeticDef_1042 N) (FP N) (IsFinrankExistsPred178 N) (MatrixLinearNs1232 N)

def IsCoreArithmeticEqPred1244 : Prop :=
  ∀ b h : ℕ → ℕ, IsFinrankExpNormExistsPred2 b → IsLogHeightFinrankCoeffExistsPred h →
    IsLogHeightPrimeLePred fun N _ => coreArithmeticDef_2022 h N

def IsCoreArithmeticEqPred1040 : Prop :=
  ∀ h : ℕ → ℕ, IsLogHeightFinrankCoeffExistsPred h → IsLogHeightFinrankLePred8 (coreArithmeticDef_1972 h)

def IsCoreArithmeticEqPred1056 : Prop :=
  ∀ h : ℕ → ℕ, IsLogHeightFinrankCoeffExistsPred h →
    IsLogHeightFinrankLePred4 fun N => coreArithmeticDef_550 (N, h N)

def IsCoreArithmeticEqPred1750 : Prop := IsPrimeLePred26 coreArithmeticDef_206

def IsCoreArithmeticEqPred1672 : Prop :=
  ∀ (h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 : ℕ → ℕ) (h_step_hyp_54190 h_step_hyp_60998 : ℕ → ℕ → ℕ),
    IsLogHeightFinrankEqZeroPred h_mvpoly_poly_hyp_96 → IsLogHeightFinrankExistsPred16 F₁ → IsLogHeightFinrankLePred F₂ →
    IsLogHeightFinrankLePred18 F₃ → IsLogHeightFinrankLePred2 c₀ F₄ → IsLogHeightPrimeLePred h_step_hyp_54190 →
    IsLogHeightFinrankLePred8 h_step_hyp_10224 → IsLogHeightPrimeExistsPred → IsLogHeightFinrankLePred4 h_step_hyp_9224 → IsPrimeLePred26 h_step_hyp_60998 →
    IsFinrankEqPred2 →
    IsFinrankEqZeroPred8 (fun n => 2 * (n + 1))
      (fun N _ a a' => coreArithmeticDef_2822 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 N a a')

end Arithmetic2.AbelianHeights
