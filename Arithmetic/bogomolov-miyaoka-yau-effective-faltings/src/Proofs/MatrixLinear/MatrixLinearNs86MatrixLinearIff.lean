import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearStruct368
import Proofs.CoreArithmetic.MatrixLinearNs86ModelCoeffEq6

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def IsMatrixLinearIffPred34 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (P : Place k F) (z : F), P.nat_deg_exists_lem z = 1 →
  (∀ i f g, P.mvpoly_poly_tot_deg_exists_lem z i (f + g) = P.mvpoly_poly_tot_deg_exists_lem z i f + P.mvpoly_poly_tot_deg_exists_lem z i g) ∧
  (∀ i (c : k) f, P.mvpoly_poly_tot_deg_exists_lem z i (c • f) = c * P.mvpoly_poly_tot_deg_exists_lem z i f) ∧
  (∀ (i j : ℤ) f, P.mvpoly_poly_tot_deg_exists_lem z i (z ^ j * f) = P.mvpoly_poly_tot_deg_exists_lem z (i - j) f) ∧
  (∀ i c, P.mvpoly_poly_tot_deg_exists_lem z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.suppSumProdDef i f ↔ ∀ l < i, P.mvpoly_poly_tot_deg_exists_lem z l f = 0) ∧
  (∀ i f, P.mvpoly_poly_tot_deg_exists_lem z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.mvpoly_poly_tot_deg_exists_lem z (i + 1) f) ∧
  (∀ f, P.suppSumProdDef 0 f → P.val f = P.mvpoly_poly_tot_deg_exists_lem z 0 f) ∧
  (∀ i j f g, P.suppSumProdDef i f → P.suppSumProdDef j g → P.mvpoly_poly_tot_deg_exists_lem z (i + j) (f * g) = P.mvpoly_poly_tot_deg_exists_lem z i f * P.mvpoly_poly_tot_deg_exists_lem z j g) ∧
  (∀ (n i : ℤ) q, P.suppSumProdDef (i - n * X.K P) q ↔ P.suppSumProdDef i (q / X.D z ^ n)) ∧
  ∀ f, X.tensor_liouville_le_lem_2 P f = P.mvpoly_poly_tot_deg_exists_lem z (-1) (f / X.D z)

def IsMatrixLinearExistsPred214 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, ConvexMeasureNs256 d a ∧ a X.x = f) ∧
  (∀ f, ConvexMeasureNs256 (0 : Derivation ℤ k k) (mvpoly_poly_val_exists_lem X f) ∧ ∀ h, mvpoly_poly_val_exists_lem X f h = f * X.D h) ∧
  (∀ n f g q, sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X g) q) - sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X g) (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q) =
    sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, ConvexMeasureNs256 d a → (∀ a', ConvexMeasureNs256 d a' → a' = a + mvpoly_poly_val_exists_lem X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      sum_eq_lem_6 X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def IsMatrixLinearExistsPred52 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), ConvexMeasureNs256 d a →
  (∃ D N, CoreArithmeticNs524 a D (fun P : Place k F => P.polynomial_rings_exists_lem_18) N) ∧ ∀ (P : Place k F) z, P.nat_deg_exists_lem z = 1 →
    (∀ N : ℕ, P.suppSumProdDef (1 - N) (a z) → ∀ i h, P.suppSumProdDef i h → P.suppSumProdDef (i - N) (a h) ∧ ∀ n, P.suppSumProdDef (i - N) (sum_eq_lem_6 X n a h)) ∧
    (P.suppSumProdDef 0 (a z) → ∀ h, (P.suppSumProdDef 0 h → P.suppSumProdDef 0 (a h)) ∧
      ∀ n, P.suppSumProdDef (-(n * X.K P)) h → P.suppSumProdDef (-(n * X.K P)) (sum_eq_lem_6 X n a h)) ∧
    (∀ z', P.nat_deg_exists_lem z' = 1 → P.suppSumProdDef (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, coeff_eq_lem_6 X n z P j (sum_eq_lem_6 X n a (z ^ l * X.D z ^ n)) =
      P.mvpoly_poly_tot_deg_exists_lem z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def IsMatrixLinearIffPred90 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (n : ℤ) (z : Place k F → F),
  (∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1) → ∃ Y : WittSubspaceNs1120 k F (Place k F), (∀ P i q, Y.c P i q = coeff_eq_lem_6 X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.suppSumProdDef (i - n * X.K P) q) ∧
    (∀ (Q : Place k F) (v : Place k F × ℕ →₀ k), ∃ q, ∀ y : Place k F × ℕ, y.1 ≠ Q → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q) ∧ Y.LinearRecurrenceSymbolsNs n T fun P i => P.mvpoly_poly_tot_deg_exists_lem (z P) i (f * X.D (z P))

def IsMatrixLinearExistsPred278 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ f (D : Finset (Place k F)) z N, D.Nonempty →
  CoreArithmeticNs524 (mvpoly_poly_val_exists_lem X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, IsSubmodulePropPred k q (X.R n 0) →
    ConvexMeasureNs74 X n (mvpoly_poly_val_exists_lem X f) D z N q τ → τ = (matrixLinearDef_210 n : k) * σ

def IsSubmoduleExistsPred78 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ genus k F → 2 ≤ n → ∀ (P : Place k F) z, P.nat_deg_exists_lem z = 1 → ∃ e, MatrixLinearDefsNs X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (Place k F)) z N (e : Place k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    ConvexMeasureNs256 d a → CoreArithmeticNs524 a D z N → (∀ P ∈ D, MatrixLinearDefsNs X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, IsCoreArithmeticPropPred56 X n a D z N e q τ

def IsMatrixLinearLtPred60 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place k F)) z z'
  (N N' : ℕ), ConvexMeasureNs256 d a → CoreArithmeticNs524 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.nat_deg_exists_lem (z' P) = 1) →
    CoreArithmeticNs524 a D' z' N' ∧ ∀ n (e e' : Place k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', MatrixLinearDefsNs X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → IsCoreArithmeticPropPred56 X n a D z N e q τ →
        IsCoreArithmeticPropPred56 X n a D' z' N' e' q τ

def CoreArithmeticNs152 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place k F)) z z' N N', ConvexMeasureNs256 d a → ConvexMeasureNs256 (u • d) a' → CoreArithmeticNs524 a D z N → CoreArithmeticNs524 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', IsSubmodulePropPred k q (X.R n 0) →
      ConvexMeasureNs74 X n a D z N q τ → ConvexMeasureNs74 X n a' D' z' N' q τ' → τ' = u * τ + (matrixLinearDef_210 n : k) * σ

def ArtinGaloisNs748 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, ConvexMeasureNs256 d a → (∀ P ∈ D, P.nat_deg_exists_lem (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → ConvexMeasureNs74 X n a D z N q τ →
      ConvexMeasureNs74 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def IsSumMemPred6 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place k F)) z N,
  ConvexMeasureNs256 d a → CoreArithmeticNs524 a D z N → ∀ q ∈ X.R 2 0, sumDef_80 X a q = ∑ P ∈ D, P.mvpoly_poly_tot_deg_exists_lem (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def IsMatrixLinearExistsPred536 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, ConvexMeasureNs256 d a → ∀ q : X.R 2 0, sumDef_80 X a q = θ d q

def IsMatrixLinearExistsPred18 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : Place k F) (c : k),
  ConvexMeasureNs256 d a → (∀ q ∈ X.R 2 0, sumDef_80 X a q = c * coeff_eq_lem_6 X 2 y.polynomial_rings_exists_lem_18 y 0 q) → ∃ a', ConvexMeasureNs256 d a' ∧
    y.suppSumProdDef 0 (a' y.polynomial_rings_exists_lem_18 - c • y.polynomial_rings_exists_lem_18⁻¹) ∧ ∀ P : Place k F, P ≠ y → P.suppSumProdDef 0 (a' P.polynomial_rings_exists_lem_18)

def IsMatrixLinearExistsPred416 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (j : CoreArithmeticValuesNs2 k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → ConvexMeasureNs256 d a → ∃ a', ConvexMeasureNs256 d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → sumDef_80 X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (sumDef_80 X a q)

def MatrixLinearStruct56 : Prop := ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (z : ∀ β : S.CoreArithmeticNs3758, S.K β.1),
  (∀ β : S.CoreArithmeticNs3758, β.2.nat_deg_exists_lem (z β) = 1) → ∃ Y : WittSubspaceNs1120 L (∀ i, S.K i) S.CoreArithmeticNs3758, (∀ β i q, Y.c β i q = IsCoreArithmeticEqPred1172 S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.suppSumProdDef (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, Place L (S.K i)) (v : S.CoreArithmeticNs3758 × ℕ →₀ L), ∃ q, ∀ y : S.CoreArithmeticNs3758 × ℕ, y.1.2 ≠ Q y.1.1 → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = IsCoreArithmeticEqPred2178 S n f q) ∧
      Y.LinearRecurrenceSymbolsNs n T fun β i => β.2.mvpoly_poly_tot_deg_exists_lem (z β) i (f β.1 * (S.X β.1).D (z β))

def MatrixLinearStruct52 : Prop := ∀ (L ι : Type) [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) z (Y : WittSubspaceNs1120 L (∀ i, S.K i) S.CoreArithmeticNs3758) (π : ι → S.CoreArithmeticNs3758)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = IsCoreArithmeticEqPred1172 S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.suppSumProdDef (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, Place L (S.K i)) (v : S.CoreArithmeticNs3758 × ℕ →₀ L), ∃ f, ∀ y : S.CoreArithmeticNs3758 × ℕ, y.1.2 ≠ Q y.1.1 → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 f y = v y) →
  IsCoreArithmeticExistsPred298 S π D → (∀ x ∈ D, IsCoreArithmeticMemPred38 S n (π x) z (e x)) → IsSubmodulePropPred L q (S.CoreArithmeticStepNs2 n 0) → ∃ Γ, Y.ArtinGaloisNs760 n S.convexMeasureDef_14 Γ π D e q

def SumStruct142 : Prop := ∀ (L ι : Type) [Field L] (S : MatrixLinearNs2202 L) f (π : ι → S.CoreArithmeticNs3758) (D : Finset ι) z N, IsCoreArithmeticExistsPred298 S π D →
  IsCoreArithmeticMemPred6 S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    IsSubmodulePropPred L q (S.CoreArithmeticStepNs2 n 0) → (∀ x ∈ D, IsCoreArithmeticMemPred38 S n (π x) z (e x)) → IsCoreArithmeticPropPred50 S n f π D z N e q τ →
      2 * τ = (matrixLinearDef_210 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S f z β

def IsMatrixLePred12 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, MatrixLinearExpansionNs b c l) ∧ (∀ c (l l' : L), MatrixLinearExpansionNs b c l → MatrixLinearExpansionNs b c l' → l = l') ∧
  (∀ c c' (l l' : L), MatrixLinearExpansionNs b c l → MatrixLinearExpansionNs b c' l' → MatrixLinearExpansionNs b (c + c') (l + l') ∧ MatrixLinearExpansionNs b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, MatrixLinearExpansionNs b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.CoreArithmeticNs3758) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.val_le_lem_110 X n β.1 q ∧ (M.val_le_lem_110 X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.norm_le_lem_972 X n q β.1 / (S.X β.1).D (coreArithmeticDef_2488 M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (Place Ω F), ∃ D, IsCoreArithmeticExistsPred298 S M.sp D ∧ Disjoint D₀ D

def IsMatrixLinearNePred : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.convexMeasureDef_14 →
  x.nat_deg_exists_lem (cen M x) = 1 ∧ X.D (cen M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (cen M x) = 1 ∧
  M.red (M.sp x).1 (cen M x) = coreArithmeticDef_2488 M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.suppSumProdDef 0 h) →
    ∀ i, MatrixLinearExpansionNs b (x.mvpoly_poly_tot_deg_exists_lem (cen M x) i h) ((M.sp x).2.mvpoly_poly_tot_deg_exists_lem (coreArithmeticDef_2488 M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.val_le_lem_110 X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.suppSumProdDef (-(n * X.K y)) q) →
    ∀ i, MatrixLinearExpansionNs b (coeff_eq_lem_6 X n (cen M x) x i q) (IsCoreArithmeticEqPred1172 S n (coreArithmeticDef_2488 M) (M.sp x) i (M.norm_le_lem_972 X n q))

def IsMatrixLinearLePred144 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, IsIntegrableSubmoduleLogEqPred b d →
  Flat L b d → ConvexMeasureNs256 d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = coreArithmeticDef_2802 M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.val_le_lem_110 X n i q ≤ 1 → M.val_le_lem_110 X n i (sum_eq_lem_6 X n a q) ≤ 1 ∧
      M.norm_le_lem_972 X n (sum_eq_lem_6 X n a q) i = IsCoreArithmeticEqPred2178 S n (coreArithmeticDef_2802 M a) (M.norm_le_lem_972 X n q) i

def IsMatrixLinearMemPred90 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  IsCoreArithmeticMemPred6 S (coreArithmeticDef_2802 M a) M.sp D (coreArithmeticDef_2488 M) N ∧
  (∀ x ∈ D, MatrixLinearExpansionNs b (x.mvpoly_poly_tot_deg_exists_lem (cen M x) 1 (a (cen M x))) (IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) (M.sp x))) ∧
  ∀ β ∈ S.convexMeasureDef_14, ∀ c, IsCoreArithmeticEqPred2454 M β c →
    MatrixLinearExpansionNs b (d c / c) (IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β + IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) (S.matrix_linear_eq_lem_3368 β))

def IsSubmoduleExistsPred90 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def IsMatrixLinearExistsPred572 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, IsCoreArithmeticExistsPred298 S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, IsCoreArithmeticMemPred6 S f M.sp D (coreArithmeticDef_2488 M) N → (∀ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S f (coreArithmeticDef_2488 M) β + IsCoreArithmeticLePred472 S f (coreArithmeticDef_2488 M) (S.matrix_linear_eq_lem_3368 β) = 0) →
    ∃ w, CoreArithmeticNs524 (mvpoly_poly_val_exists_lem X w) D (cen M) N ∧ (∀ i, M.v i (mvpoly_poly_val_exists_lem X w (M.z i)) ≤ 1) ∧ coreArithmeticDef_2802 M (mvpoly_poly_val_exists_lem X w) = f

def IsCoreArithmeticLePred318 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, IsIntegrableSubmoduleLogEqPred b d → IsCoreArithmeticExistsPred298 S M.sp D →
  ∃ a N, Integral M b d a D N

def IsMatrixLinearExistsPred358 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.convexMeasureDef_14 →
  ∃ e, MatrixLinearDefsNs X n x (cen M x) e ∧ (∀ j i, M.val_le_lem_110 X n i (e j) ≤ 1) ∧
    IsCoreArithmeticMemPred38 S n (M.sp x) (coreArithmeticDef_2488 M) fun j => M.norm_le_lem_972 X n (e j)

def IsLinIndepSubmoduleLePred : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q → IsSubmodulePropPred L (fun j => M.norm_le_lem_972 X n (q j)) (S.CoreArithmeticStepNs2 n 0)

def IsMatrixLinearExistsPred122 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q → (∀ x ∈ D, MatrixLinearDefsNs X n x (cen M x) (e x) ∧ ∀ j i, M.val_le_lem_110 X n i (e x j) ≤ 1) →
    IsCoreArithmeticPropPred56 X n a D (cen M) N e q τ → ∃ l, MatrixLinearExpansionNs b τ l ∧
      IsCoreArithmeticPropPred50 S n (coreArithmeticDef_2802 M a) M.sp D (coreArithmeticDef_2488 M) N (fun x j => M.norm_le_lem_972 X n (e x j)) (fun j => M.norm_le_lem_972 X n (q j)) l

def IsSubmoduleDisjointExistsPred2 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ d (D₀ : Finset (Place Ω F))
  (ρ : S.CoreArithmeticNs3758 → L), IsIntegrableSubmoduleLogEqPred b d → Flat L b d → (∀ β ∈ S.convexMeasureDef_14, ∃ c, IsCoreArithmeticEqPred2454 M β c ∧ MatrixLinearExpansionNs b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place Ω F)) (N : ℕ) (σ : L), ConvexMeasureNs256 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      CoreArithmeticNs524 a D (cen M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q → ∃ τ, ConvexMeasureNs74 X n a D (cen M) N q τ ∧
          MatrixLinearExpansionNs b (4 * τ) ((matrixLinearDef_210 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.convexMeasureDef_14, ρ β)

def IsMatrixLinearLePred84 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, IsIntegrableSubmoduleLogEqPred b d → ConvexMeasureNs256 d a → ∀ q ∈ X.R 2 0,
  b (sumDef_80 X a q) ≤ IsAbsExistsPred188 X 2 b q ∧ (Flat L b d → S.convexMeasureDef_14 = ∅ → IsAbsExistsPred188 X 2 b q ≤ 1 → b (sumDef_80 X a q) < 1)

def IsSubmoduleExistsPred88 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.CoreArithmeticNs3170 b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ MatrixLinearNs1310 b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def MatrixLinearStruct80 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∀ (τ : Ω) (φ : ArtinGaloisDefsNs6 L t → ℚ), (∀ b, IsCoreArithmeticLtPred66 b τ (φ b)) →
    (∀ (b : ArtinGaloisDefsNs6 L t) ρ, IsCoreArithmeticLtPred66 b τ ρ → ρ = φ b) ∧ ConvexMeasureNs18 (fun b => (φ b : ℝ)) ∧ integrable_integral_eq_of_tendsto_lem (fun b => (φ b : ℝ)) = 0

def CoreArithmeticNs3258 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : ArtinGaloisDefsNs6 L t, ∃ u : Ω, IsIntegrableSubmoduleLogEqPred b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, matrixLinearDef_900 (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → IsCoreArithmeticLtPred66 b τ ρ

def CoreArithmeticNs2216 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), IsSubmodulePropPred Ω e (C.X.R n 0) → IsSubmodulePropPred Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L)
    (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M → S.IsMatrixLinearIffPred42 → ∃ ρ : ℚ, IsCoreArithmeticLtPred66 b τ ρ ∧
      (ρ : ℝ) = 13 * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν n b) e) - matrixLinearDef_210 n * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - matrixLinearDef_210 n) * M.matrix_linear_eq_lem_60

def IsMatrixLinearEqPred1800 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34
def IsMatrixLinearEqPred1264 : Prop := LinearRecurrenceNs64 → IsMatrixLinearExistsPred214
def IsMatrixLinearEqPred278 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52
def IsMatrixLinearEqPred674 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsMatrixLinearIffPred90
def IsMatrixLinearEqPred1242 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearEqZeroPred40 → IsMatrixLinearIffPred90 → IsMatrixLinearExistsPred278
def IsMatrixLinearEqPred1422 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsSubmoduleExistsPred78
def IsMatrixLinearEqPred1012 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsMatrixLinearLtPred60
def IsCoreArithmeticEqPred2288 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearLtPred60 → IsMatrixLinearExistsPred278 → CoreArithmeticNs152
def PolynomialRingsNs720 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixDetAbsExistsPred10 → ArtinGaloisNs748
def IsMatrixLinearEqPred884 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsSumMemPred6
def IsMatrixLinearEqPred1720 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsSumMemPred6 → IsMatrixLinearExistsPred536
def IsMatrixLinearEqPred382 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsSumMemPred6 → IsMatrixLinearExistsPred18
def IsMatrixLinearEqPred694 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsSumMemPred6 → IsMatrixLinearExistsPred416
def IsMatrixLinearEqPred752 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsSumMemPred6 → IsMatrixLinearExistsPred536 → IsMatrixLinearExistsPred18 → IsMatrixLinearExistsPred416 → MatrixLinearStruct8
def IsMatrixLinearEqPred1812 : Prop := IsMatrixLinearIffPred90 → MatrixLinearStruct56
def IsMatrixLinearEqPred1554 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → MatrixLinearStruct52
def IsMatrixLinearEqPred1960 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearEqZeroPred40 → MatrixLinearStruct56 → MatrixLinearStruct52 → SumStruct142
def IsMatrixLinearEqPred448 : Prop := LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLePred12
def IsMatrixLinearEqPred1234 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLePred12 → IsMatrixLinearNePred
def IsMatrixLinearEqPred1600 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearExistsPred214 → IsMatrixLePred12 → IsMatrixLinearLePred144
def IsMatrixLinearEqPred174 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsMatrixLePred12 → IsMatrixLinearNePred → IsMatrixLinearLePred144 → IsMatrixLinearMemPred90
def IsMatrixLinearEqPred74 : Prop := DegStruct10 → IsSubmoduleExistsPred90
def IsMatrixLinearEqPred394 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → FinrankSumStruct12 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsMatrixLePred12 →
  IsMatrixLinearNePred → IsMatrixLinearExistsPred572
def IsMatrixLinearEqPred1668 : Prop := LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsMatrixLePred12 → IsMatrixLinearNePred → IsMatrixLinearMemPred90 → IsSubmoduleExistsPred90 → IsMatrixLinearExistsPred572 →
  IsCoreArithmeticLePred318
def IsMatrixLinearEqPred476 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → FinrankSumStruct12 → IsMatrixLinearIffPred34 → IsMatrixLePred12 → IsMatrixLinearNePred → IsMatrixLinearExistsPred358
def IsMatrixLinearEqPred804 : Prop := CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLePred12 → IsLinIndepSubmoduleLePred
def IsMatrixLinearEqPred1944 : Prop := LinearRecurrenceNs64 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsMatrixLePred12 → IsMatrixLinearNePred → IsMatrixLinearLePred144 → IsMatrixLinearMemPred90 → IsMatrixLinearExistsPred122
def IsMatrixLinearEqPred1108 : Prop := IsSubmoduleExistsPred78 → SumStruct142 → IsMatrixLePred12 → IsMatrixLinearMemPred90 → IsCoreArithmeticLePred318 → IsMatrixLinearExistsPred358 → IsLinIndepSubmoduleLePred → IsMatrixLinearExistsPred122 →
  IsSubmoduleDisjointExistsPred2
def IsMatrixLinearEqPred758 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsSumMemPred6 → IsMatrixLinearExistsPred536 → IsMatrixLePred12 → IsMatrixLinearNePred →
  IsMatrixLinearLePred144 → IsMatrixLinearMemPred90 → IsCoreArithmeticLePred318 → IsMatrixLinearLePred84
def IsMatrixLinearEqPred728 : Prop := LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsLinIndepSubmoduleExistsPred6 → IsSubmoduleExistsPred88
def IsMatrixLinearEqPred1224 : Prop := LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3874
def IsMatrixLinearEqPred1818 : Prop := DegStruct10 → IsMatrixLinearExistsPred186 → MatrixLinearStruct8 → CoreArithmeticNs3874 → IsMatrixLinearLePred84 → IsSubmoduleExistsPred88 → IsMatrixLinearEqZeroPred38
def IsMatrixLinearEqPred1594 : Prop := LinearRecurrenceNs64 → DegStruct10 → MatrixLinearStruct80
def IsMatrixLinearEqPred668 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs3874 → CoreArithmeticNs3258
def IsMatrixLinearEqPred518 : Prop := LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearExistsPred214 → IsMatrixLinearExistsPred52 → IsSubmoduleExistsPred78 → CoreArithmeticNs152 →
  ArtinGaloisNs748 → IsSubmoduleDisjointExistsPred2 → CoreArithmeticNs3258 → CoreArithmeticNs2216
def IsMatrixLinearEqPred1770 : Prop := DegStruct10 → IsMatrixLinearExistsPred14 → IsLinIndepSubmoduleExistsPred6 → MatrixLinearStruct80 → CoreArithmeticNs2216 → IsMatrixLinearEqPred1982

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
