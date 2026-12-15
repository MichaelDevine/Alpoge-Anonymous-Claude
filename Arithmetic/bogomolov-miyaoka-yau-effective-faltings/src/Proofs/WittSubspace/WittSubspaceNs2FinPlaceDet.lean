import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K]
  [Algebra ArtinGaloisStruct462 K] {n N : ℕ} (C : Plane F K n) (X : Frame ArtinGaloisStruct462 K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure FinPlaceDetStruct : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : ArtinGaloisStruct462 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    IsPolyNormIntegralLePred C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue ArtinGaloisStruct462 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    IsArtinGaloisPropPred20 V v' → IsFinPlaceExistsPred6 X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def convex_measure_eq_lem_7024 : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def CoreArithmeticNs3442 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (y : ℝ) : Prop := (2 * g - 2) * artin_galois_exists_lem_16 v b u r ≤ y ∨
  v (N₀.factorial : ArtinGaloisStruct462) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ CoreArithmeticNs156 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + artin_galois_exists_lem_16 v b u r - artin_galois_exists_lem_16 v b u 1) + 3 * ν * tau_2 v (up q) ≤ y

def CoreArithmeticNs1004 (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def IsFinrankEqPred10 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame ArtinGaloisStruct462 K) (b : Fin s → ArtinGaloisStruct462)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), ConvexMeasurePermNs C g n₀ n₁ N₀ X b e A₀ → MatrixLinearStruct222 C X b N₀ ∧
    CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def IsWittSubspaceEqPred356 : Prop := WittSubspaceNs188 → IsFinrankEqPred10

def IsMatrixDetSumLePred : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) ArtinGaloisStruct462) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : Place ArtinGaloisStruct462 K), Q.suppSumProdDef 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 X.x) →
    v γ.det * wittSubspaceDef_946 v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * wittSubspaceDef_946 v X b m f Q ≤ A ^ r)
def IsWittSubspaceEqPred1202 : Prop := LinearRecurrenceNs64 → IsSumProdExistsPred10 → IsMatrixDetSumLePred

def IsInfPlaceFinPlaceMatrixExistsPred : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => FinPlaceStruct2 fun E _ _ _ =>
  FinPlaceStruct2 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  ArtinGaloisNs846 E ≤ ArtinGaloisNs846 E' → MatrixLinearStruct222 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → FinPlaceDetStruct C X m f γ γ' → ∃ l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 Y.x) →
      Real.exp (l v) * wittSubspaceDef_946 v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (convex_measure_eq_lem_7024 γ γ' / finrank ℚ E - A) ≤ T.matrix_linear_eq_lem_60 l
def IsWittSubspaceEqPred1020 : Prop := WittSubspaceNs188 → MatrixLinearStruct278 → IsMatrixDetSumLePred → IsInfPlaceFinPlaceMatrixExistsPred

def IsFinPlaceFinrankExistsPred4 : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : WittSubspaceNs14 F)
  (X : Frame ArtinGaloisStruct462 K) (s r g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), MatrixLinearStruct222 C X b N₀ → MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    CoreArithmeticNs1004 g n₀ n₁ c q (A * (B + ht b + IsSumLtPred F + 1)) ∧ ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → CoreArithmeticNs3442 X g n₀ n₁ N₀ b u e c q v
        (t * (R l * val_iff_lem_8 l + (2 * g - 2) * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l N₀.factorial))))
def IsWittSubspaceEqPred964 : Prop := WittSubspaceNs188 → WittSubspaceStruct314 → IsFinPlaceFinrankExistsPred2 → IsFinPlaceFinrankExistsPred4

def IsFinPlaceFinrankLogExistsPred2 : Prop := FinPlaceStruct2 fun F _ _ _ => FinPlaceStruct2 fun E _ _ _ => ∀ (P : WittSubspaceNs14 F) (T : Ext E) (D : Below F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * val_iff_lem_8 (D.fin v) + χ * (P.matrix_linear_ne_zero_lem_412 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.matrix_linear_eq_lem_60 y ≤ finrank ℚ E * ((R.sum (fun l k => k * val_iff_lem_8 l) + χ * IsSumLtPred F) / finrank ℚ F + χ * Real.log n + a)
def IsWittSubspaceEqPred1186 : Prop := WittSubspaceNs188 → IsFinPlaceFinrankLogExistsPred2

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C =>
  FinPlaceStruct2 fun E _ _ _ => ∀ (X Y : Frame ArtinGaloisStruct462 K) (n₀ n₁ s r : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → finrank ℚ F ≤ d →
  genus ArtinGaloisStruct462 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.WittSubspaceNs42 F X.x → ConvexMeasurePermNs C g n₀ n₁ N₀ Y b e A₀ →
  MatrixLinearNs2602 F b u η → IsMatrixLinearExistsPred40 g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span ArtinGaloisStruct462 (.range f) = X.R m 0 →
  FinPlaceDetStruct C X m f γ γ' → convex_measure_eq_lem_7024 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2) * IsSumLtPred F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + IsSumLtPred F + 1))
def IsArtinGaloisEqPred580 : Prop := WittSubspaceNs188 → WittSubspaceStruct314 → MatrixLinearStruct278 → IsFinrankEqPred10 → IsInfPlaceFinPlaceMatrixExistsPred → IsFinPlaceFinrankExistsPred4 → IsFinPlaceFinrankLogExistsPred2 → Core

end Arithmetic2.Parshin.WittSubspaceNs2
