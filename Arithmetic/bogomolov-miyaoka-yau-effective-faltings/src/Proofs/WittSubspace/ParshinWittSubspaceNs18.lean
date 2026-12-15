import Proofs.CoreArithmetic.ParshinAbsExistsPred42
import Proofs.WittSubspace.ParshinWittSubspaceExists

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2
open scoped Classical

abbrev WittSubspaceNs18 (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace WittSubspaceNs18

variable {g J : ℕ} (κ : WittSubspaceNs18 g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def combinatorics_graph_le_lem_538 : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem core_arithmetic_le_lem_3252 : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem matrix_linear_lt_lem_4 (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem combinatorics_graph_le_lem_680 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem witt_subspace_le_lem_100 : 0 ≤ κ.α := by unfold α; positivity

theorem witt_subspace_le_lem_304 : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem witt_subspace_le_lem_940 : 0 ≤ κ.z := by unfold z; positivity

end WittSubspaceNs18

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def IsWittSubspaceExistsPred22 (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : WittSubspaceNs18 g J) (θ : ℝ), 0 ≤ θ ∧
  CoreArithmeticNs156 v X b n₀ n₁ G q κ.ν u 0 θ ∧ MatrixLinearReductionNs v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (artin_galois_exists_lem_16 v b u 1 - κ.α * tau_2 v q) + artin_galois_exists_lem_16 v b u r - artin_galois_exists_lem_16 v b u 1) + 3 * κ.z * tau_2 v q ≤ y

structure IsMatrixLinearPropPred40 (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, ConvexMeasureNs240 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} (C : Plane F K n)

def IsWittSubspacePropPred58 (g n₀ n₁ N₀ J m : ℕ) (X : Frame ArtinGaloisStruct462 K) {s : ℕ} (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → ArtinGaloisStruct462) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span ArtinGaloisStruct462 (.range f) = X.R m 0 → ∃ Z : Finset ArtinGaloisStruct462, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E ArtinGaloisStruct462] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ), (∀ a ∈ Z, ArtinGaloisNs846 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → Place ArtinGaloisStruct462 K, (∀ j, (Q j).suppSumProdDef 0 X.x) →
    Real.exp (l v) * wittSubspaceDef_946 v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * artin_galois_exists_lem_16 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * artin_galois_exists_lem_16 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : ArtinGaloisStruct462) = 1 ∧ ∃ ν : Fin g,
    IsWittSubspaceExistsPred22 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.matrix_linear_eq_lem_60 l ≤ m * (m - 1) / 2 * T.matrix_linear_eq_lem_60 y + finrank ℚ E * (A + ε * h)

def IsMvpolyPolyExistsPred52 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : Plane F K n), genus ArtinGaloisStruct462 K = g →
    ∃ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      ConvexMeasurePermNs C g n₀ n₁ N₀ X b e A₀ ∧ WittSubspaceLawsNs2 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p b u → ∀ ε > 0,
        IsWittSubspacePropPred58 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame ArtinGaloisStruct462 K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def IsSubmoduleSumIffPred2 (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span ArtinGaloisStruct462 (.range (G w)) = X.R w 0 ∧ ∀ j, C.WittSubspaceNs42 F (G w j)) ∧
  ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → ArtinGaloisStruct462) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, IsArtinGaloisPropPred20 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, IsArtinGaloisPropPred20 V v → ∃ θ, θ ≠ 0 ∧ IsFinPlaceExistsPred6 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.WittSubspaceNs42 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap ArtinGaloisStruct462 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → IsFinPlaceExistsPred6 X V.nonunits 2 (G 2 j))

theorem witt_subspace_iff_lem_94 : IsSubmoduleSumFinPlaceIffPred C X g l ν ↔ ∃ G, IsSubmoduleSumIffPred2 C X g l ν G := Iff.rfl

def IsWittSubspaceExistsPred110 (m : ℕ → ℕ) : Prop := ∃ G, IsSubmoduleSumIffPred2 C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue ArtinGaloisStruct462 ℝ), WittSubspaceNs2.WittSubspaceWeightNs2 v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    IsMatrixLinearPropPred40 v X n₀ n₁ G (up q) ν m

def CoreArithmeticNs928 (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : WittSubspaceNs18 g J, IsWittSubspaceExistsPred110 C X g l κ.ν κ.m ∧ κ.combinatorics_graph_le_lem_538 ≤ y

end

def IsFinPlaceFinrankExistsPred10 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
    (C : Plane F K n), finrank ℚ F ≤ d → genus ArtinGaloisStruct462 K = g → ∃ (Y : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ),
      MatrixLinearStruct222 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ WittSubspaceLawsNs2 Y b g ((N₀ + 1) ^ 2) V ∧ FinPlaceStruct2 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → (∀ l, CoreArithmeticNs928 C Y g l J (R l)) →
          LinearIndependent ArtinGaloisStruct462 f → Submodule.span ArtinGaloisStruct462 (.range f) = Y.R m 0 → FinPlaceDetStruct C Y m f γ γ' →
            convex_measure_eq_lem_7024 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2 + ε) * IsSumLtPred F) / finrank ℚ F + ε * C.H) + A)

end Arithmetic2.Parshin
