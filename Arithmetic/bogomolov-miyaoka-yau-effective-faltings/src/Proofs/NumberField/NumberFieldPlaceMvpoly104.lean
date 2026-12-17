import Proofs.Valuation.ValuationDerivationLinearMap
import Proofs.NumberField.NumberFieldPlaceMvpoly85

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9
open scoped Classical

abbrev AuxNs75 (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace AuxNs75

variable {g J : ℕ} (κ : AuxNs75 g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def aux_sym_2102 : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem aux_le_lem_5012 : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem aux_lt_lem_22 (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem aux_sym_2600 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem aux_le_lem_980 : 0 ≤ κ.α := by unfold α; positivity

theorem aux_sym_2839 : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem aux_le_lem_7300 : 0 ≤ κ.z := by unfold z; positivity

end AuxNs75

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def auxDef_643 (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : AuxNs75 g J) (θ : ℝ), 0 ≤ θ ∧
  AuxNs306 v X b n₀ n₁ G q κ.ν u 0 θ ∧ AuxNs5263 v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (aux_sym_308 v b u 1 - κ.α * aux_sym_358 v q) + aux_sym_308 v b u r - aux_sym_308 v b u 1) + 3 * κ.z * aux_sym_358 v q ≤ y

structure aux_decl_607 (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, AuxNs985 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, AuxNs985 v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ} (C : AuxNs1909 F K n)

def numberFieldMatrixDetDef_28 (g n₀ n₁ N₀ J m : ℕ) (X : Frame aux_sym_7787 K) {s : ℕ} (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → aux_sym_7787) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span aux_sym_7787 (.range f) = X.R m 0 → ∃ Z : Finset aux_sym_7787, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E aux_sym_7787] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue aux_sym_7787 ℝ → ℝ), (∀ a ∈ Z, AuxStruct101 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ aux_decl_303 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 X.x) →
    Real.exp (l v) * det_aux v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * aux_sym_308 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * aux_sym_308 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : aux_sym_7787) = 1 ∧ ∃ ν : Fin g,
    auxDef_643 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.aux_sym_134 l ≤ m * (m - 1) / 2 * T.aux_sym_134 y + finrank ℚ E * (A + ε * h)

def numberFieldMvpolyDef_4 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
    ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      aux_sym_270 C g n₀ n₁ N₀ X b e A₀ ∧ aux_sym_3661 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p b u → ∀ ε > 0,
        numberFieldMatrixDetDef_28 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame aux_sym_7787 K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def submoduleAlgHomFinsetDef (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span aux_sym_7787 (.range (G w)) = X.R w 0 ∧ ∀ j, C.AuxNs243 F (G w j)) ∧
  ∀ v : AbsoluteValue aux_sym_7787 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → aux_sym_7787) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, algHomDef_30 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, algHomDef_30 V v → ∃ θ, θ ≠ 0 ∧ auxDef_7111 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.AuxNs243 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap aux_sym_7787 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → auxDef_7111 X V.nonunits 2 (G 2 j))

theorem aux_iff_lem_1388 : auxDef_2616 C X g l ν ↔ ∃ G, submoduleAlgHomFinsetDef C X g l ν G := Iff.rfl

def auxDef_4647 (m : ℕ → ℕ) : Prop := ∃ G, submoduleAlgHomFinsetDef C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue aux_sym_7787 ℝ), AuxNs9.AuxNs4698 v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    aux_decl_607 v X n₀ n₁ G (up q) ν m

def AuxNs1701 (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : AuxNs75 g J, auxDef_4647 C X g l κ.ν κ.m ∧ κ.aux_sym_2102 ≤ y

end

def numberFieldPlaceMatrixDef_25 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
    (C : AuxNs1909 F K n), finrank ℚ F ≤ d → aux_sym_2928 aux_sym_7787 K = g → ∃ (Y : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ),
      AuxStruct207 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ aux_sym_3661 Y b g ((N₀ + 1) ^ 2) V ∧ numberFieldDef_25 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          AuxStruct101 F ≤ AuxStruct101 E → (∀ l, AuxNs1701 C Y g l J (R l)) →
          LinearIndependent aux_sym_7787 f → Submodule.span aux_sym_7787 (.range f) = Y.R m 0 → norm_aux C Y m f γ γ' →
            aux_sym_10069 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2 + ε) * aux_decl_142 F) / finrank ℚ F + ε * C.H) + A)

end aux_sym_5167.AuxNs6225
