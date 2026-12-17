import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F aux_sym_7787] [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K]
  [Algebra aux_sym_7787 K] {n N : ℕ} (C : AuxNs1909 F K n) (X : Frame aux_sym_7787 K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure norm_aux : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : aux_sym_7787 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    integralPolyTraceDef C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue aux_sym_7787 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    algHomDef_30 V v' → auxDef_7111 X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def aux_sym_10069 : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def AuxNs5885 (v : AbsoluteValue aux_sym_7787 ℝ) (y : ℝ) : Prop := (2 * g - 2) * aux_sym_308 v b u r ≤ y ∨
  v (N₀.factorial : aux_sym_7787) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ AuxNs306 v X b n₀ n₁ (aux_sym_192 e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + aux_sym_308 v b u r - aux_sym_308 v b u 1) + 3 * ν * aux_sym_358 v (up q) ≤ y

def AuxNs1833 (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ aux_decl_303 n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def finrankDef_26 : Prop := numberFieldDef_40 fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame aux_sym_7787 K) (b : Fin s → aux_sym_7787)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), aux_sym_270 C g n₀ n₁ N₀ X b e A₀ → AuxStruct207 C X b N₀ ∧
    AuxNs458 F X b (aux_decl_303 n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def auxDef_3036 : Prop := AuxNs1230 → finrankDef_26

def matrixDetSumDef_15 : Prop := auxDef_5274 fun K _ _ X _ b => ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) aux_sym_7787) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : aux_sym_9762 aux_sym_7787 K), Q.aux_decl_218 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 X.x) →
    v γ.det * det_aux v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * det_aux v X b m f Q ≤ A ^ r)
def auxDef_10578 : Prop := AuxNs2638 → finsetEvalSumDef_2 → matrixDetSumDef_15

def finrankDef : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, numberFieldDef_40 fun _ K _ _ _ _ _ _ C => numberFieldDef_25 fun E _ _ _ =>
  numberFieldDef_25 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  AuxStruct101 E ≤ AuxStruct101 E' → AuxStruct207 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → norm_aux C X m f γ γ' → ∃ l : AbsoluteValue aux_sym_7787 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 Y.x) →
      Real.exp (l v) * det_aux v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (aux_sym_10069 γ γ' / finrank ℚ E - A) ≤ T.aux_sym_134 l
def auxDef_9008 : Prop := AuxNs1230 → AuxStruct260 → matrixDetSumDef_15 → finrankDef

def placeMatrixFinrankDef_2 : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ numberFieldDef_40 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : AuxNs72 F)
  (X : Frame aux_sym_7787 K) (s r g n₀ n₁ : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), AuxStruct207 C X b N₀ → AuxNs6129 F b u η → aux_sym_2928 aux_sym_7787 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)) →
  AuxNs458 F X b (aux_decl_303 n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, auxDef_2616 C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    AuxNs1833 g n₀ n₁ c q (A * (B + ht b + aux_decl_142 F + 1)) ∧ ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → AuxNs5885 X g n₀ n₁ N₀ b u e c q v
        (t * (R l * aux_sym_225 l + (2 * g - 2) * (P.aux_sym_5212 l - Real.log (l N₀.factorial))))
def auxDef_8548 : Prop := AuxNs1230 → AuxStruct317 → auxDef_3403 → placeMatrixFinrankDef_2

def placeFinrankLogDef_4 : Prop := numberFieldDef_25 fun F _ _ _ => numberFieldDef_25 fun E _ _ _ => ∀ (P : AuxNs72 F) (T : Ext E) (D : AuxNs1162 F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue aux_sym_7787 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * aux_sym_225 (D.fin v) + χ * (P.aux_sym_5212 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.aux_sym_134 y ≤ finrank ℚ E * ((R.sum (fun l k => k * aux_sym_225 l) + χ * aux_decl_142 F) / finrank ℚ F + χ * Real.log n + a)
def auxDef_10468 : Prop := AuxNs1230 → placeFinrankLogDef_4

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, numberFieldDef_40 fun F K _ _ _ _ _ _ C =>
  numberFieldDef_25 fun E _ _ _ => ∀ (X Y : Frame aux_sym_7787 K) (n₀ n₁ s r : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), AuxStruct101 F ≤ AuxStruct101 E → finrank ℚ F ≤ d →
  aux_sym_2928 aux_sym_7787 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.AuxNs243 F X.x → aux_sym_270 C g n₀ n₁ N₀ Y b e A₀ →
  AuxNs6129 F b u η → numberFieldFinrankFinsetDef_5 g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, auxDef_2616 C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span aux_sym_7787 (.range f) = X.R m 0 →
  norm_aux C X m f γ γ' → aux_sym_10069 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2) * aux_decl_142 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + aux_decl_142 F + 1))
def auxDef_3559 : Prop := AuxNs1230 → AuxStruct317 → AuxStruct260 → finrankDef_26 → finrankDef → placeMatrixFinrankDef_2 → placeFinrankLogDef_4 → Core

end aux_sym_5167.AuxNs6225.AuxNs9
