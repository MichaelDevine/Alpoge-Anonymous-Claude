import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22
import Proofs.MvPolynomial.MvpolyPolyFinrank19
import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3
import Proofs.Matrix.MatrixDetLog3

noncomputable section

set_option linter.unusedVariables false

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open AuxNs6225.aux_sym_170 (detISupProdDef auxDef_245 aux_sym_10587)
open scoped Classical

structure aux_decl_471 : Prop where
  defs : MvpolyComplexAevalStruct
  aux_sym_8752 : MvpolyMatrixDetStruct2
  fld_2709 : complexDef_638
  aux_sym_7568 : auxDef_4562
  form : auxDef_1008
  aux_sym_3472 : mvpolyAlgHomAevalDef_30
  aux_sym_5331 : MvpolyComplexCoeffStruct
  fn : SubmoduleLinIndepComplexStruct
  pl : SubmoduleComplexSumStruct
  cur : MvpolyComplexAevalStruct2
  alg : aux_decl_1014
  mon : aux_decl_504
  trop : aux_decl_838
  height : auxDef_8351
  clear : auxDef_132
  transfer : AuxNs228

structure AuxStruct3 : Prop where
  aux_sym_6199 : AuxStruct41
  aux_sym_3263 : auxDef_12150
  val : Val.AuxNs263
  place : AuxNs9.AuxNs1230
  term : aux_sym_170.AuxNs263
  aux_sym_10485 : AuxNs96.AuxNs263

instance : AuxNs32 AuxNs38 := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs400 {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def auxDef_12222 (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev AuxNs5070 (g n₀ n₁ : ℕ) : Type := Σ w : aux_decl_303 n₀ n₁, Fin (dim g w)

structure aux_decl_755 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : AuxNs4528 Γ C
  x : AuxNs3672 Γ C fun π x => (X π x).x
  card : AuxNs5212 s
  aux_sym_8060 : AuxNs3301 Γ (fun π => Fin (s π)) b

structure aux_decl_592 : Prop where
  model {Γ : AuxStruct121} {C} {n : Γ.P → ℕ} {a} : AuxNs4528 Γ C → AuxNs5212 n → AuxNs3301 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    AuxNs111 Γ fun π x => AuxNs400 (a π x) (C π x).z
  branch {Γ C X s b} : aux_decl_755 Γ C X s b → AuxNs111 Γ fun π x => AuxNs364 (X π x) (b π x)
  exact {Γ : AuxStruct121} {C X s b} {N : Γ.P → ℕ} : aux_decl_755 Γ C X s b → AuxNs5212 N → AuxNs111 Γ fun π x => auxDef_12222 (N π) (X π x) (b π x)
  aux_sym_7090 {Γ : AuxStruct121} {C X s b} {L M : Γ.P → ℕ} {Q} : aux_decl_755 Γ C X s b → AuxNs5212 L → AuxNs5212 M →
    AuxNs6653 Γ C (fun π => Fin (M π)) Q → AuxNs111 Γ fun π x => Set.range (Q π x) = aux_sym_7090 (X π x) (b π x) (L π)
  aux_sym_3124 {Γ : AuxStruct121} {C X s b} {w L : Γ.P → ℕ} : aux_decl_755 Γ C X s b → AuxNs5212 L →
    AuxNs111 Γ fun π x => AuxNs3805 (X π x) (s π) (w π) (L π)
  basis {Γ : AuxStruct121} {C X s b} {w r : Γ.P → ℕ} {f} : aux_decl_755 Γ C X s b → AuxNs5212 w → AuxNs5212 r →
    AuxNs5427 Γ C (fun π => Fin (r π)) f → AuxNs111 Γ fun π x => AuxNs146 (X π x) (w π) (f π x)
  pair {Γ : AuxStruct121} {C X s b u φ} : aux_decl_755 Γ C X s b → AuxNs3301 Γ (fun π => Fin (s π)) u → AuxNs3672 Γ C φ →
    (∀ π x, AuxNs364 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → AuxNs3931 Γ fun π x => aux_sym_352 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : AuxStruct121} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    aux_decl_755 Γ C X s b → AuxNs5212 g → AuxNs5212 n₀ → AuxNs5212 n₁ → AuxNs5212 N →
    (AuxNs5427 Γ C (fun π => AuxNs5070 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      AuxNs111 Γ fun π x => AuxNs177 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  aux_sym_9617 {Γ : AuxStruct121} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (AuxNs5070 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : AuxNs4528 Γ C → AuxNs5212 s →
    AuxNs3301 Γ (fun π => Fin (s π)) b → AuxNs5212 g → AuxNs5212 n₀ → AuxNs5212 n₁ → AuxNs5212 N → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.aux_decl_235 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.aux_decl_235 C π x).K),
      (AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => (X π x).x) → (AuxNs5427 Γ' (ρ.aux_decl_235 C)
        (fun π => AuxNs5070 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, AuxNs177 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.aux_decl_235 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → AuxNs111 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      AuxNs111 Γ fun π x => ∃ X e, AuxNs177 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  aux_sym_3390 {Γ : AuxStruct121} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : AuxNs5212 s → AuxNs5212 r → AuxNs5212 n' → AuxNs5212 a →
    (∀ π j, aux_sym_5460 (p π j) ≤ a π) → AuxNs3301 Γ (fun π => Fin (s π)) b →
    (AuxNs3301 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → AuxNs111 Γ fun π x => mvpolyLinIndepAevalDef (p π) (b π x) (u π x)

def AuxNs324 : Prop := aux_sym_9420 fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | auxDef_12222 N X b}.Countable ∧ ∀ b : Fin s → k, {f : AuxNs5070 g n₀ n₁ → K |
      ∃ e, AuxNs177 g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def AuxNs6802 : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, AuxNs5212 c ∧ ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) aux_sym_7787) (g n n₀ n₁ N : ℕ), AuxNs2369.AuxNs3650 n z G → aux_sym_2928 aux_sym_7787 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787)
    (e : ∀ w, Fin (dim g w) → K), auxDef_12222 N X b ∧ AuxNs177 g n₀ n₁ N N z X b e

def auxDef_12389 : Prop := Val.auxDef_7365 fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * aux_sym_377 X,
  ∃ Q : Fin M → aux_sym_9762 k K, Set.range Q = aux_sym_7090 X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (z : Fin 2 → K) (X : Frame aux_sym_7787 K),
  adjoin aux_sym_7787 (Set.range z) = ⊤ → ∃ (σ : aux_sym_7787 →+* ℂ) (C : AuxNs3853) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : aux_sym_9762 aux_sym_7787 K → aux_sym_9762 ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    AuxNs6770 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    aux_sym_2941 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → aux_sym_7787), AuxNs400 a z → AuxNs400 (σ ∘ a) C.z ∧ C.AuxNs6552 (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → aux_sym_7787), auxDef_12222 N X b → auxDef_12222 N X' (σ ∘ b)

def matrixDef_182 : Prop := ∀ (P : Type) [AuxNs32 P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : AuxNs147 (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, AuxNs147 (V π) → J π → ℝ), AuxNs5212 r → AuxNs1384 J →
  (auxDef_8058 (fun π => Fin (r π) × J π) fun _ _ ρ j => aux_sym_9507 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (auxDef_8058 J fun _ _ ρ j => aux_sym_87 (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (aux_sym_87 V fun π τ => detISupProdDef τ.v (A π τ) (ω π τ)) ∧ (aux_sym_87 V fun π τ => auxDef_245 τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : AuxNs147 (V π)), Fin (r π) → τ.k, auxDef_8412 V (fun π => Fin (r π)) p →
        aux_sym_87 V fun π τ => aux_sym_10587 τ.v (A π τ) (ω π τ) (p π τ)

def auxDef_3977 : Prop := ∀ (P : Type) [AuxNs32 P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), AuxNs5212 s → AuxNs5212 w →
    aux_sym_87 V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def auxDef_581 : Prop := ∀ (P : Type) [AuxNs32 P] (V : P → Type) (S : P → AuxNs38) (z : ∀ π, aux_sym_25 (V π) (S π)) (J : P → ℕ),
  AuxNs5212 S → AuxNs5212 J → AuxNs3956 V fun π τ => ((z π).map τ.φ).auxDef_11054 (J π) τ.v

def auxDef_13817 : Prop := ∀ (P : Type) [AuxNs32 P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, AuxNs1402.AuxNs77.aux_sym_2427 (V π) (g π) (s π) (M π)), AuxNs5212 g → AuxNs5212 s → AuxNs5212 M →
    (AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_3360 τ.v) ∧ (AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_5474 τ.v) ∧
      AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_204 τ.v

def auxDef_10112 : Prop := AuxStruct3 → aux_decl_471 → aux_decl_592
def auxDef_403 : Prop := AuxStruct3 → aux_decl_471 → AuxNs324
def auxDef_9084 : Prop := AuxStruct3 → aux_decl_471 → aux_decl_592 → Lift → AuxNs6802
def auxDef_923 : Prop := AuxStruct3 → aux_decl_471 → auxDef_12389
def AuxNs3760 : Prop := AuxStruct3 → Lift
def auxDef_9716 : Prop := aux_decl_1014 → aux_decl_504 → matrixDef_182 ∧ auxDef_3977
def auxDef_5435 : Prop := aux_decl_1014 → aux_decl_504 → aux_decl_838 → matrixDef_182 → auxDef_3977 → auxDef_581
def auxDef_6214 : Prop := aux_decl_1014 → aux_decl_504 → aux_decl_838 → matrixDef_182 → auxDef_3977 → auxDef_13817
def auxDef_1325 : Prop := AuxStruct3 → aux_decl_471 → aux_decl_592 → AuxNs324 → AuxNs6802 → auxDef_12389 → Lift → matrixDef_182 → auxDef_3977 → AuxStruct29.AuxNs1044
def auxDef_10303 : Prop := AuxStruct3 → aux_decl_471 → auxDef_5254 → derivationLinearMapAlgHomDef → aux_decl_592 → AuxNs324 → auxDef_12389 → Lift → auxDef_581 →
  AuxStruct29.aux_sym_4585.AuxNs5350
def auxDef_11564 : Prop := AuxStruct3 → aux_decl_471 → auxDef_9735 → AuxNs1402.auxDef_11391 → AuxNs1402.AuxNs1902 → AuxNs1402.AuxNs73 → aux_decl_592 → AuxNs324 → auxDef_12389 → Lift →
  auxDef_13817 → AuxStruct29.AuxNs1044 → AuxNs1402.AuxNs1238

end aux_sym_5167.aux_sym_7037
