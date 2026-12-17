module
public import Proofs.NumberField.NumberFieldMvpolyMatrix57
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [h_step_16048 : Fintype σ]
  [h_step_25465 : DecidableEq σ]
  [h_step_16792 : Fintype ν]
  [h_step_45736 : DecidableEq ν]
  [h_step_27452 : Fintype B]
  [h_step_43027 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.h_step_16048 System.h_step_25465 System.h_step_16792 System.h_step_45736 System.h_step_27452 System.h_step_43027

namespace System
variable (S : System)

def AuxNs327 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def aux_decl_650 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) + ε * ∑ b, numberFieldDef_113 S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def aux_sym_6190 {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ aux_sym_270 (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def AuxNs203 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v →
    S.aux_sym_6190 e x ∨ logHeight (S.aux_decl_650 v) ≤ S.rhs ε C x

def auxDef_12805 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def auxDef_3065 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def AuxNs1022 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v →
    S.auxDef_3065 lead x → S.aux_sym_6190 e x ∨ logHeight (S.aux_decl_650 v) ≤ S.rhs ε C x

abbrev aux_sym_311 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def aux_sym_8902 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.aux_sym_311 lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def matrixDetDef_8 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.aux_sym_311 lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.aux_sym_8902 lead x k t).det

structure AuxNs400 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  aux_sym_9662 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  aux_sym_8284 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.aux_sym_311 lead
  dual : ∀ j s, P.aux_sym_1508 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def AuxNs400.gen {S : System} {lead : S.B → S.σ} (M : S.AuxNs400 lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def AuxNs116 (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.AuxNs400 lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ aux_sym_270 (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : AuxStruct13 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def AuxNs836 : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.AuxNs203 ε e C) → AuxNs417

def AuxNs4754 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.auxDef_12805 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.AuxNs1022 lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.AuxNs203 ε e C

def auxDef_6606 : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.AuxNs327 x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def AuxNs4726 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead →
  ∃ (k : ℕ) (M : Fin k → S.AuxNs400 lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def AuxNs995 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → ∀ (M : S.AuxNs400 lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ aux_sym_270 (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : AuxStruct13 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def auxDef_2279 : Prop := AuxNs4726 → AuxNs995 → ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → S.AuxNs116 lead

def numberFieldPlaceFinrankDef_68 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v →
    S.auxDef_3065 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (a w) t ≠ 0) ∧
      (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (b w) t ≠ 0) ∧
      logHeight (S.aux_decl_650 v) ≤ aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b +
        ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) + c * finrank ℚ F

def numberFieldPlaceFinrankDef_23 : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.AuxNs400 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : AuxStruct13 M.P.K F), S.AuxNs327 x v → S.auxDef_3065 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (a w) t ≠ 0) →
        (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (b w) t ≠ 0) →
        aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def auxDef_1236 : Prop := numberFieldFinrankFinsetDef_17 Set.univ (fun C L => C * (1 + L)) → numberFieldPlaceFinrankDef_23

def numberFieldSumDef_17 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, numberFieldDef_113 β x b

def auxDef_5559 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → S.AuxNs116 lead) → numberFieldPlaceFinrankDef_68 →
  numberFieldPlaceFinrankDef_23 → numberFieldSumDef_17 → auxDef_6606 →
    ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.AuxNs1022 lead ε e C

theorem aux_lem_11373 (aux_sym_2185 : auxDef_13219) (dual : auxDef_12438) (contraction : AuxNs432) (gate : auxDef_5774)
    (aux_sym_7831 : AuxNs4548) (aux_sym_7596 : AuxNs836) (normal : AuxNs4754) (euler : auxDef_6606)
    (components : AuxNs4726) (exit : AuxNs995) (covering : auxDef_2279) (aux_sym_7738 : numberFieldPlaceFinrankDef_68)
    (frames : auxDef_1236) (aux_sym_6661 : numberFieldSumDef_17) (bound : auxDef_5559) : AuxNs417 :=
  aux_sym_7596 fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) aux_sym_7738 (frames (aux_sym_7831 dual contraction _ (gate aux_sym_2185))) aux_sym_6661 euler
      S lead hl ε hε

end aux_sym_5167.V.AuxNs417
