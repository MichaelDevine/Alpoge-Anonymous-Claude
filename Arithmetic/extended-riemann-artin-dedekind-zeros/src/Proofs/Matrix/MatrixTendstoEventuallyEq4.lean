module

public import Proofs.Matrix.MatrixTendstoNhdsDefs6
import Proofs.Matrix.MatrixTendstoEventuallyLe13
import Proofs.Matrix.MatrixEnnreal3
import Proofs.Matrix.MatrixEventuallyFilter
import Proofs.Matrix.MatrixTendstoNhdsLe7

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

namespace AuxNs1445
variable {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem aux_sym_89 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  AuxNs2007.aux_sym_89 r b a m e f
theorem sum_le_of_matrix_lem_15 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.aux_sym_62 (b k) (a i) :=
  AuxNs2007.sum_le_of_matrix_lem_15 r b a m
theorem tendsto_nhds_exists_lem_6 {S : Type} (𝒰 : Ultrafilter S) (r : S → AuxNs1445 C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).aux_sym_62 b a ≤ B) :
    ∃ r' : AuxNs1445 C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  AuxNs2007.tendsto_nhds_exists_lem_6 𝒰 r h
end AuxNs1445

theorem AuxNs1445.AuxNs4561.aux_sym_159 {C R : Type} {r : aux_sym_9784 C R} (h : r.AuxNs4561) : r.aux_sym_159.AuxNs4561 := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.aux_sym_191 ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.aux_sym_191 ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [AuxNs1445.matrix_eq_lem_252, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : AuxStruct328.{0} ℚ) {ι : Type} [Fintype ι]

structure AuxNs218 (A B : M.toAuxStruct26.Sub Unit) where
  N : aux_sym_3844.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toAuxStruct26.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  aux_sym_7505 : ∀ (ι : Type) [Fintype ι] (S T : M.toAuxStruct26.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  fld_1802 : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  fld_2356 : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  fld_2773 : ∀ (ι : Type) [Fintype ι] (S T : M.toAuxStruct26.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  aux_sym_7258 : ∀ (ι : Type) [Fintype ι] (S T : M.toAuxStruct26.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrix_fld_14 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toAuxStruct26.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrix_fld_16 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toAuxStruct26.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.aux_sym_254 t) = (read κ T).aux_sym_254 t

open AuxNs2007 in
theorem aux_lem_6461 (A B : M.toAuxStruct26.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (AuxNs218 M A B) :=
  ⟨{ N := M.aux_sym_273 A B h hfin, read := aux_decl_158 h hfin
     surj := fun _ _ S => ⟨aux_sym_325 S, aux_le_lem_5877 S, aux_le_lem_5062 S, aux_eq_lem_15260 S⟩
     aux_sym_7505 := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [aux_eq_lem_6019, aux_eq_lem_4234 h₁ h₂, aux_eq_lem_4234 h₃ h₄]
     fld_1802 := fun _ _ => aux_eq_lem_1908 aux_eq_lem_7394
     fld_2356 := fun _ _ => aux_eq_lem_1908 aux_eq_lem_9106
     fld_2773 := fun _ _ S T h₁ h₂ h₃ h₄ => aux_eq_lem_1908 <| by
       rw [aux_eq_lem_13751, aux_eq_lem_4234 h₁ h₂, aux_eq_lem_4234 h₃ h₄]
     aux_sym_7258 := fun _ _ S T h₁ h₂ h₃ h₄ => aux_eq_lem_1908 <| by
       rw [aux_eq_lem_12681, aux_eq_lem_4234 h₁ h₂, aux_eq_lem_4234 h₃ h₄]
     matrix_fld_14 := fun t S h₁ h₂ => aux_eq_lem_1908 <| by rw [aux_lem_9703, aux_eq_lem_4234 h₁ h₂]
     matrix_fld_16 := fun t T h₁ h₂ => aux_eq_lem_1908 <| by rw [aux_eq_lem_4905, aux_eq_lem_4234 h₁ h₂, inf_comm] }⟩
end len

namespace AuxNs2179
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} (ρ : AuxNs2179 r)
  {ι κ μ ν aux_sym_6518 : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype aux_sym_6518]

theorem aux_eq_lem_669 (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.aux_sym_322 b a) := by
  rw [AuxNs2007.aux_eq_lem_669, AuxNs1445.aux_sym_322, ENNReal.ofReal_coe_nnreal]
theorem aux_lem_32056 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.aux_sym_62 b a) := by
  rw [AuxNs2007.aux_lem_32056, AuxNs1445.aux_sym_62, ENNReal.ofReal_coe_nnreal]
theorem AuxNs504.aux_lem_343 {ρ : AuxNs2179 r} {ρ' : AuxNs2179 r'} {b₀ : aux_sym_6518 → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : AuxNs504 ρ ρ' b₀ ι A A') (hB : AuxNs504 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  AuxNs2007.eq_of_matrix_nnreal_lem_4 hN hA hB
end AuxNs2179

namespace AuxNs2179
variable {C R : Type} {r r' : aux_sym_9784 C R} (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_1341 {u u₀ : C} (h : r.matrixOptionDef_3 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  AuxNs2007.aux_le_lem_1341 ρ h c b
theorem aux_le_lem_1539 {τ t₀ : R} (h : r.AuxNs1667 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  AuxNs2007.aux_le_lem_1539 ρ h c a
theorem aux_eq_lem_1104 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aux_sym_23 k₀ γ c b) :=
  AuxNs2007.aux_eq_lem_1104 ρ k₀ γ c b
theorem finset_le_of_ennreal_nnreal_lem_2 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) ≤ ε :=
  AuxNs2007.finset_le_of_ennreal_nnreal_lem_2 ρ k₀ γ c b hε
theorem aux_sym_3433 (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.aux_sym_23 k₀ γ c b ≤ ρ.aux_sym_23 k₀ γ c' b' :=
  AuxNs2007.aux_sym_3433 ρ k₀ γ hc hb
theorem aux_lt_lem_1037 (h : r.AuxNs4561) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.aux_sym_23 k₀ γ c b'} (ρ.aux_sym_23 k₀ γ c b) :=
  AuxNs2007.aux_lt_lem_1037 ρ k₀ γ c b h
theorem aux_lem_25097 (ρ' : AuxNs2179 r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aux_sym_23 k₀ γ c b) (ρ'.aux_sym_23 k₀ γ c b) :=
  AuxNs2007.aux_lem_25097 ρ k₀ γ c b ρ'
end AuxNs2179
end aux_sym_4249.AuxNs65
