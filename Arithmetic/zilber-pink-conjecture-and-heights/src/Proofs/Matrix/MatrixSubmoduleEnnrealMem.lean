module

public import Proofs.Matrix.MatrixSubmoduleEnnrealLe2
public import Proofs.Matrix.MatrixTendstoEventuallyEq4

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem aux_sym_7001 {M : AuxStruct26.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => aux_sym_47 _ p x k) ∈ X.1 :=
  aux_iff_lem_16.1 ((le_of_matrix_lem_94 (Matrix.of fun (_ : Unit) m => p k m) X).trans (aux_eq_lem_16223 X).le)
    (aux_sym_206.2 ⟨x, hx, funext fun _ => by simp [aux_sym_9294]⟩)

private theorem le_of_matrix_lem_193 {M : AuxStruct26.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ aux_sym_6674 p fun k => K k ⊔ X :=
  aux_iff_lem_16.2 fun _ hx => aux_iff_lem_1206.2 fun k => aux_iff_lem_16.1 le_sup_right (aux_sym_7001 hx p k)

section aux_sym_6851
variable {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B) (hBA : B ≤ A)
include hBA

theorem aux_eq_lem_9229 {S : M.toAuxStruct26.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    aux_sym_3844.aux_sym_6360 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [aux_sym_3844.aux_sym_6360, ← W.fld_2356 μ, W.aux_sym_7505 μ _ _ hB hA le_rfl (AuxStruct26.Sub.aux_lem_22845 hBA)]

theorem eq_of_matrix_lem_320 (q : Matrix μ ι ℚ) {U : ι → M.toAuxStruct26.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (aux_sym_3327 q U ⊔ pow μ B) = aux_sym_3327 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : aux_sym_139 (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((aux_le_lem_1026 _ _).trans (AuxStruct26.Sub.aux_lem_22845 (hV i))) (AuxStruct26.Sub.aux_lem_22845 hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => aux_sym_139 (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => aux_sym_139 (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.fld_2356 μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.fld_2773 μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (AuxStruct26.Sub.aux_lem_22845 hBA)), ih]
      exact congrArg (· ⊔ _) (W.matrix_fld_14 _ (U j ⊔ B) ((aux_eq_lem_16223 B).trans_le le_sup_right)
        ((hV j).trans_eq (aux_eq_lem_16223 A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (le_of_matrix_lem_192 fun i => ?_) _)
    (sup_le (le_of_matrix_lem_192 fun i => ?_) le_sup_right))) (key univ)
  · exact (aux_lem_25864 _ le_sup_left).trans (le_of_matrix_lem_77 q (fun i => U i ⊔ B) i)
  · rw [aux_eq_lem_1683]
    exact sup_le ((le_of_matrix_lem_77 q U i).trans le_sup_left) ((aux_le_lem_1026 _ _).trans le_sup_right)

theorem eq_of_matrix_lem_577 (p : Matrix κ μ ℚ) {K : κ → M.toAuxStruct26.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ aux_sym_6674 p K) = aux_sym_6674 p fun k => W.read Unit (K k) := by
  classical
  have h_step_46603 := AuxStruct26.Sub.aux_lem_22845 (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).aux_sym_254 fun _ m => p k m :=
    iff_of_matrix_lem_2.1 ((le_of_matrix_lem_94 _ B).trans ((aux_eq_lem_16223 B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).aux_sym_254 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).aux_sym_254 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.fld_1802 μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.aux_sym_7258 μ _ _
      (le_inf h_step_46603 (hr j)) inf_le_left (le_inf h_step_46603 (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.matrix_fld_16 (fun _ m => p j m) (K j) ((aux_eq_lem_16223 B).trans_le (hB j))
        ((hA j).trans_eq (aux_eq_lem_16223 A).symm)]
end aux_sym_6851

def aux_sym_5807 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_step_44993
variable {C R : Type} {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) {c₀ : C} {r₀ : R}

theorem aux_lem_2388 (u : C) : r.matrixOptionDef_3 u u := fun _ _ _ _ => le_rfl
theorem aux_lem_26971 (τ : R) : r.AuxNs1667 τ τ := fun _ _ _ _ => le_rfl

theorem eq_of_matrix_lem_630 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (aux_sym_3327 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← matrix_eq_lem_342]
  exact h

theorem aux_le_lem_3379 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem aux_sym_7602 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem aux_le_lem_2602 {u : C} (h : r.matrixOptionDef_3 u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_le_lem_1341 h c fun _ : Unit => k₀).trans (sup_le_sup_left (aux_sym_7602 ρ _ ()) _)

theorem mem_of_matrix_lem (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (aux_sym_3327 q (ρ.U ∘ a)).1) : (fun _ => aux_sym_47 _ p x k) ∈ (ρ.high a).1 :=
  aux_sym_7001 (aux_iff_lem_16.1 (le_of_matrix_lem_132 q (aux_le_lem_3379 ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.matrixOptionDef_3 (a i) c₀) (hb : ∀ k, r.AuxNs1667 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem aux_le_lem_5534 :
    aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b) :=
  aux_iff_lem_16.2 fun _ hx => aux_iff_lem_1206.2 fun k => aux_iff_lem_16.1 (ρ.aux_le_lem_1539 (hb k) 0 (aux_sym_5807 0 a))
    ⟨aux_sym_7001 hx.2 p k, mem_of_matrix_lem ρ _ q p k hx.1⟩

include hb in
theorem aux_lem_18912 [DecidableEq μ] :
    r.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) (p * q) +
      ρ.M.rel (aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (aux_le_lem_5534 ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.fld_2898, ρ.M.fld_2898, eq_of_matrix_lem_630 ρ, ρ.rel_eq,
    ρ.M.aux_eq_lem_146 (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem aux_lem_20521 :
    (aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        aux_sym_6674 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (le_of_matrix_lem_193 p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (aux_iff_lem_16.2 fun x hx => aux_iff_lem_1206.2 fun k => ?_))
    (le_inf inf_le_left (aux_iff_lem_16.2 fun x hx => aux_iff_lem_1206.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (aux_sym_5807 0 a)
    have hk := aux_iff_lem_1206.1 hx.2 k
    rw [aux_eq_lem_241] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (aux_iff_lem_16.1 (Finset.sup_le fun i _ => aux_le_lem_3379 ρ a' (some i) :
        ρ.high (aux_sym_5807 0 a) ≤ _) (mem_of_matrix_lem ρ _ q p k hx.1)) (aux_iff_lem_16.1 (aux_le_lem_3379 ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (aux_iff_lem_16.1 (ρ.aux_le_lem_1539 (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := aux_iff_lem_16.1 (Finset.sup_le fun i _ => ρ.aux_le_lem_1341 (ha i) 0 b' :
      ρ.high (aux_sym_5807 0 a) ≤ _) (mem_of_matrix_lem ρ _ q p k hx.1)
    rw [aux_eq_lem_241] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [aux_eq_lem_241, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (aux_iff_lem_16.1 (aux_sym_7602 ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (aux_iff_lem_1206.1 hx.2 k) (aux_iff_lem_16.1 (aux_sym_7602 ρ b' true) hz)

abbrev AuxNs6111 (c₀ : C) (r₀ : R) := AuxNs218 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : AuxNs6111 ρ c₀ r₀)

def aux_sym_4418 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def aux_decl_255 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem aux_eq_lem_3372 : aux_sym_4418 W c₀ = ⊤ := by rw [aux_sym_4418, ← W.fld_1802 Unit, aux_eq_lem_16223]

theorem aux_eq_lem_314 : aux_decl_255 W r₀ = ⊥ := by
  rw [aux_decl_255, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.fld_2356 Unit, aux_eq_lem_16223]

include ha hb in
theorem aux_lem_8099 :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q (fun i => aux_sym_4418 W (a i)) ⊓ aux_sym_6674 p fun k => aux_decl_255 W (b k)) =
      r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q - r.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ aux_sym_5807 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := aux_le_lem_2602 ρ (ha i) 0 _
  have hP := AuxStruct26.Sub.aux_lem_22845 (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (le_of_matrix_lem_132 q hU) hP
  have e := aux_lem_18912 ρ (a := a) hb q p
  have aux_sym_8036 := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (aux_sym_3327 q fun i => aux_sym_4418 W (a i)) = _ from (eq_of_matrix_lem_320 W le_sup_right q hU).symm,
    show (aux_sym_6674 p fun k => aux_decl_255 W (b k)) = _ from (eq_of_matrix_lem_577 W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.aux_sym_7258 μ _ _ le_sup_right hC (le_inf hP (le_of_matrix_lem_193 p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, aux_lem_20521 ρ ha hb q p,
    aux_eq_lem_9229 W le_sup_right le_sup_right (sup_le (inf_le_left.trans (le_of_matrix_lem_132 q hU)) hP),
    ρ.M.aux_eq_lem_15046]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top aux_sym_8036, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem aux_sym_2828 :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i)) = r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q := by
  have h := aux_lem_8099 (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [eq_of_matrix_lem_62, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem aux_lem_17954 [DecidableEq μ] : aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k)) =
    r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p := by
  have h := aux_lem_8099 (a := fun _ : μ => c₀) (ha := fun _ => aux_lem_2388 c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [aux_eq_lem_3372, matrix_eq_lem_307, matrix_eq_lem_342, AuxNs5675.aux_eq_lem_10144, top_inf_eq, Matrix.mul_one] at h
end h_step_44993

end aux_sym_4249.AuxNs65.AuxNs5675
