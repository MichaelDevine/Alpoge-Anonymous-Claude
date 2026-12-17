module

public import Proofs.Matrix.MatrixSubmoduleEnnrealLe
public import Proofs.Matrix.MatrixTendstoEventuallyEq2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section aux_sym_6851
variable {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B) (hBA : B ≤ A)
include hBA

theorem aux_eq_lem_9229 {S : M.toAuxStruct26.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    aux_sym_3844.aux_sym_6360 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [aux_sym_3844.aux_sym_6360, ← W.fld_2356, W.aux_sym_7505 μ S _ hB hA le_rfl (aux_lem_22845 hBA)]

theorem aux_eq_lem_15157 (v : μ → ℚ) {U : M.toAuxStruct26.Sub Unit} (hU : U ≤ A) :
    W.read μ (aux_sym_139 v U ⊔ pow μ B) = aux_sym_139 v (W.read Unit (U ⊔ B)) := by
  have h := W.matrix_fld_14 (fun i (_ : Unit) => v i) (U ⊔ B) ((aux_eq_lem_16223 B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (aux_eq_lem_16223 A).ge)
  have e : aux_sym_139 v (U ⊔ B) ⊔ pow μ B = aux_sym_139 v U ⊔ pow μ B := by
    rw [aux_eq_lem_1683, sup_assoc, sup_eq_right.2 (aux_le_lem_1026 v B)]
  exact (congrArg _ e.symm).trans h

theorem eq_of_matrix_lem_320 (q : Matrix μ ι ℚ) {U : ι → M.toAuxStruct26.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (aux_sym_3327 q U ⊔ pow μ B) = aux_sym_3327 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, aux_sym_139 (fun m => q m i) (U i) ≤ pow μ A := fun i => (aux_le_lem_1026 _ _).trans (aux_lem_22845 (hU i))
  unfold aux_sym_3327
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.fld_2356 μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.fld_2773 μ _ _ le_sup_right
      (sup_le (hle i) (aux_lem_22845 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (aux_lem_22845 hBA)), ih,
      aux_eq_lem_15157 W hBA _ (hU i)]

theorem eq_of_matrix_lem_577 (p : Matrix κ μ ℚ) {K : κ → M.toAuxStruct26.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ aux_sym_6674 p K) = aux_sym_6674 p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).aux_sym_254 fun _ m => p k m := fun k =>
    iff_of_matrix_lem_2.1 ((le_of_matrix_lem_94 _ B).trans ((aux_eq_lem_16223 B).le.trans (hB k)))
  unfold aux_sym_6674
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.fld_1802 μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.aux_sym_7258 μ _ _
      (le_inf (aux_lem_22845 hBA) (hle k)) inf_le_left (le_inf (aux_lem_22845 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrix_fld_16 _ _ ((aux_eq_lem_16223 B).le.trans (hB k)) ((hA k).trans (aux_eq_lem_16223 A).ge))
end aux_sym_6851

def aux_sym_5807 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_step_44993
variable {C R : Type} {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) {c₀ : C} {r₀ : R}

theorem aux_lem_2388 (u : C) : r.matrixOptionDef_3 u u := fun _ _ _ _ => le_rfl
theorem aux_lem_26971 (τ : R) : r.AuxNs1667 τ τ := fun _ _ _ _ => le_rfl

theorem eq_of_matrix_lem_630 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (aux_sym_3327 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, matrix_eq_lem_342] at h

theorem aux_le_lem_3379 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem aux_sym_7602 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem aux_le_lem_2602 {u : C} (h : r.matrixOptionDef_3 u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_le_lem_1341 h c fun _ : Unit => k₀).trans (sup_le_sup_left (aux_sym_7602 ρ (fun _ : Unit => k₀) ()) _)

theorem mem_of_matrix_lem (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (aux_sym_3327 q (ρ.U ∘ a)).1) : (fun _ => aux_sym_47 _ p x k) ∈ (ρ.high a).1 :=
  aux_lem_614.1 (le_of_matrix_lem_94 p _ ⟨x, le_of_matrix_lem_132 q (aux_le_lem_3379 ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.matrixOptionDef_3 (a i) c₀) (hb : ∀ k, r.AuxNs1667 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem aux_le_lem_5534 :
    aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b) := fun x hx =>
  aux_iff_lem_1206.2 fun k => ρ.aux_le_lem_1539 (hb k) 0 (aux_sym_5807 0 a)
    ⟨aux_lem_614.1 (le_of_matrix_lem_94 p _ ⟨x, hx.2, rfl⟩) k, mem_of_matrix_lem ρ _ q p k hx.1⟩

include hb in
theorem aux_lem_18912 [DecidableEq μ] :
    r.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) (p * q) +
      ρ.M.rel (aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q := by
  have h₀ := aux_le_lem_5534 ρ (a := a) hb q p
  rw [← ρ.rel_eq, show aux_sym_5807 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← eq_of_matrix_lem_630 ρ,
    ← ρ.M.fld_2898 (aux_sym_3327 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.fld_2898]
  congr 1
  refine ρ.M.aux_eq_lem_146 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem aux_lem_20521 :
    (aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ aux_sym_6674 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      aux_sym_3327 q (ρ.U ∘ aux_sym_5807 0 a) ⊓ aux_sym_6674 p (ρ.K ∘ aux_sym_5807 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ aux_sym_6674 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    aux_iff_lem_1206.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aux_lem_614.1 (le_of_matrix_lem_94 p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine aux_eq_lem_16641 fun x => and_congr_right fun hx => aux_iff_lem_1206.trans (Iff.trans (forall_congr' fun k => ?_) aux_iff_lem_1206.symm)
  have hy := mem_of_matrix_lem ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => aux_sym_47 _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := aux_iff_lem_4.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.aux_le_lem_1539 (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (aux_sym_5807 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (aux_sym_5807 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (aux_sym_5807 0 a) :=
      Finset.sup_le fun i _ => aux_le_lem_3379 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (aux_sym_5807 0 a)) (some i)
    have h₂ := aux_le_lem_3379 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (aux_sym_5807 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (aux_sym_5807 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.aux_le_lem_1341 (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := aux_iff_lem_4.1 (h₁ hy)
    refine aux_iff_lem_4.2 ⟨u, ⟨hu, ?_⟩, z, aux_sym_7602 ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (aux_sym_7602 ρ β false hz)

abbrev AuxNs6111 (c₀ : C) (r₀ : R) := AuxNs218 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : AuxNs6111 ρ c₀ r₀)

def aux_sym_4418 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def aux_decl_255 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem aux_eq_lem_3372 : aux_sym_4418 W c₀ = ⊤ := by rw [aux_sym_4418, ← W.fld_1802 Unit, aux_eq_lem_16223]

theorem aux_eq_lem_314 : aux_decl_255 W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (aux_eq_lem_16223 _).symm)).trans (W.fld_2356 Unit)

include ha hb in
theorem aux_lem_8099 :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q (fun i => aux_sym_4418 W (a i)) ⊓ aux_sym_6674 p fun k => aux_decl_255 W (b k)) =
      r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q - r.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ aux_sym_5807 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => aux_le_lem_2602 ρ (ha i) 0 _
  have hX := sup_le (le_of_matrix_lem_132 q hU) (aux_lem_22845 le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ aux_sym_6674 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    aux_iff_lem_1206.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aux_lem_614.1 (le_of_matrix_lem_94 p _ ⟨x, hx, rfl⟩) k)
  have h₁ := eq_of_matrix_lem_320 W le_sup_right q hU
  have h₂ := eq_of_matrix_lem_577 W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := aux_lem_18912 ρ (a := a) hb q p
  unfold aux_sym_4418 aux_decl_255
  erw [← h₁]
  rw [← h₂, ← W.aux_sym_7258 μ _ _ le_sup_right hX (le_inf (aux_lem_22845 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, aux_lem_20521 ρ ha hb, aux_eq_lem_9229 W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.aux_eq_lem_15046, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem aux_sym_2828 : aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i)) = r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) q := by
  have h := aux_lem_8099 (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [eq_of_matrix_lem_62, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem aux_lem_17954 [DecidableEq μ] : aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k)) =
    r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p := by
  have h := aux_lem_8099 (a := fun _ : μ => c₀) (fun _ => aux_lem_2388 c₀) hb 1 p W
  rwa [aux_eq_lem_3372, matrix_eq_lem_307, matrix_eq_lem_342, aux_eq_lem_10144, top_inf_eq, Matrix.mul_one] at h
end h_step_44993

end aux_sym_4249.AuxNs65.AuxNs5675
