module

public import Proofs.Matrix.MatrixTendstoEventuallyEq4
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Topology.InnerProdTendstoNhds2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_979

def auxDef_12356 (M : AuxStruct328.{0} ℚ) : AuxStruct333 (M.toAuxStruct26.Sub Unit) where
  rel := M.rel
  of_le := M.aux_sym_7315
  inf := M.fld_2898
  sup A B := by simpa only [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem matrix_eq_lem_282 : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem aux_eq_lem_11911 {ι : Type} [Fintype ι] {M : AuxStruct26.{0} ℚ} (U : ι → M.Sub Unit) :
    aux_sym_3327 (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [aux_sym_3327, AuxStruct26.Sub.aux_sym_139, Matrix.of_apply, matrix_eq_lem_282, AuxStruct26.Sub.aux_lem_78]

private theorem aux_eq_lem_4726 {κ : Type} [Fintype κ] {M : AuxStruct26.{0} ℚ} (K : κ → M.Sub Unit) :
    aux_sym_6674 (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).aux_sym_254 t) matrix_eq_lem_282).trans (AuxStruct26.Sub.aux_lem_27450 _)

section aux_sym_4681
variable {C R : Type} [Preorder C] [Preorder R] {r r' : AuxNs1445 C R} {ι κ aux_sym_6518 : Type}
  [Fintype ι] [Fintype κ] [Fintype aux_sym_6518]

private theorem aux_eq_lem_8634 (ρ : AuxNs2179 r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [AuxNs2179.high]

private theorem aux_eq_lem_12478 (ρ : AuxNs2179 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [AuxNs2179.low]

theorem aux_lem_3901 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R) (a : ι → C) (b : κ → R) :
    ρ.AuxNs504 ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := AuxNs2179.AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [aux_eq_lem_11911, aux_eq_lem_4726, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_eq_lem_16223] at h
  exact h

theorem aux_lem_9052 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R) (u : C) :
    ρ.AuxNs504 ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [aux_eq_lem_8634, AuxNs2179.low] using
    aux_lem_3901 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem aux_lem_26611 (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r') (b₀ : aux_sym_6518 → R) (a : ι → C) (k : R) :
    ρ.AuxNs504 ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [aux_eq_lem_12478] using aux_lem_3901 ρ ρ' b₀ a (fun _ : Unit => k)

theorem option_eq_lem_16 (ρ : AuxNs2179 r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [AuxNs2179.high, univ_option, Finset.insertNone, Function.comp_def]

theorem option_eq_lem_3 (ρ : AuxNs2179 r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [AuxNs2179.low, univ_option, Finset.insertNone, Function.comp_def]

theorem aux_eq_lem_1947 (ρ : AuxNs2179 r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [AuxNs2179.high, Finset.univ_fin2]

theorem aux_eq_lem_15166 (ρ : AuxNs2179 r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [AuxNs2179.low, Finset.univ_fin2]

theorem aux_le_lem_8544 (r : AuxNs1445 C R) (b : κ → R) (a : ι → C) : 0 ≤ r.aux_sym_322 b a :=
  NNReal.coe_nonneg _

theorem option_eq_lem_13 (ρ : AuxNs2179 r) (b : κ → R) (a : ι → C) (i : ι) :
    r.aux_sym_322 b (fun o : Option ι => o.elim (a i) a) = r.aux_sym_322 b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.aux_eq_lem_669 (fun o : Option ι => o.elim (a i) a) b
  rw [option_eq_lem_16, sup_eq_right.2 hi, ρ.aux_eq_lem_669] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (aux_le_lem_8544 _ _ _) (aux_le_lem_8544 _ _ _)).1 h).symm

theorem option_eq_lem_22 (ρ : AuxNs2179 r) (b : κ → R) (a : ι → C) (k : κ) :
    r.aux_sym_322 (fun o : Option κ => o.elim (b k) b) a = r.aux_sym_322 b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.aux_eq_lem_669 a (fun o : Option κ => o.elim (b k) b)
  rw [option_eq_lem_3, inf_eq_right.2 hk, ρ.aux_eq_lem_669] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (aux_le_lem_8544 _ _ _) (aux_le_lem_8544 _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r')
include hN

theorem aux_lem_13850 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : AuxNs1445 C R} (σ : AuxNs2179 r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (auxDef_12356 σ.M).aux_eq_lem_6983
      (by rw [aux_eq_lem_1947]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [aux_eq_lem_1947]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.fld_1361 hi))
  rw [key ρ', key ρ, AuxNs2179.AuxNs504.aux_lem_343 hN ((aux_lem_9052 ρ ρ' b u₀).inf (aux_lem_9052 ρ ρ' b u₁))
    ((aux_lem_9052 ρ ρ' b u).sup (aux_lem_26611 ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem aux_lem_21299 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : AuxNs1445 C R} (σ : AuxNs2179 r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [aux_eq_lem_8634, aux_eq_lem_12478, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (auxDef_12356 σ.M).aux_eq_lem_4616 (S := σ.high a)
      (inf_le_right.trans
        ((σ.fld_2986 hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, AuxNs2179.AuxNs504.aux_lem_343 hN (aux_lem_26611 ρ ρ' _ _ k)
    ((aux_lem_26611 ρ ρ' _ a k₀).sup (aux_lem_26611 ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end aux_sym_4681

def auxDef_11576 (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem aux_sym_2371 {C : Type} (c : ℝ) (t : Tag C) : (t.up c).aux_sym_191 = t.aux_sym_191.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : aux_sym_9784 C R} (h : r.AuxNs4561) (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem eq_of_matrix_lem_942 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (auxDef_11576 C c) (auxDef_11576 R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem exp_lem_4 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.aux_eq_lem_669, ρ.aux_eq_lem_669, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem exp_lem_40 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.aux_eq_lem_669, ρ.aux_eq_lem_669, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end aux_sym_4249.AuxNs65.aux_sym_979
