module

public import Proofs.Measure.MeasureIntegralInnerProd2
public import Proofs.Topology.TendstoEventuallyNhdsLe11
import Proofs.Topology.FilterEnnrealNnrealNonempty4
import Proofs.Matrix.MatrixExpEnnreal2
import Proofs.Measure.MeasureIntegrableInnerProdEq2
import Proofs.Matrix.MatrixTendstoNhdsLe7

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4811

variable {C R J : Type}

def nnrealDef_112 (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem eq_of_nnreal_lem_137 (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    nnrealDef_112 p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem aux_lem_20787 {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (nnrealDef_112 pc) (nnrealDef_112 pr)).aux_sym_23 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.aux_sym_23 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).aux_eq_lem_1104 _ _ c b).unique ?_
  convert ρ.aux_eq_lem_1104 ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [AuxNs2179.pull, eq_of_nnreal_lem_137, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def auxDef_14137 (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure AuxStruct121 (r : aux_sym_9784 C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : aux_sym_9784 E E)
    (ξ : J → E) :
    Prop where
  aux_sym_7556 : AuxNs3507 r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (nnrealDef_112 pr ∘ b) (nnrealDef_112 pc ∘ a) m =
      r'.N (nnrealDef_112 (auxDef_14137 ξ) ∘ b) (nnrealDef_112 (auxDef_14137 ξ) ∘ a) m

variable {r : aux_sym_9784 C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : aux_sym_9784 E E} {ξ : J → E}

def aux_sym_7859 (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  AuxNs2179.AuxNs504 (ρ.pull (nnrealDef_112 pc) (nnrealDef_112 pr)) (ρ'.pull (nnrealDef_112 (auxDef_14137 ξ)) (nnrealDef_112 (auxDef_14137 ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace AuxStruct121
variable (h : AuxStruct121 r pc pr c₀ r₀ r' ξ)
include h

theorem aux_eq_lem_117 (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.aux_sym_62 ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.aux_sym_7556.aux_eq_lem_117 (y • ξ j) (y' • ξ j') c d)

theorem aux_lem_22118 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      auxDef_10958 ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, eq_of_nnreal_lem_137, auxDef_14137, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.aux_sym_7556.aux_lem_22118 (y • ξ j) β β')

theorem aux_lem_30087 (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.aux_sym_322 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      auxDef_10958 ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, eq_of_nnreal_lem_137, auxDef_14137, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.aux_sym_7556.aux_lem_30087 (y • ξ j) β β')

variable (j₀ : J) (ρ : AuxNs2179 r) (ρ' : AuxNs2179 r')

theorem aux_lem_343 {j₀ : J} {ρ : AuxNs2179 r} {ρ' : AuxNs2179 r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : aux_sym_7859 pc pr ξ j₀ ρ ρ' A A') (hB : aux_sym_7859 pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [AuxNs2179.pull] using (AuxNs2179.AuxNs504.aux_lem_343 (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem of_nnreal_lem_309 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    aux_sym_7859 pc pr ξ j₀ ρ ρ' (ρ.high (nnrealDef_112 pc ∘ a) ⊓ ρ.low (nnrealDef_112 pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (nnrealDef_112 (auxDef_14137 ξ) ∘ a) ⊓ ρ'.low (nnrealDef_112 (auxDef_14137 ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (nnrealDef_112 pc) (nnrealDef_112 pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [AuxNs2007.aux_eq_lem_12478, AuxNs2179.pull, eq_of_nnreal_lem_137, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (nnrealDef_112 (auxDef_14137 ξ)) (nnrealDef_112 (auxDef_14137 ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [AuxNs2007.aux_eq_lem_12478, AuxNs2179.pull, eq_of_nnreal_lem_137, auxDef_14137]]
  exact aux_sym_979.aux_lem_3901 _ _ _ a b

theorem aux_lem_23538 : aux_sym_7859 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [AuxNs2179.high, AuxNs2179.low] using
    h.of_nnreal_lem_309 j₀ ρ ρ' Empty.elim Empty.elim

theorem aux_lem_22345 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    aux_sym_7859 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.of_nnreal_lem_309 j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [AuxNs2179.high, AuxNs2179.low] at e
  exact e

theorem aux_lem_14475 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    aux_sym_7859 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.of_nnreal_lem_309 j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [AuxNs2179.high, AuxNs2179.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem aux_lem_19843 (j : J) (c b : ℝ) :
    aux_sym_7859 pc pr ξ j₀ ρ ρ' (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b) (ρ'.aux_decl_365 (ξ j) b ⟨0, c⟩) := by
  have e := AuxNs2179.aux_lem_25097 (ρ.pull (nnrealDef_112 pc) (nnrealDef_112 pr))
    (ρ'.pull (nnrealDef_112 (auxDef_14137 ξ)) (nnrealDef_112 (auxDef_14137 ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [aux_lem_20787, aux_lem_20787, h.hr] at e
  have h_step_45986 : aux_sym_7026 0 (ξ j) = auxDef_14137 ξ j := funext fun y => zero_add _
  simpa [aux_sym_7859, auxDef_14137, AuxNs2179.aux_decl_365, h_step_45986] using e

theorem of_finset_lem_235 {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, aux_sym_7859 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    aux_sym_7859 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.aux_lem_23538 j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact AuxNs2179.AuxNs504.sup (hA b) ih

theorem exp_ennreal_lem (j : J) (c b : ℝ) : ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * auxDef_1027 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.aux_nonempty_lem_31
  rw [h.aux_lem_343 (h.aux_lem_19843 j ρ ρ' j c b) (h.aux_lem_23538 j ρ ρ'), h.aux_sym_7556.exp_ennreal_lem_6,
    h.aux_sym_7556.norm_ennreal_eq_lem, ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem ennreal_lem_2 (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (prodDef_43 p q s a b) := by
  obtain ⟨ρ'⟩ := r'.aux_nonempty_lem_31
  exact (h.aux_lem_343 (AuxNs2179.AuxNs504.inf (h.aux_lem_19843 j ρ ρ' j 0 a) (h.aux_lem_19843 j ρ ρ' j' 0 b))
    (h.aux_lem_23538 j ρ ρ')).trans (h.aux_sym_7556.ennreal_of_norm_lem ρ' _ _ hp hq hs a b)

theorem finset_le_of_ennreal_nnreal_lem (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.aux_nonempty_lem_31
  obtain ⟨B, hB⟩ := h.aux_sym_7556.finset_le_of_ennreal_nnreal_lem_4 ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.aux_decl_365 (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.aux_decl_365 (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← AuxNs1264.aux_eq_lem_685 ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.aux_le_lem_5168 le_sup_left _).trans ((h.aux_lem_343
    (h.aux_lem_22345 j ρ ρ' j hy.le c) (h.of_finset_lem_235 j ρ ρ' (B.image (· / y))
    fun b => h.aux_lem_19843 j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (AuxNs1264.aux_le_lem_7190 _ _ _).trans
    (by rwa [ρ'.M.aux_sym_7315 le_sup_right, add_zero])

theorem filter_lem_29 (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.aux_sym_7087 atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.aux_sym_23 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.aux_nonempty_lem_31
  refine .of_tendsto_eventually_lem_3 (h.aux_sym_7556.tendsto_nhds_lem_242 ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.aux_lem_343 (h.aux_lem_14475 j ρ ρ' j hy c _) (h.aux_lem_19843 j ρ ρ' j c b)).le.trans
    ((AuxNs1264.aux_le_lem_7190 _ _ _).trans
      (by rw [ρ'.M.aux_sym_7315 (AuxNs1264.aux_le_lem_459 ρ' _ _ _), add_zero]))

end AuxStruct121
end aux_sym_4249.AuxNs65.AuxNs4811
