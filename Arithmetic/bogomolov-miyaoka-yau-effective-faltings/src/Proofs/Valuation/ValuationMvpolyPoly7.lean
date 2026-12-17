module
public import Proofs.Derivation.DerivationPolyRingHomDefs
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p]

namespace AuxNs5611
variable (M : AuxNs5611 p k K A) (E : α → A) (P : aux_sym_360 k K)

def AuxNs6403 (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def AuxNs19 (φ : M.Lift) : Prop :=
  ∀ b, M.AuxNs6403 E P b → ∀ a, P.1 (φ.aux_decl_293 (E a * Ring.inverse (E b))) ≤ 1

def valuationSubalgebraDef : Subalgebra (AuxNs2295 p k) A where
  carrier := {u | ∀ φ : M.Lift, M.AuxNs19 E P φ → φ.hom u ∈ subringDef_2 p P.1.integer}
  mul_mem' {u v} hu aux_sym_6589 φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (aux_sym_6589 φ hφ)
  add_mem' {u v} hu aux_sym_6589 φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (aux_sym_6589 φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.alg_hom_fld_17]
    exact mem_of_ring_hom_subring_lem_5 (fun a => (Valuation.mem_integer_iff _ _).2 (alg_hom_le_lem_19 P a)) l

def expDef_55 : Prop :=
  ∃ z ∈ M.valuationSubalgebraDef E P, P.1 (aux_sym_1376 k M.aux_sym_363 (M.red z)) = WithZero.exp (aux_sym_10661 k M.aux_sym_363 P)

variable {M E P}

omit [CharP K p] in
private theorem aux_iff_lem_753 {φ : M.Lift} {u : A} :
    φ.hom u ∈ subringDef_2 p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.aux_decl_293 u) ≤ 1 := by
  rw [iff_of_subring_lem, φ.fld_985, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem aux_mem_lem_1214 {φ : M.Lift} {u v w : A} (aux_sym_6589 : φ.hom v ∈ subringDef_2 p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ subringDef_2 p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ subringDef_2 p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.fld_2841 v hr
  have hinv : φ.hom (Ring.inverse v) ∈ subringDef_2 p P.1.integer := by
    refine mem_of_subring_lem_25 aux_sym_6589 (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.fld_985, Valuation.mem_integer_iff, M.aux_eq_lem_13743, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem aux_le_lem_4404 {b : α} (hb : M.AuxNs6403 E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.aux_eq_lem_13743, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem aux_mem_lem_473 {φ : M.Lift} {b : α} (hb : M.AuxNs6403 E P b)
    (h : ∀ a, P.1 (φ.aux_decl_293 (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ subringDef_2 p P.1.integer :=
  aux_iff_lem_753.2 ⟨aux_le_lem_4404 hb a, h a⟩

omit [CharP K p] in
theorem aux_iff_lem_1147 {u : A} : u ∈ M.valuationSubalgebraDef E P ↔
    ∀ φ : M.Lift, M.AuxNs19 E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.aux_decl_293 u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => aux_iff_lem_753

theorem aux_lem_7607 {φ : M.Lift} {b : α} (hb : M.AuxNs6403 E P b)
    (h : ∀ a, P.1 (φ.aux_decl_293 (E a * Ring.inverse (E b))) ≤ 1) : M.AuxNs19 E P φ := by
  intro b' hb' a
  have hunit := M.fld_2841 _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.aux_eq_lem_13743, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := aux_mem_lem_1214 (aux_mem_lem_473 hb h b') hv1 (aux_mem_lem_473 hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (aux_iff_lem_753.1 hm).2

omit [CharP K p] in
theorem aux_mem_lem_737 {b : α} (hb : M.AuxNs6403 E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.valuationSubalgebraDef E P :=
  fun _ hφ => aux_mem_lem_473 hb (hφ b hb) a

omit [CharP K p] in
theorem mem_of_submodule_lem_12 {b : α} (hb : M.AuxNs6403 E P b) {s : A}
    (hs : s ∈ Submodule.span (AuxNs2295 p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.valuationSubalgebraDef E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact aux_mem_lem_737 hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem mvpoly_aeval_mem_lem_10 {b : α} (hb : M.AuxNs6403 E P b) {Φ : MvPolynomial α (AuxNs2295 p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.valuationSubalgebraDef E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (aux_mem_lem_737 hb i) _

theorem aux_mem_lem_1121 {u v w : A} (aux_sym_6589 : v ∈ M.valuationSubalgebraDef E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.valuationSubalgebraDef E P) (h : u * v = w) : u ∈ M.valuationSubalgebraDef E P :=
  fun φ hφ => aux_mem_lem_1214 (aux_sym_6589 φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem aux_lt_lem_156 [IsAlgClosed k] [aux_sym_6047 k K] (f : K) : {P : aux_sym_360 k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (aux_lem_573 hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem aux_lem_17382 [IsAlgClosed k] [aux_sym_6047 k K] [Finite α] (φ : M.Lift) :
    {P : aux_sym_360 k K | ¬M.AuxNs19 E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    aux_lt_lem_156 (φ.aux_decl_293 (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [AuxNs19, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end AuxNs5611
end aux_sym_5167.aux_sym_3096
