module

public import Proofs.Measure.MeasureMvpolyMatrix11
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.SubmoduleAlgHomNs3
open aux_sym_3844 AuxStruct26

section AuxStruct247
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def auxDef_5969 : submoduleSubalgebraDef_5 b a →ₐ[K] (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25 := (alg_hom_iff_lem_26 h).choose

open Classical in
def aux_sym_47 (f : M.toAuxStruct26.subalgebraDef_25) : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25 := if hf : f ∈ submoduleSubalgebraDef_5 b a then auxDef_5969 h ⟨f, hf⟩ else 0

variable {h} {f g : M.toAuxStruct26.subalgebraDef_25}

theorem aux_sym_4863 (hf : f ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h f = auxDef_5969 h ⟨f, hf⟩ := dite_eq_left hf

theorem aux_sym_324 : aux_sym_47 h 1 = 1 := (aux_sym_4863 (one_mem _)).trans (map_one (auxDef_5969 h))

theorem aux_sym_2933 : aux_sym_47 h 0 = 0 := (aux_sym_4863 (zero_mem _)).trans (map_zero (auxDef_5969 h))

theorem aux_sym_10662 (hf : f ∈ submoduleSubalgebraDef_5 b a) (hg : g ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h (f * g) = aux_sym_47 h f * aux_sym_47 h g := by
  rw [aux_sym_4863 hf, aux_sym_4863 hg, aux_sym_4863 (mul_mem hf hg), ← map_mul]
  rfl

theorem aux_eq_lem_4112 (hf : f ∈ submoduleSubalgebraDef_5 b a) (hg : g ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h (f + g) = aux_sym_47 h f + aux_sym_47 h g := by
  rw [aux_sym_4863 hf, aux_sym_4863 hg, aux_sym_4863 (add_mem hf hg), ← map_add]
  rfl

theorem aux_eq_lem_12521 (r : K) (hf : f ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h (r • f) = r • aux_sym_47 h f := by
  rw [aux_sym_4863 hf, aux_sym_4863 (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem sum_eq_of_finset_lem_37 {ι : Type} (s : Finset ι) {F : ι → M.toAuxStruct26.subalgebraDef_25} (hF : ∀ i ∈ s, F i ∈ submoduleSubalgebraDef_5 b a) :
    aux_sym_47 h (∑ i ∈ s, F i) = ∑ i ∈ s, aux_sym_47 h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_2933
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ submoduleSubalgebraDef_5 b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_eq_lem_4112 (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem aux_eq_lem_15863 (hf : f ∈ submoduleSubalgebraDef_5 b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (auxDef_14174 h Unit S).linearMapDef_4 (aux_sym_47 h f) = auxDef_14174 h Unit (S.linearMapDef_4 f) := by
  rw [aux_sym_4863 hf]
  exact (alg_hom_iff_lem_26 h).choose_spec.1 ⟨f, hf⟩ S hS

def auxDef_3030 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (hu : u.1 ∈ submoduleSubalgebraDef_5 b a) (hu' : u⁻¹.1 ∈ submoduleSubalgebraDef_5 b a) :
    (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25ˣ :=
  Units.mk (aux_sym_47 h u.1) (aux_sym_47 h u⁻¹.1) (by rw [← aux_sym_10662 hu hu', Units.mul_inv, aux_sym_324])
    (by rw [← aux_sym_10662 hu' hu, Units.inv_mul, aux_sym_324])

variable (h)
theorem aux_iff_lem_1004 {S T : M.Sub Unit} : auxDef_14174 h Unit S ≤ auxDef_14174 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [aux_iff_lem_315, Sub.aux_eq_lem_16223, Sub.aux_eq_lem_16223]

theorem aux_eq_lem_12557 : auxDef_14174 h Unit a = ⊤ := by
  rw [← aux_eq_lem_11935 h Unit]
  exact le_antisymm ((auxDef_14174 h Unit).mono le_top) ((aux_iff_lem_1004 h).2 (by simp))

theorem aux_eq_lem_6125 (S : M.Sub Unit) : auxDef_14174 h Unit (S ⊓ a ⊔ b) = auxDef_14174 h Unit S :=
  le_antisymm ((aux_iff_lem_1004 h).2 inf_le_left)
    ((aux_iff_lem_1004 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem aux_lem_26527 (S : M.Sub Unit) : aux_sym_6360 (auxDef_14174 h Unit S) = aux_sym_6360 (S ⊓ a) - aux_sym_6360 (S ⊓ b) := by
  rw [aux_eq_lem_3470, Sub.aux_eq_lem_16223, Sub.aux_eq_lem_16223]
end AuxStruct247

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem aux_lem_381 {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A] (T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A) (V : Submodule (aux_sym_7328 p) A)
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), aux_sym_2167 T ξ ∈ V) (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (mvpoly_submodule_mem_lem_2 T I)

omit [Fintype B] [DecidableEq B] in
theorem sum_eq_of_finset_lem_119 {A ι : Type} [Ring A] [Algebra (aux_sym_7328 p) A] (s : Finset ι) (T : ι → aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A)
    (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : aux_sym_2167 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, aux_sym_2167 (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem aux_eq_lem_620 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {b a : M.Sub Unit} (h : b ≤ a) (T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25)
    (hT : ∀ I, T I ∈ submoduleSubalgebraDef_5 b a) (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_sym_2167 (T.mapRange (aux_sym_47 h) aux_sym_2933) ξ = aux_sym_47 h (aux_sym_2167 T ξ) := by
  rw [aux_sym_2167, aux_sym_9450.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, aux_sym_2167, aux_sym_9450.val, Finsupp.sum, Finsupp.sum,
    sum_eq_of_finset_lem_37 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (aux_eq_lem_12521 _ (hT I)).symm

theorem aux_eq_lem_3786 {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A] {T T' : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A} {x y : A}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), x * aux_sym_2167 T ξ * y = aux_sym_2167 T' ξ) (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := aux_eq_zero_lem_1432 (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [aux_sym_2167, aux_sym_9450.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem aux_lem_30607 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {ι : Type} (G : AuxNs3239 M ι) (F : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → M.toAuxStruct26.subalgebraDef_25)
    (Q : aux_sym_9450.aux_sym_87 (auxDef_1572 j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = aux_sym_2167 co ξ) :
    ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25, (∀ ξ, F ξ = aux_sym_2167 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = aux_sym_2167 (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [sum_eq_of_finset_lem_119, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← aux_eq_lem_3786 (fun ξ => by rw [← eq, val]) I]
end Poly

end aux_sym_4249.AuxNs4096.AuxNs5507.SubmoduleAlgHomNs3
