module

public import Proofs.Measure.MeasureMvpolyMatrix38
import Proofs.Matrix.MatrixSubmoduleRingHom6
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq15

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.SubmoduleAlgHomNs3
open aux_sym_3844 AuxStruct26

section AuxStruct247
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def auxDef_5969 : submoduleSubalgebraDef_5 b a →ₐ[K] (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25 := (alg_hom_iff_lem_26 h).choose

open Classical in
def aux_sym_47 (f : M.toAuxStruct26.subalgebraDef_25) : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25 :=
  if hf : f ∈ submoduleSubalgebraDef_5 b a then auxDef_5969 h ⟨f, hf⟩ else 0

variable {h} {f g : M.toAuxStruct26.subalgebraDef_25}

theorem aux_sym_4863 (hf : f ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h f = auxDef_5969 h ⟨f, hf⟩ := dif_pos hf

theorem aux_sym_324 : aux_sym_47 h 1 = 1 := (aux_sym_4863 (one_mem _)).trans (map_one _)

theorem aux_sym_2933 : aux_sym_47 h 0 = 0 := (aux_sym_4863 (zero_mem _)).trans (map_zero _)

theorem aux_sym_10662 (hf : f ∈ submoduleSubalgebraDef_5 b a) (hg : g ∈ submoduleSubalgebraDef_5 b a) :
    aux_sym_47 h (f * g) = aux_sym_47 h f * aux_sym_47 h g := by
  rw [aux_sym_4863 hf, aux_sym_4863 hg, aux_sym_4863 (mul_mem hf hg), ← map_mul]; rfl

theorem aux_eq_lem_4112 (hf : f ∈ submoduleSubalgebraDef_5 b a) (hg : g ∈ submoduleSubalgebraDef_5 b a) :
    aux_sym_47 h (f + g) = aux_sym_47 h f + aux_sym_47 h g := by
  rw [aux_sym_4863 hf, aux_sym_4863 hg, aux_sym_4863 (add_mem hf hg), ← map_add]; rfl

theorem aux_eq_lem_12521 (r : K) (hf : f ∈ submoduleSubalgebraDef_5 b a) : aux_sym_47 h (r • f) = r • aux_sym_47 h f := by
  rw [aux_sym_4863 hf, aux_sym_4863 (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem sum_eq_of_finset_lem_37 {ι : Type} (s : Finset ι) {F : ι → M.toAuxStruct26.subalgebraDef_25}
    (hF : ∀ i ∈ s, F i ∈ submoduleSubalgebraDef_5 b a) :
    aux_sym_47 h (∑ i ∈ s, F i) = ∑ i ∈ s, aux_sym_47 h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_2933]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_eq_lem_4112 hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem aux_eq_lem_15863 (hf : f ∈ submoduleSubalgebraDef_5 b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (auxDef_14174 h Unit S).linearMapDef_4 (aux_sym_47 h f) = auxDef_14174 h Unit (S.linearMapDef_4 f) := by
  rw [aux_sym_4863 hf]; exact (alg_hom_iff_lem_26 h).choose_spec.1 _ S hS

def auxDef_3030 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (hu : u.1 ∈ submoduleSubalgebraDef_5 b a) (hu' : u⁻¹.1 ∈ submoduleSubalgebraDef_5 b a) :
    (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25ˣ :=
  Units.mk (aux_sym_47 h u.1) (aux_sym_47 h u⁻¹.1) (by rw [← aux_sym_10662 hu hu', Units.mul_inv, aux_sym_324])
    (by rw [← aux_sym_10662 hu' hu, Units.inv_mul, aux_sym_324])

variable (h)
theorem aux_iff_lem_1004 {S T : M.Sub Unit} :
    auxDef_14174 h Unit S ≤ auxDef_14174 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [aux_iff_lem_315, AuxStruct26.Sub.aux_eq_lem_16223]

theorem aux_eq_lem_12557 : auxDef_14174 h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := aux_surjective_lem_58 (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, aux_iff_lem_1004, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem aux_eq_lem_6125 (S : M.Sub Unit) : auxDef_14174 h Unit (S ⊓ a ⊔ b) = auxDef_14174 h Unit S :=
  le_antisymm ((aux_iff_lem_1004 h).2 inf_le_left)
    ((aux_iff_lem_1004 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem aux_lem_26527 (S : M.Sub Unit) : aux_sym_6360 (auxDef_14174 h Unit S) = aux_sym_6360 (S ⊓ a) - aux_sym_6360 (S ⊓ b) := by
  simp only [aux_eq_lem_3470, AuxStruct26.Sub.aux_eq_lem_16223]
end AuxStruct247

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem aux_lem_381 {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]
    (T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A) (V : Submodule (aux_sym_7328 p) A)
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), aux_sym_2167 T ξ ∈ V) (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) :
    T I ∈ V :=
  AuxNs4229.aux_lem_381 (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem sum_eq_of_finset_lem_119 {A ι : Type} [Ring A] [Algebra (aux_sym_7328 p) A] (s : Finset ι)
    (T : ι → aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A) (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_sym_2167 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, aux_sym_2167 (T i) ξ :=
  map_sum (AuxNs4229.aux_sym_2124 ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem aux_eq_lem_620 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25)
    (hT : ∀ I, T I ∈ submoduleSubalgebraDef_5 b a) (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_sym_2167 (T.mapRange (aux_sym_47 h) aux_sym_2933) ξ = aux_sym_47 h (aux_sym_2167 T ξ) := by
  simp only [aux_sym_2167, aux_sym_9450.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    sum_eq_of_finset_lem_37 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (aux_eq_lem_12521 _ (hT I)).symm

theorem aux_eq_lem_3786 {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]
    {T T' : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A} {x y : A}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), x * aux_sym_2167 T ξ * y = aux_sym_2167 T' ξ)
    (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (AuxNs4229.aux_eq_lem_11892 (p := p) (x := T.mapRange
    (LinearMap.mulRight (aux_sym_7328 p) y ∘ₗ LinearMap.mulLeft (aux_sym_7328 p) x) (map_zero _))
    fun ξ => by rw [← AuxNs4229.finsupp_eq_of_linear_map_lem]; exact h ξ) I

theorem aux_lem_30607 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {ι : Type} (G : AuxNs3239 M ι)
    (F : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → M.toAuxStruct26.subalgebraDef_25)
    (Q : aux_sym_9450.aux_sym_87 (auxDef_1572 j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = aux_sym_2167 co ξ) :
    ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25, (∀ ξ, F ξ = aux_sym_2167 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ aux_sym_6589 using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    aux_eq_lem_3786 fun ξ => by
      rw [← aux_sym_6589 k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' aux_sym_8036 => ?_⟩
  · rw [AuxNs4229.sum_eq_lem_493 G (F ξ), sum_eq_of_finset_lem_119]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [sum_eq_of_finset_lem_119]; exact Finset.sum_congr rfl fun h _ => aux_sym_6589 h h' ξ
  · contrapose! aux_sym_8036
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) aux_sym_8036)]
      · simp [mul_assoc, G.aux_sym_8686 k h (Ne.symm hk)]
    · simp [← mul_assoc, G.aux_sym_8686 h' k' hk']
end Poly

end aux_sym_4249.AuxNs4096.AuxNs5507.SubmoduleAlgHomNs3
