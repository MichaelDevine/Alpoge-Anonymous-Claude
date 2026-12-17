module

public import Proofs.Measure.MeasureMvpolyMatrix11
public import Proofs.Measure.MeasureMatrixSubmoduleDefs
public import Proofs.Measure.MeasureLinearMapFilterEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem aux_eq_lem_9480 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (x x' : aux_sym_8115 p j s → M.toAuxStruct26.W) : aux_sym_4186 ξ (x - x') = aux_sym_4186 ξ x - aux_sym_4186 ξ x' := by
  simp only [aux_sym_4186, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem aux_eq_lem_10403 {x x' : aux_sym_8115 p j s → M.toAuxStruct26.W} (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), aux_sym_4186 ξ x = aux_sym_4186 ξ x') : x = x' :=
  sub_eq_zero.1 (aux_eq_zero_lem_1256 fun ξ => by rw [aux_eq_lem_9480, h, sub_self])

theorem aux_eq_lem_15902 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (f : M.toAuxStruct26.subalgebraDef_25) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) :
    aux_sym_4186 ξ (fun I => f.1 (x I)) = f.1 (aux_sym_4186 ξ x) := by
  simp only [aux_sym_4186, map_sum, map_smul]

theorem aux_mem_lem_1467 {S : M.Sub Unit} {x : aux_sym_8115 p j s → M.toAuxStruct26.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (fun _ : Unit => aux_sym_4186 ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [aux_sym_4186, Finset.sum_apply, Pi.smul_apply]) sum

theorem aux_mem_lem_2207 {ι : Type} (G : AuxNs3239 M ι) {H : Set ι} {x : aux_sym_8115 p j s → M.toAuxStruct26.W}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), (fun _ : Unit => aux_sym_4186 ξ x) ∈ (G.aux_sym_60 H).1) (I : aux_sym_8115 p j s) :
    (fun _ : Unit => x I) ∈ (G.aux_sym_60 H).1 :=
  (aux_lem_378 G).2 (congrFun (aux_eq_lem_10403 fun ξ => (aux_eq_lem_15902 ξ (G.aux_sym_297 H) x).trans ((aux_lem_378 G).1 (h ξ))) I)
end Values

section Degree
variable (w : AuxNs218 M j c) {s : B → ℕ}

theorem aux_eq_lem_2637 (d : B → ℕ) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) (I : aux_sym_8115 p j s) : matrixLinearMapSumDef_5 (w.aux_sym_92 s d) x I =
    (w.G.aux_sym_297 {h | ∀ β, h β * p ^ j β + s β = d β + aux_sym_9450.aux_sym_8248 p I.1 β}).1 (x I) := by
  classical
  rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [AuxNs218.aux_sym_92, Matrix.diagonal_apply_eq]
  · rw [AuxNs218.aux_sym_92, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def auxDef_3705 (I : aux_sym_8115 p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - aux_sym_9450.aux_sym_8248 p I.1 β

theorem aux_eq_lem_14753 (d : B → ℕ) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) (I : aux_sym_8115 p j s) :
    matrixLinearMapSumDef_5 (w.aux_sym_92 s d) x I = (w.G.aux_sym_297 {h | auxDef_3705 I h = d}).1 (x I) := by
  have aux_sym_1626 : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + aux_sym_9450.aux_sym_8248 p I.1 β} = {h | auxDef_3705 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, auxDef_3705, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [aux_eq_lem_2637, aux_sym_1626]

omit [Fintype B] [Fact p.Prime] in
theorem aux_le_lem_2963 (I : aux_sym_8115 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ auxDef_3705 I h β ∧ auxDef_3705 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [auxDef_3705]
  omega

variable {A : M.Sub (aux_sym_8115 p j s)} {r : ℝ} (Z : AuxNs1544 A r)

theorem aux_eq_lem_7427 (hA : ∀ d, A.matrixDef_198 (w.aux_sym_92 s d) ≤ A) :
    ∃ G : AuxNs3239 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrixLinearMapSumDef_5 (w.aux_sym_92 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.aux_sym_92 s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ auxDef_3705 (Finset.univ : Finset (aux_sym_8115 p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.aux_eq_lem_11411 fun y => funext fun I => by
    have zero : w.G.aux_sym_297 {h | auxDef_3705 I h = d} = 0 := aux_eq_zero_lem_2166 w.G fun h hh (e : auxDef_3705 I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, aux_eq_lem_14753, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.aux_sym_297 ({h | auxDef_3705 I h = d} ∩ {h | auxDef_3705 I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← aux_eq_lem_11277, ← aux_eq_lem_14753, ← aux_eq_lem_14753, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.aux_eq_lem_11411 fun y => funext fun I => ?_,
    fun d d' hd => Z.aux_eq_lem_11411 fun y => funext fun I => ?_, Z.aux_eq_lem_11411 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, aux_eq_lem_14753]
  · have empty : {h | auxDef_3705 I h = d} ∩ {h | auxDef_3705 I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, aux_sym_6965]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_eq_of_finset_lem_160 w.G (auxDef_3705 I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, aux_eq_lem_14753]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : AuxNs218 M j c} {s : B → ℕ} (C : AuxNs39 w s) {r : ℝ} (Z : AuxNs1544 C.𝕄 r)

structure AuxNs388 (a : AuxStruct337 Z.N j) : Prop where
  aux_sym_5325 : ∀ d y, Z.rep ((a.G.π d).1 y) = matrixLinearMapSumDef_5 (w.aux_sym_92 _ d) (Z.rep y)
  val : ∀ (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) y,
    aux_sym_4186 ξ (Z.rep ((aux_sym_2167 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) (Z.rep y))

theorem aux_lem_25460 : ∃ T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ Z.N.toAuxStruct26.subalgebraDef_25,
    (∀ J y, Z.rep ((T J).1 y) = matrixLinearMapSumDef_5 (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) y,
      aux_sym_4186 ξ (Z.rep ((aux_sym_2167 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.aux_sym_472 J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun aux_sym_5952 => Z.aux_eq_lem_11411 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 aux_sym_5952]
    exact funext fun I => by simp [sum_eq_of_matrix_lem_36]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), aux_sym_2167, aux_sym_9450.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem aux_exists_lem_147 : ∃ a : AuxStruct337 Z.N j, AuxNs388 C Z a := by
  obtain ⟨G, hG⟩ := aux_eq_lem_7427 w Z C.aux_sym_6678
  obtain ⟨T, hT, val⟩ := aux_lem_25460 C Z
  refine ⟨⟨G, T, ⟨Z.aux_eq_lem_11411 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.aux_eq_lem_11411 fun y => aux_eq_lem_10403 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((aux_sym_2167 T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.aux_eq_lem_11411 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
