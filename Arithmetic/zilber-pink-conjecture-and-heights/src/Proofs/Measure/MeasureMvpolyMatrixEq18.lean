module

public import Proofs.Measure.MeasureMvpolyMatrix38
public import Proofs.Measure.MeasureMatrixSubmoduleDefs8
public import Proofs.Measure.MeasureLinearMapFilterEq2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem aux_eq_lem_10403 {x x' : aux_sym_8115 p j s → M.toAuxStruct26.W}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), aux_sym_4186 ξ x = aux_sym_4186 ξ x') : x = x' :=
  sub_eq_zero.1 <| aux_eq_zero_lem_1256 fun ξ => by simpa [aux_sym_4186, smul_sub, sub_eq_zero] using h ξ

theorem aux_eq_lem_15902 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (f : M.toAuxStruct26.subalgebraDef_25)
    (x : aux_sym_8115 p j s → M.toAuxStruct26.W) :
    aux_sym_4186 ξ (fun I => f.1 (x I)) = f.1 (aux_sym_4186 ξ x) := by
  simp [aux_sym_4186, map_sum]

theorem aux_mem_lem_1467 {S : M.Sub Unit} {x : aux_sym_8115 p j s → M.toAuxStruct26.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (fun _ : Unit => aux_sym_4186 ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (aux_sym_9450.ev (aux_sym_7328 p) (auxDef_1572 j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [aux_sym_4186]

theorem aux_mem_lem_2207 {ι : Type} (G : AuxNs3239 M ι) {H : Set ι} {x : aux_sym_8115 p j s → M.toAuxStruct26.W}
    (h : ∀ ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p), (fun _ : Unit => aux_sym_4186 ξ x) ∈ (G.aux_sym_60 H).1)
    (I : aux_sym_8115 p j s) :
    (fun _ : Unit => x I) ∈ (G.aux_sym_60 H).1 := by
  rw [aux_lem_378 G]
  exact congrFun (aux_eq_lem_10403 (x := fun I => (G.aux_sym_297 H).1 (x I)) fun ξ => by
    rw [aux_eq_lem_15902, (aux_lem_378 G).1 (h ξ)]) I
end Values

section Degree
variable (w : AuxNs218 M j c) {s : B → ℕ}

def auxDef_3705 (I : aux_sym_8115 p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - aux_sym_9450.aux_sym_8248 p I.1 β

theorem aux_eq_lem_14753 (d : B → ℕ) (x : aux_sym_8115 p j s → M.toAuxStruct26.W) (I : aux_sym_8115 p j s) :
    matrixLinearMapSumDef_5 (w.aux_sym_92 s d) x I = (w.G.aux_sym_297 {h | auxDef_3705 I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + aux_sym_9450.aux_sym_8248 p I.1 β} =
      {h | auxDef_3705 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, auxDef_3705]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [sum_eq_of_matrix_lem_36, Finset.sum_eq_single I
    (fun I' _ hI => by simp [AuxNs218.aux_sym_92, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    AuxNs218.aux_sym_92, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem aux_le_lem_2963 (I : aux_sym_8115 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ auxDef_3705 I h β ∧ auxDef_3705 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [auxDef_3705] <;> omega

variable {A : M.Sub (aux_sym_8115 p j s)} {r : ℝ} (Z : AuxNs1544 A r)

theorem aux_eq_lem_7427 (hA : ∀ d, A.matrixDef_198 (w.aux_sym_92 s d) ≤ A) :
    ∃ G : AuxNs3239 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrixLinearMapSumDef_5 (w.aux_sym_92 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (auxDef_3705 (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have h_step_50080 I h (hh : h ∈ w.G.π.support) : auxDef_3705 I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have aux_sym_5931 d y I : Z.rep ((g d).1 y) I = (w.G.aux_sym_297 {h | auxDef_3705 I h = d}).1 (Z.rep y I) := by
    rw [hg, aux_eq_lem_14753]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.aux_sym_297 ({h | auxDef_3705 I h = d} ∩ {h | auxDef_3705 I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [aux_sym_5931, aux_sym_5931, aux_eq_lem_11277]
  have off d (hd : d ∉ D) : g d = 0 := Z.aux_eq_lem_11411 fun y => funext fun I => by
    rw [aux_sym_5931, aux_eq_zero_lem_2166 (s := {h | auxDef_3705 I h = d}) _ fun h hh e => hd (e ▸ h_step_50080 I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, aux_sym_8686 := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.aux_eq_lem_11411 fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, aux_sym_5931]
  · refine Z.aux_eq_lem_11411 fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | auxDef_3705 I h = d} ∩ {h | auxDef_3705 I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), aux_sym_6965]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.aux_eq_lem_11411 fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (sum_eq_of_finset_lem_160 w.G _ (h_step_50080 I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      aux_sym_5931] at e ⊢
    simp [e]
end Degree

variable {w : AuxNs218 M j c} {s : B → ℕ} (C : AuxNs39 w s) {r : ℝ} (Z : AuxNs1544 C.𝕄 r)

structure AuxNs388 (a : AuxStruct337 Z.N j) : Prop where
  aux_sym_5325 : ∀ d y, Z.rep ((a.G.π d).1 y) = matrixLinearMapSumDef_5 (w.aux_sym_92 _ d) (Z.rep y)
  val : ∀ (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) y,
    aux_sym_4186 ξ (Z.rep ((aux_sym_2167 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) (Z.rep y))

theorem aux_lem_25460 : ∃ T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ Z.N.toAuxStruct26.subalgebraDef_25,
    (∀ J y, Z.rep ((T J).1 y) = matrixLinearMapSumDef_5 (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) y,
      aux_sym_4186 ξ (Z.rep ((aux_sym_2167 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (aux_sym_4186 (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.aux_sym_472 J)
  have hT J (aux_sym_5952 : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    aux_sym_5952 (Z.aux_eq_lem_11411 fun y => by rw [ht, h0]; funext I; simp [sum_eq_of_matrix_lem_36])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, aux_sym_2167, aux_sym_9450.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem aux_exists_lem_147 : ∃ a : AuxStruct337 Z.N j, AuxNs388 C Z a := by
  obtain ⟨G, hG⟩ := aux_eq_lem_7427 w Z C.aux_sym_6678
  obtain ⟨T, aux_sym_9572, aux_sym_10464⟩ := aux_lem_25460 C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, aux_sym_10464⟩⟩
  · exact Z.aux_eq_lem_11411 fun y => by rw [aux_sym_9572, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.aux_eq_lem_11411 fun y => aux_eq_lem_10403 fun ξ => ?_
    change aux_sym_4186 ξ (Z.rep ((aux_sym_2167 T (ε + ε')).1 y)) = aux_sym_4186 ξ (Z.rep ((aux_sym_2167 T ε).1 ((aux_sym_2167 T ε').1 y)))
    rw [aux_sym_10464, aux_sym_10464, aux_sym_10464, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.aux_eq_lem_11411 fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [aux_sym_9572, hG]
    exact C.hom _ (Z.rep_mem y) I d

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6414
