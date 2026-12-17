module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe10
public import Proofs.General.NnrealIInfISupEq
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureDistNnrealNeZero2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Measure.MeasurePolyMatrixNeZero2
import Proofs.Measure.MeasureMatrixFilterDefs8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1981

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_1069
open AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_27151 {K : Type} [Field K] {M : aux_sym_3844 K} {y : M.F} {ρ R : ℕ} (h : aux_sym_10033.AuxNs2652 y ρ)
    (hρ : ρ ≤ R) : aux_sym_10033.AuxNs2652 y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem aux_eq_lem_6349 {K : Type} [Field K] {M : aux_sym_3844 K} {y : M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 y R) :
    aux_sym_10033.aux_decl_664 R y = y := by
  unfold aux_sym_10033.aux_decl_664
  rw [AuxNs1028.AuxNs2793.aux_eq_lem_10710 h]
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_eq_lem_12189]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem of_list_lem_12 {K : Type} [Field K] {M : aux_sym_3844 K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, aux_sym_10033.AuxNs2652 (u i) R) (l : List ι) :
    aux_sym_10033.AuxNs2652 ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using AuxNs6519.aux_lem_8914
  | cons a l ih =>
    have h := aux_lem_19965 (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem aux_lem_24703 {Γ : Type} {Z : aux_sym_1797 → Γ} {y : w.A.M.F} (h : aux_sym_34 Z y) (t : ℝ≥0) (R : ℕ) :
    aux_sym_34 Z (aux_sym_10033.aux_decl_664 R (t • y)) := by
  intro g hg
  have e : g • aux_sym_10033.aux_decl_664 R (t • y) = aux_sym_10033.aux_decl_664 R (g • (t • y)) := by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22]
    exact AuxNs1811.aux_eq_lem_7620 (w.A.act.hom g) (w.A.fld_1840 g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem aux_lem_2049 {ι Γ : Type} (Z : aux_sym_1797 → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, aux_sym_34 Z (u i)) :
    aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact aux_sym_9332 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_5795, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem aux_lem_3162 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, aux_sym_1797 → Γ' α) (hA : AuxNs2909 fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : AuxNs2909 (aux_sym_352 (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (aux_iff_lem_1763 (E := A)).mp hA
  have h2 := aux_lem_17925 hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : AuxNs2909 (aux_sym_352 (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨aux_sym_8118, -, hI⟩ := aux_sym_3104.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (aux_lem_22342 _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact aux_sym_3104.mpr ⟨hpi.1 a, aux_sym_8118, hI'⟩

theorem eq_of_matrix_det_lem_22 {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, aux_sym_10033.AuxNs2652 (y v) R₁) (h₂ : ∀ v, aux_sym_10033.AuxNs2652 (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₁ h₁).aux_sym_228.aux_sym_347 p = (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₂ h₂).aux_sym_228.aux_sym_347 p := by
  have hd := aux_sym_10033.dist_sum_le_lem_20 (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₁ h₁) (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₁ h₁).z v) ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) : (x ⊞₂ y).aux_sym_2728 = x.aux_sym_2728 ⊞₂ y.aux_sym_2728 := by
  unfold aux_sym_6440.aux_sym_2728
  rw [aux_sym_6440.aux_eq_lem_14433, aux_sym_7494 x (y.aux_sym_366 (-y.aux_sym_181)), aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.aux_eq_lem_752,
    aux_sym_6440.aux_eq_lem_2289, aux_sym_7494 y x]
  congr 1
  ring

theorem eq_of_nnreal_list_lem_3 {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).aux_sym_2728).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).aux_sym_2728 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [aux_sym_6440.aux_eq_zero_lem_1335, aux_sym_10020.eq_zero_of_nnreal_lem]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, aux_eq_lem_4237, aux_sym_10020.aux_sym_7451]

end aux_sym_10207.AuxNs1981
