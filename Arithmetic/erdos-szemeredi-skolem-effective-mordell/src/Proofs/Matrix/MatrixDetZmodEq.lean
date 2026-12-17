module

public import Proofs.Measure.MeasureDetPrimeNe
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureFilterDistExists2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

theorem aux_eq_lem_15758 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (hM : M.aux_sym_127 = 1) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v)) {s : K × K} (hs : s ≠ 0) :
    auxDef_205 hM N D.z s = (D.h hM).aux_sym_347 s :=
  aux_eq_lem_6417 hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def matrixDef_90 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem aux_eq_lem_4589 (K : Type) [Field K] (v : Fin 3) : aux_sym_10033.aux_sym_439 (aux_sym_5246 K v) = aux_sym_9362 K (matrixDef_90 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [aux_sym_5246, aux_sym_10033.aux_sym_439, matrixDef_90, aux_sym_9362]
theorem det_eq_lem_72 (v : Fin 3) : (matrixDef_90 v).det = 1 := by
  fin_cases v <;> simp [matrixDef_90]
theorem aux_le_lem_5720 (v : Fin 3) : aux_sym_109 (matrixDef_90 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_90]
theorem aux_ne_zero_lem_1081 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : aux_sym_279} {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} {l : ℝ≥0} {ρ : ℕ}
theorem aux_eq_lem_13279 (P : Nat.Primes) (h : Loc Z) : A.auxDef_6224 P (aux_sym_5829 A.toAuxStruct53 l Z) = aux_sym_5829 (A.res P) l Z := by
  rw [aux_sym_5829, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_279.aux_eq_lem_1852 P (aux_sym_1256.aux_lem_15041 h), aux_sym_5829]
theorem aux_eq_lem_10351 (P : Nat.Primes) (y : A.M.F) : A.auxDef_6224 P (aux_sym_267 ρ y) = aux_sym_267 ρ (A.auxDef_6224 P y) := by
  rw [aux_sym_267, aux_sym_267, aux_sym_279.eq_of_nnreal_lem_417, aux_sym_279.aux_eq_lem_8951]

theorem aux_le_lem_7191 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set aux_sym_247)) :
    A.AuxNs1526 (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) ∧
    d.D (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) ≤ C * (aux_sym_10020.aux_sym_2804 (aux_sym_5829 A.toAuxStruct53 l Z) + 1) ∧
    ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit ((aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)).step a) := by
  have on := aux_sym_1917.aux_lem_28911 (aux_sym_1256.iff_of_finset_lem_54.1 h)
  have aux_sym_10396 := on.aux_sym_226 (ξ := l) (by positivity)
  rw [aux_sym_5829, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.aux_sym_8746 _ 1 0 one_pos ρ ⟨I, aux_sym_10396⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [aux_sym_267, aux_sym_6440.aux_sym_7525]
  split_ifs
  exacts [AuxStruct26.AuxNs457.top _, .gen ⟨_, _, ⟨I, aux_sym_10396⟩, aux_sym_10396, rfl⟩, .bot _]

theorem aux_lem_17047 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (h : Loc Z) : A.AuxNs1526 (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [aux_sym_5829, aux_sym_10020.nnreal_eq_zero_lem_2]
    exact (aux_sym_279.AuxNs1526.aux_sym_256.aux_decl_82 0 one_pos).aux_decl_133 ρ
  · exact (aux_le_lem_7191 hA hl h.choose_spec).1

theorem zmod_le_lem_31 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.AuxNs1526 (y v))
    (hρ : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) (P : Nat.Primes) : aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) y (0, 1)) ≤
      aux_sym_10020.aux_sym_2804 (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (aux_sym_5246 _) (fun v => A.auxDef_6224 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := aux_lem_22550 (M := A.M) aux_injective_lem_281 (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := aux_lem_22550 (M := (A.res P).M) aux_injective_lem_281 (ρ := fun _ => ρ)
    fun v => aux_sym_279.aux_lem_9393 P (hρ v)
  let E : aux_sym_279.AuxNs3693 A 3 := ⟨D, matrixDef_90, fun v => (hg v).trans (aux_eq_lem_4589 ℚ v), det_eq_lem_72, hf, 1, aux_le_lem_5720⟩
  obtain ⟨aux_sym_3986, h0, -, hP⟩ := hA.goodReduction E
  have aux_sym_10411 := (hP P D' ⟨fun v => (hg' v).trans (aux_eq_lem_4589 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (aux_ne_zero_lem_1081 ℚ) (aux_ne_zero_lem_1081 _)
  rw [← aux_eq_lem_15758 _ D' hg' (aux_ne_zero_lem_1081 _), ← aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ), hz'] at aux_sym_10411
  rw [aux_eq_lem_7822 (A.res P).mass P aux_injective_lem_281 fun v => ⟨ρ, aux_sym_279.aux_lem_9393 P (hρ v)⟩]
  exact le_of_sq_le_sq (aux_sym_10411.ge.trans' (by linarith [h0 P])) (aux_sym_6881 _)

end aux_sym_4249.AuxNs1028
