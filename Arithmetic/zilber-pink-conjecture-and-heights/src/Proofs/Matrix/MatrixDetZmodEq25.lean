module
public import Proofs.Measure.MeasureDetPrimeNe3
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_15041)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020

theorem aux_eq_lem_15758 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (hM : M.aux_sym_127 = 1) {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v)) {s : K × K} (hs : s ≠ 0) :
    auxDef_205 hM N D.z s = (D.h hM).aux_sym_347 s :=
  aux_eq_lem_6417 hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def matrixDef_90 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem aux_eq_lem_4589 (K : Type) [Field K] (v : Fin 3) : aux_sym_10033.aux_sym_439 (aux_sym_5246 K v) = aux_sym_9362 K (matrixDef_90 v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixDef_90, aux_sym_5246, aux_sym_10033.aux_sym_439, aux_sym_9362]
theorem det_eq_lem_72 (v : Fin 3) : (matrixDef_90 v).det = 1 := by
  fin_cases v <;> simp [matrixDef_90, Matrix.det_fin_two]
theorem aux_le_lem_5720 (v : Fin 3) : aux_sym_109 (matrixDef_90 v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixDef_90]
theorem aux_ne_zero_lem_1081 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : aux_sym_279} {Γ : Type} {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} {l : ℝ≥0} {ρ : ℕ}
theorem aux_eq_lem_13279 (P : Nat.Primes) (h : Loc Z) : A.auxDef_6224 P (aux_sym_5829 A.toAuxStruct53 l Z) = aux_sym_5829 (A.res P) l Z := by
  rw [aux_sym_5829, aux_sym_5829, A.eq_of_nnreal_lem_449, A.aux_eq_lem_1852 P (aux_sym_1256.aux_lem_15041 h)]
theorem aux_eq_lem_10351 (P : Nat.Primes) (y : A.M.F) : A.auxDef_6224 P (aux_sym_267 ρ y) = aux_sym_267 ρ (A.auxDef_6224 P y) := by
  rw [aux_sym_267, aux_sym_267, A.eq_of_nnreal_lem_417, A.aux_eq_lem_8951]

private theorem eq_of_nnreal_lem_192 {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).aux_decl_82 1 0 one_pos = c • y.aux_decl_82 (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine aux_sym_6440.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_eq_lem_12189]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem eq_of_nnreal_lem_310 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).aux_decl_133 (c * B) = c • y.aux_decl_133 B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_sym_7525, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem aux_le_lem_7191 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set aux_sym_247)) :
    A.AuxNs1526 (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) ∧
    d.D (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) ≤ C * (aux_sym_10020.aux_sym_2804 (aux_sym_5829 A.toAuxStruct53 l Z) + 1) ∧
    ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit ((aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)).step a) := by
  have on : (aux_sym_1917.F (Setoid.ker Z)).AuxNs6217 I := aux_sym_1917.aux_lem_28911 (aux_sym_1256.iff_of_finset_lem_54.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.aux_sym_8746 _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z) =
      l • ((A.F (aux_sym_1917.F (Setoid.ker Z))).aux_decl_82 (1 / l) 0 hl').aux_decl_133 (ρ / l) := by
    rw [aux_sym_267, aux_sym_5829, eq_of_nnreal_lem_192 hl, ← eq_of_nnreal_lem_310 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.aux_sym_2338 l 0 (((A.F (aux_sym_1917.F (Setoid.ker Z))).aux_decl_82 (1 / l) 0 hl').aux_decl_133 (ρ / l))
    rw [aux_sym_6440.aux_eq_lem_6083] at sc
    rw [sc, aux_sym_5829, aux_sym_10020.aux_eq_lem_14871]
    have h_step_17229 : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (aux_sym_10020.aux_sym_2804 (A.F (aux_sym_1917.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD h_step_17229.le
      _ = C * (l * aux_sym_10020.aux_sym_2804 (A.F (aux_sym_1917.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [aux_sym_6440.aux_sym_10291 hl, aux_sym_6440.aux_sym_7525]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem aux_lem_17047 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) (h : Loc Z) : A.AuxNs1526 (aux_sym_267 ρ (aux_sym_5829 A.toAuxStruct53 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [aux_sym_5829, aux_sym_10020.zero_smul']
    exact (aux_sym_279.AuxNs1526.aux_sym_256.aux_decl_82 0 one_pos).aux_decl_133 ρ
  · obtain ⟨I, hI⟩ := h
    exact (aux_le_lem_7191 hA hl hI).1

theorem zmod_le_lem_31 {d : AuxNs273 A} {C : ℝ} (hA : d.aux_decl_646 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.AuxNs1526 (y v))
    (hρ : ∀ v, aux_sym_10033.AuxNs2652 (y v) ρ) (P : Nat.Primes) : aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) y (0, 1)) ≤
      aux_sym_10020.aux_sym_2804 (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (aux_sym_5246 _) (fun v => A.auxDef_6224 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := aux_lem_22550 aux_injective_lem_281 hρ
  let E : aux_sym_279.AuxNs3693 A 3 :=
    { D with aux_sym_9587 := matrixDef_90, cast v := (hg v).trans (aux_eq_lem_4589 ℚ v), one := det_eq_lem_72, fin v := hz ▸ hf v, H := 1,
             bound := aux_le_lem_5720 }
  obtain ⟨D', hg', hz', hR'⟩ := aux_lem_22550 (K := AlgebraicClosure (ZMod P)) aux_injective_lem_281
    fun v => A.aux_lem_9393 P (hρ v)
  have red : E.AuxNs3959 P D' :=
    ⟨fun v => (hg' v).trans (aux_eq_lem_4589 _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨aux_sym_3986, h_step_36500, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (aux_sym_10033.aux_sym_283 ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (aux_ne_zero_lem_1081 ℚ) (aux_sym_10033.aux_ne_zero_lem_515 _)
  rw [aux_eq_lem_7822 (A.res P).mass P aux_injective_lem_281 (fun v => ⟨ρ, A.aux_lem_9393 P (hρ v)⟩), ← hz',
    aux_eq_lem_15758 _ D' hg' (aux_sym_10033.aux_ne_zero_lem_515 _), ← hz, aux_eq_lem_15758 _ D hg (aux_ne_zero_lem_1081 ℚ)]
  exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1
    (by rw [e]; linarith [h_step_36500 P])

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
