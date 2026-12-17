module

public import Proofs.Measure.MeasureZmodPrime191
public import Proofs.Metric.DistNnrealFinset14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (sum_eq_lem_898 aux_decl_646 auxDef_4865 detDef_13 nnrealDef_183 auxDef_8489)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_9460 aux_sym_27 aux_eq_lem_8263)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs6519

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k m : ℕ}

def matrixDef_48 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem aux_eq_lem_13477 (i : Fin (m + 1)) :
    aux_sym_10033.aux_sym_439 (auxDef_10778 K i : OnePoint K) = aux_sym_9362 K (matrixDef_48 i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [aux_eq_lem_9460, auxDef_10778, matrixDef_48]

theorem aux_le_lem_5557 (i : Fin (m + 1)) : aux_sym_109 (matrixDef_48 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.isLt
  fin_cases a <;> fin_cases b <;> simp [matrixDef_48]; omega

theorem aux_lem_17706 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (detDef_13 c h U).aux_sym_10349 (x, 1) :=
  ⟨fun e => one_ne_zero (congrArg Prod.snd e), fun v e => hx v <| by
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, detDef_13, aux_eq_lem_9460, ← sub_eq_add_neg, sub_eq_zero] using e⟩

theorem eq_of_nnreal_lem_145 [Infinite K] (hM : M.aux_sym_127 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ}
    {z : ι → M.F} {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K}
    (hx : ∀ v, x ≠ ν (σ v)) :
    nnrealDef_183 hM ν ϑ r z σ x = (ϑ • (detDef_13 _ h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (x, 1)).aux_sym_366 (-(r * ϑ)) := by
  rw [aux_eq_lem_10535 hM h]
  congr 2
  exact aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_17706 h _ hx)

theorem aux_eq_lem_13666 {W : AuxStruct53 K} (g : auxDef_4947) (z : W.M.F) (a : ℝ) :
    aux_sym_6440.aux_sym_294 ((g • z).step a) = g • (aux_sym_6440.aux_sym_294 (z.step a) : W.M.F) :=
  aux_sym_6440.ext <| funext fun b => by
    simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_4019]
    split_ifs <;> simp

end Field

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {k m : ℕ}

theorem aux_eq_lem_1118 {σ : Fin k → Fin (m + 1)} (h : Function.Injective (auxDef_10778 ℚ ∘ σ))
    {U : Fin k → A.M.Sub Unit} (hU : ∀ v, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (U v))) :
    ∃ E : aux_sym_279.AuxNs3693 A k, E.toAuxStruct29 = detDef_13 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.aux_sym_9587 v = matrixDef_48 (σ v) :=
  ⟨⟨detDef_13 _ h U, fun v => matrixDef_48 (σ v), fun v => aux_eq_lem_13477 (σ v),
    fun _ => by simp [matrixDef_48], hU, m + 1, fun v => aux_le_lem_5557 (σ v)⟩,
    rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → auxDef_4947) {σ : Fin (2 * r) → Fin (m + 1)}

theorem sum_eq_lem_289 (hA : aux_decl_646 d C) (aux_sym_4395 : 0 < ϑ) (fin : A.AuxNs1526 z₀)
    (aux_sym_5647 : auxDef_4865 z₀ ϑ (r * ϑ)) :
    (∀ v, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨hfin, hsum⟩ := sum_eq_lem_898 hA fin (NNReal.coe_pos.2 aux_sym_4395) aux_sym_5647
  refine ⟨fun v => ?_, hsum ▸ congrArg _ (Finset.sum_congr rfl fun v _ => ?_)⟩ <;> erw [aux_eq_lem_13666]
  exacts [(hfin _).aux_sym_192 _, d.aux_eq_lem_5493 _ (hfin _)]

theorem log_le_lem_269 (hA : aux_decl_646 d C) (aux_sym_4395 : 0 < ϑ) (fin : A.AuxNs1526 z₀)
    (aux_sym_5647 : auxDef_4865 z₀ ϑ (r * ϑ)) (h : Function.Injective (auxDef_10778 ℚ ∘ σ)) :
    A.AuxNs1526 (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  have aux_sym_9320 := sum_eq_lem_289 (σ := σ) g hA aux_sym_4395 fin aux_sym_5647
  obtain ⟨E, hE, hH, -⟩ := aux_eq_lem_1118 h aux_sym_9320.1
  have h0 : ∀ v, (0 : ℚ) ≠ auxDef_10778 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have h_step_23817 : nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ 0 =
      (ϑ • E.aux_sym_347 (aux_sym_154 (0, 1))).aux_sym_366 (-(r * ϑ)) := by simp [eq_of_nnreal_lem_145 A.mass h h0, hE, aux_sym_154]
  have aux_sym_4364 := hA.fld_2069 E (0, 1) (isCoprime_zero_left.2 isUnit_one)
    (by simpa [aux_sym_154, hE] using aux_lem_17706 h _ h0)
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, hE, detDef_13, hH, ht] at aux_sym_4364
  refine ⟨h_step_23817 ▸ ((aux_sym_279.aux_lem_29929 _ E.fin _).smul _).aux_sym_366 _, ?_⟩
  rw [h_step_23817, d.aux_sym_2338, ← aux_sym_9320.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [hE, detDef_13] using aux_sym_4364) ϑ.2

theorem dist_le_lem_363 (P : Nat.Primes) (h : Function.Injective (auxDef_10778 ℚ ∘ σ))
    (h' : Function.Injective (auxDef_10778 (aux_sym_7243 P) ∘ σ)) {E : aux_sym_279.AuxNs3693 A (2 * r)}
    (hE : E.toAuxStruct29 = detDef_13 _ h (aux_sym_5829 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.aux_sym_9587 v = matrixDef_48 (σ v))
    {δ : ℝ} (hδ : ∀ E' : aux_sym_10033.AuxStruct29 (A.res P).M (2 * r), E.AuxNs3959 P E' → ∀ x : ℤ × ℤ,
      E'.aux_sym_10349 (x.1, x.2) → dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 x))) (E'.aux_sym_347 (x.1, x.2)) ≤ δ) (x : ℕ)
    (hx : ∀ v, (x : aux_sym_7243 P) ≠ auxDef_10778 _ (σ v)) :
    dist (A.auxDef_6224 P (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (nnrealDef_183 (A.res P).mass (auxDef_10778 _) ϑ r (fun i => g i • A.auxDef_6224 P z₀) σ x) ≤ ϑ * δ := by
  have red : E.AuxNs3959 P (detDef_13 _ h' (aux_sym_5829 ϑ r (fun i => g i • A.auxDef_6224 P z₀) σ)) :=
    ⟨fun v => hg v ▸ aux_eq_lem_13477 (σ v), fun v => by
      show aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (g (σ v) • A.auxDef_6224 P z₀) v) = A.auxDef_6224 P (E.toAuxStruct29.z v)
      rw [hE, ← aux_eq_lem_8263]; exact (aux_sym_279.aux_eq_lem_400 P _).symm, (congrArg aux_sym_10033.AuxStruct29.R hE).symm⟩
  have hxQ : ∀ v, (x : ℚ) ≠ auxDef_10778 ℚ (σ v) := fun v e => hx v (by rw [Nat.cast_inj.1 e]; rfl)
  have key := hδ _ red (x, 1) (by simpa using aux_lem_17706 h' _ hx)
  simp only [hE, aux_sym_154, Int.cast_natCast, Int.cast_one] at key
  rw [eq_of_nnreal_lem_145 A.mass h hxQ, eq_of_nnreal_lem_145 (A.res P).mass h' hx, aux_sym_279.aux_eq_lem_16622,
    aux_sym_279.eq_of_nnreal_lem_449, aux_sym_6440.dist_eq_lem_94, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left key ϑ.2

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs57
