module

public import Proofs.Measure.MeasureZmodPrime21
public import Proofs.Metric.DistNnrealFinset5

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs57
open aux_sym_10020 AuxNs6519

section Field
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k m : ℕ}

def matrixDef_48 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem aux_eq_lem_13477 (i : Fin (m + 1)) : aux_sym_10033.aux_sym_439 (auxDef_10778 K i : OnePoint K) = aux_sym_9362 K (matrixDef_48 i) := by
  rw [aux_eq_lem_9460]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixDef_48, auxDef_10778]

theorem aux_le_lem_5557 (i : Fin (m + 1)) : aux_sym_109 (matrixDef_48 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [matrixDef_48]
  omega

theorem aux_lem_17706 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (detDef_13 c h U).aux_sym_10349 (x, 1) :=
  ⟨aux_ne_zero_lem_515 x, fun v => by simpa [aux_sym_10033.AuxStruct29.aux_sym_378, detDef_13, aux_eq_lem_9460, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem eq_of_nnreal_lem_145 [Infinite K] (hM : M.aux_sym_127 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    nnrealDef_183 hM ν ϑ r z σ x = (ϑ • (detDef_13 _ h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (x, 1)).aux_sym_366 (-(r * ϑ)) := by
  rw [aux_eq_lem_10535 hM h, ← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_17706 h _ hx)]

theorem aux_eq_lem_13666 {W : AuxStruct53 K} (g : auxDef_4947) (z : W.M.F) (a : ℝ) :
    aux_sym_6440.aux_sym_294 ((g • z).step a) = g • (aux_sym_6440.aux_sym_294 (z.step a) : W.M.F) :=
  (aux_sym_6440.aux_eq_lem_1166 _ (W.fld_1840 g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {k m : ℕ}

theorem aux_eq_lem_1118 {σ : Fin k → Fin (m + 1)} (h : Function.Injective (auxDef_10778 ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (U v))) :
    ∃ E : aux_sym_279.AuxNs3693 A k, E.toAuxStruct29 = detDef_13 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.aux_sym_9587 v = matrixDef_48 (σ v) :=
  ⟨{ toAuxStruct29 := detDef_13 _ h U
     aux_sym_9587 := fun v => matrixDef_48 (σ v)
     cast := fun v => aux_eq_lem_13477 (σ v)
     one := fun v => by simp [matrixDef_48]
     fin := hU
     H := m + 1
     bound := fun v => aux_le_lem_5557 (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → auxDef_4947) {σ : Fin (2 * r) → Fin (m + 1)}

theorem sum_eq_lem_289 (hA : aux_decl_646 d C) (aux_sym_4395 : 0 < ϑ) (fin : A.AuxNs1526 z₀) (aux_sym_5647 : auxDef_4865 z₀ ϑ (r * ϑ)) :
    (∀ v, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := sum_eq_lem_898 hA fin (show (0 : ℝ) < ϑ from aux_sym_4395) aux_sym_5647
  simp only [aux_sym_5829, auxDef_8489, aux_eq_lem_13666]
  exact ⟨fun v => (h₁ _).aux_sym_192 _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.aux_eq_lem_5493 _ (h₁ _)⟩

theorem log_le_lem_269 (hA : aux_decl_646 d C) (aux_sym_4395 : 0 < ϑ) (fin : A.AuxNs1526 z₀) (aux_sym_5647 : auxDef_4865 z₀ ϑ (r * ϑ))
    (h : Function.Injective (auxDef_10778 ℚ ∘ σ)) :
    A.AuxNs1526 (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := sum_eq_lem_289 g (σ := σ) hA aux_sym_4395 fin aux_sym_5647
  obtain ⟨E, hE, hH, -⟩ := aux_eq_lem_1118 h h₁
  have off : ∀ v, (0 : ℚ) ≠ auxDef_10778 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : aux_sym_154 (0, 1) = (0, 1) := by simp [aux_sym_154]
  have aux_sym_5734 : E.aux_sym_5734 = 2 * r := by simp [hE, aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_13]
  have aux_sym_1305 := hA.fld_2069 E (0, 1) isCoprime_one_right (by rw [point, hE]; exact aux_lem_17706 h _ off)
  rw [eq_of_nnreal_lem_145 A.mass h off, d.aux_sym_2338]
  refine ⟨((aux_sym_279.aux_lem_29929 _ h₁ _).smul _).aux_sym_366 _, ?_⟩
  rw [point, aux_sym_5734, hH, hE] at aux_sym_1305
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (aux_sym_1305.trans_eq ?_) ϑ.2
  simp [ht, detDef_13]

theorem dist_le_lem_363 (P : Nat.Primes) (h : Function.Injective (auxDef_10778 ℚ ∘ σ))
    (h' : Function.Injective (auxDef_10778 (aux_sym_7243 P) ∘ σ)) {E : aux_sym_279.AuxNs3693 A (2 * r)}
    (hE : E.toAuxStruct29 = detDef_13 _ h (aux_sym_5829 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.aux_sym_9587 v = matrixDef_48 (σ v)) {δ : ℝ}
    (hδ : ∀ E' : aux_sym_10033.AuxStruct29 (A.res P).M (2 * r), E.AuxNs3959 P E' → ∀ x : ℤ × ℤ, E'.aux_sym_10349 (x.1, x.2) →
      dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 x))) (E'.aux_sym_347 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : aux_sym_7243 P) ≠ auxDef_10778 _ (σ v)) :
    dist (A.auxDef_6224 P (nnrealDef_183 A.mass (auxDef_10778 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (nnrealDef_183 (A.res P).mass (auxDef_10778 _) ϑ r (fun i => g i • A.auxDef_6224 P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ auxDef_10778 ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.AuxNs3959 P (detDef_13 _ h' (aux_sym_5829 ϑ r (fun i => g i • A.auxDef_6224 P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ aux_eq_lem_13477 (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [detDef_13, aux_sym_5829, auxDef_8489, aux_sym_279.aux_eq_lem_400, ← aux_eq_lem_8263, aux_sym_279.aux_sym_4084]
  have key := hδ _ red (x, 1) (by simpa using aux_lem_17706 h' _ hx)
  rw [eq_of_nnreal_lem_145 _ h off, eq_of_nnreal_lem_145 _ h' hx, aux_sym_279.aux_eq_lem_16622, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_6440.dist_eq_lem_94,
    aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [aux_sym_154, hE] using key

end aux_sym_4249.aux_sym_1256.AuxNs57
