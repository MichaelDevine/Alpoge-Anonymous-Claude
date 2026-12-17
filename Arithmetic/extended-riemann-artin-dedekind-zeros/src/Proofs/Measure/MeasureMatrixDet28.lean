module

public import Proofs.Measure.MeasureMatrixTendsto14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs1252
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} {σ : AuxNs4239} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section h_step_7922
variable {X X' : aux_sym_5458 A σ} {t : X.AuxNs196 Unit} {t' : X'.AuxNs196 Unit}

def aux_decl_828 (v : ρ → ℤ) (t : X.AuxNs196 Unit) : X.AuxNs196 ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem aux_eq_lem_546 (v : ρ → ℤ) (t : X.AuxNs196 Unit) :
    aux_decl_828 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [aux_decl_828, Matrix.mul_apply]

omit [Fintype ρ] in
theorem aux_sym_2512.aux_decl_828 (h : aux_sym_2512 a X' t' X t) (v : ρ → ℤ) : aux_sym_2512 a X' (aux_decl_828 v t') X (aux_decl_828 v t) := by
  rw [aux_eq_lem_546, aux_eq_lem_546]; exact h.mul _

theorem AuxNs5455.aux_decl_828 (h : AuxNs5455 σ a t) (v : ρ → ℤ) : AuxNs5455 σ a (aux_decl_828 v t) := by
  rw [aux_eq_lem_546]; exact (AuxNs5455.mul (by simpa using aux_lem_12576 σ 1) (of_matrix_lem_163 _) h).mono (by simp)

theorem of_matrix_lem_283 [DecidableEq ρ] {φ : ℝ} {s : X.AuxNs196 ρ} (h : ∀ j, aux_sym_2512 a (aux_sym_5458.top A σ Unit)
    (aux_decl_828 (X := aux_sym_5458.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixDef_326 σ Unit φ)) X s) :
    aux_sym_2512 a (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) X s := by
  refine zero_add a ▸ (aux_sym_2512.aux_lem_1078 (X := aux_sym_5458.aux_decl_341 fun _ : ρ => aux_sym_5458.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨aux_sym_5458.aux_iff_lem_22.2 fun _ => aux_lem_554 _, ?_⟩).trans' (aux_sym_2512.aux_decl_341 h)
  funext k
  simp [aux_sym_9294, aux_sym_3327, aux_decl_828, aux_eq_lem_14769, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end h_step_7922

theorem aux_lem_25752 (v : ρ → ℤ) (φ : ℝ) :
    aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (aux_decl_828 (X := aux_sym_5458.top A σ Unit) v (matrixDef_326 σ Unit φ)) (aux_sym_5458.top A σ ρ)
      (matrixDef_326 σ ρ φ) := by
  refine ⟨_, of_matrix_lem_163 (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨aux_lem_554 _, ?_⟩⟩
  rw [aux_eq_lem_13572]; funext k; simp [aux_sym_9294, aux_decl_828, aux_eq_lem_14769, mul_smul, smul_comm _ (expDef_84 _ _)]

variable {X : κ → aux_sym_5458 A σ} {X' : κ' → aux_sym_5458 A σ} {t : ∀ i, (X i).AuxNs196 Unit} {t' : ∀ i, (X' i).AuxNs196 Unit}

def aux_sym_425 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AuxNs196 Unit) : (aux_sym_5458.aux_decl_341 X).AuxNs196 ρ :=
  aux_sym_3327 fun i => aux_decl_828 (v · i) (t i)
abbrev auxDef_2084 (ρ : Type) [Fintype ρ] (X : κ → aux_sym_5458 A σ) : aux_sym_5458 A σ := (aux_sym_5458.aux_decl_341 X).aux_decl_306 (aux_sym_5458.top A σ ρ)
def aux_sym_3054 (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).AuxNs196 Unit) : (auxDef_2084 ρ X).AuxNs196 ρ :=
  fun J => fromCols (aux_sym_425 v t J) (matrixDef_326 σ ρ φ J)

theorem aux_iff_lem_1364 {J : ℕ} {x} :
    x ∈ ((auxDef_2084 ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  aux_iff_lem_1132.trans ((and_iff_left (aux_lem_554 _)).trans aux_sym_5458.aux_iff_lem_22)

theorem of_matrix_lem_38 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    aux_sym_2512 0 (aux_sym_5458.aux_decl_341 X) (aux_sym_425 v t) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := aux_sym_2512.aux_lem_60 _ _ _ _

theorem of_matrix_lem_110 (φ : ℝ) (v : Matrix ρ κ ℤ) :
    aux_sym_2512 0 (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := aux_sym_2512.aux_lem_608 _ _ _ _

theorem of_matrix_lem_35 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    aux_sym_2512 0 (X i) (aux_decl_828 (v · i) (t i)) (auxDef_2084 ρ X) (aux_sym_3054 φ v t) :=
  (aux_sym_2512.aux_sym_362 X _ i).trans (of_matrix_lem_38 φ v)

theorem of_matrix_lem_339 (φ : ℝ) (v : Matrix ρ κ ℤ) : aux_sym_142 (auxDef_2084 ρ X) (aux_sym_3054 φ v t) :=
  (of_matrix_lem_110 φ v).aux_sym_21 (aux_lem_25325 φ)

theorem aux_lem_28334 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : aux_sym_5458 A σ} {s : Y.AuxNs196 ρ}
    (h : ∀ i, aux_sym_2512 a (X i) (aux_decl_828 (v · i) (t i)) Y s) (h' : aux_sym_2512 a (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ φ) Y s) :
    aux_sym_2512 a (auxDef_2084 ρ X) (aux_sym_3054 φ v t) Y s := (aux_sym_2512.aux_decl_341 h).aux_decl_306 h'

theorem of_matrix_lem_85 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, AuxNs5455 σ c (t i)) (hc : -c ≤ φ) :
    aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ v t) (aux_sym_5458.top A σ ρ) (matrixDef_326 σ ρ (-c)) :=
  aux_lem_28334 (fun i => ((h i).aux_decl_828 _).aux_lem_23372) ((aux_lem_3534 (-c) φ).mono (by linarith))

theorem of_matrix_lem_225 {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → aux_sym_2512 a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    aux_sym_2512 a (auxDef_2084 ρ X') (aux_sym_3054 φ' (v * q) t') (auxDef_2084 ρ X) (aux_sym_3054 φ v t) := by
  refine aux_lem_28334 (fun i' => ?_) (((aux_lem_3534 φ φ').mono hφ).trans (of_matrix_lem_110 φ v))
  rw [show aux_decl_828 ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • aux_decl_828 (v · i) (t' i') J by
    funext J; ext j b
    simp only [aux_decl_828, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine aux_sym_2512.aux_sym_39 _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using aux_sym_2512.aux_sym_256
  · exact (((aux_sym_2512.aux_lem_287 (aux_lem_28410 σ _) fun _ => rfl).trans' ((h i i' hq).aux_decl_828 _)).trans
      (of_matrix_lem_35 φ v i)).mono (by simp)

theorem of_matrix_lem_28 [DecidableEq ρ] {X : κ ⊕ ρ → aux_sym_5458 A σ} {t : ∀ i, (X i).AuxNs196 Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, aux_sym_2512 0 (X (.inr j)) (t (.inr j)) (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ))
    (h' : ∀ j, aux_sym_2512 0 (aux_sym_5458.top A σ Unit) (matrixDef_326 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ' (fromCols v 1) t) (auxDef_2084 ρ fun i => X (.inl i))
      (aux_sym_3054 φ v fun i => t (.inl i)) ∧
    aux_sym_2512 0 (auxDef_2084 ρ fun i => X (.inl i)) (aux_sym_3054 φ v fun i => t (.inl i)) (auxDef_2084 ρ X)
      (aux_sym_3054 φ' (fromCols v 1) t) :=
  ⟨aux_lem_28334 (Sum.rec (of_matrix_lem_35 φ v) fun j =>
      (((h j).aux_decl_828 _).trans (aux_lem_25752 _ φ)).trans (of_matrix_lem_110 φ v))
      (((aux_lem_3534 φ φ').mono (by linarith)).trans (of_matrix_lem_110 φ v)),
    aux_lem_28334 (fun k => of_matrix_lem_35 φ' (fromCols v 1) (.inl k))
      (of_matrix_lem_283 fun j => ((h' j).aux_decl_828 _).trans (of_matrix_lem_35 φ' (fromCols v 1) (.inr j)))⟩

theorem of_matrix_det_lem_22 (d : AuxNs273 A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    AuxNs3748 σ (aux_sym_10069 d (auxDef_2084 ρ X) (aux_sym_3054 φ (p * v) t)) (aux_sym_10069 d (auxDef_2084 ρ X) (aux_sym_3054 φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : aux_sym_2512 0 (auxDef_2084 ρ X) (aux_sym_3054 φ (p * v) t) (auxDef_2084 ρ X) fun J => P * aux_sym_3054 φ v t J := by
    refine aux_lem_28334 (fun i => ?_) (aux_sym_2512.trans ⟨_, of_matrix_lem_163 (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨aux_lem_554 _, ?_⟩⟩
      ((of_matrix_lem_110 φ v).mul fun _ => P))
    · rw [show aux_decl_828 ((p * v) · i) (t i) = fun J => P * aux_decl_828 (v · i) (t i) J by
        funext J; ext j b; simp [P, aux_decl_828, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (of_matrix_lem_35 φ v i).mul _
    · rw [aux_sym_10662, aux_eq_lem_13572, aux_eq_lem_13572, _root_.map_smul, ← aux_sym_10662, hP, aux_sym_324]
  refine (hB.aux_lem_25552 d (of_matrix_lem_339 φ _)).trans fun ε hε => ?_
  filter_upwards [of_matrix_lem_339 (t := t) φ v, eventually_lem_13 σ] with J aux_sym_5952 pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [aux_sym_10069, d.det_log_eq_of_matrix_lem_3 ((auxDef_2084 ρ X).word J) aux_sym_5952 (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem of_matrix_lem_146 (d : AuxNs273 A) {X : κ ⊕ κ' → aux_sym_5458 A σ} (t : ∀ i, (X i).AuxNs196 Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    aux_sym_10069 d (auxDef_2084 (ρ ⊕ ρ') X) (aux_sym_3054 φ (fromBlocks v w 0 v') t) J =
      aux_sym_10069 d ((auxDef_2084 ρ fun i => X (.inl i)).aux_decl_306 (auxDef_2084 ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (aux_sym_3054 φ v (fun i => t (.inl i)) J) (fromCols (aux_sym_425 w (fun i => t (.inr i)) J) 0) 0
          (aux_sym_3054 φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine eq_of_matrix_lem_34 d e (aux_lem_33532 ((auxDef_2084 ρ _).word J) ((auxDef_2084 ρ' _).word J)) (fun x => ?_) ?_
  · rw [aux_iff_lem_1364, aux_iff_lem_1132, aux_iff_lem_1364, aux_iff_lem_1364]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, aux_sym_3054, aux_sym_425, aux_sym_3327, aux_decl_828, aux_eq_lem_14769] <;> split_ifs <;> simp_all

end AuxNs1252
end aux_sym_4249
