module
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixDet46
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs6545
open AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k k' : ℕ}

def aux_sym_5829 (D : AuxStruct29 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem aux_mono_lem_108 (D : AuxStruct29 M k) (v : Fin k) : Monotone (aux_sym_5829 D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem aux_iff_lem_427 {D : AuxStruct29 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.aux_decl_973 e).1 ↔ ∀ v, x ∈ (aux_decl_349 (D.g v) (aux_sym_5829 D v) e).1 :=
  aux_sym_3844.i_inf_iff_lem_3 (S := fun v => aux_decl_349 (D.g v) (aux_sym_5829 D v) e)

def auxDef_9698 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) :
    AuxStruct29 M k := { D with R := R, int := h }

theorem aux_eq_lem_2519 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem aux_lem_27151 {N : aux_sym_3844.{0} K} {z : N.F} {R R' : ℕ} (h : AuxNs2652 z R) (hR : R ≤ R') :
    AuxNs2652 z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem aux_exists_lem_315 {N : aux_sym_3844.{0} K} (D : AuxStruct29 M k) (D' : AuxStruct29 N k) :
    ∃ R : Fin k → ℕ, (∀ v, AuxNs2652 (D.z v) (R v)) ∧ ∀ v, AuxNs2652 (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => aux_lem_27151 (D.int v) (le_max_left _ _),
    fun v => aux_lem_27151 (D'.int v) (le_max_right _ _)⟩

theorem aux_eq_lem_5104 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (aux_sym_6589 : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.aux_decl_973 (e + 1) = (D.aux_decl_973 e).map (auxDef_4167 (D.g v 0 0) (D.g v 0 1) e) := by
  have aux_sym_9320 : ∀ w ≠ v, aux_sym_5829 D' w = aux_sym_5829 D w := fun w hw' =>
    funext fun j => by simp only [aux_sym_5829, hz, hw w hw']
  have aux_sym_10642 : aux_sym_5829 D' v 0 = ⊥ := by simpa [aux_sym_5829, hz, aux_sym_6589] using (D.int v).2.2
  have hvs : ∀ j, aux_sym_5829 D' v (j + 1) = aux_sym_5829 D v j := fun j => by simp [aux_sym_5829, hz, aux_sym_6589]
  have h_step_6366 := fun w (hw' : w ≠ v) => eq_of_det_lem_27 (D.det w) (D.aux_sym_6434 hw') (aux_mono_lem_108 D w) e
  have aux_sym_4750 := aux_eq_lem_3275 (g := D.g v) aux_sym_10642 hvs e
  ext x
  rw [aux_iff_lem_427, aux_sym_206]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := aux_sym_206.1 (aux_sym_4750 ▸ hg ▸ hx v)
    refine ⟨y, aux_iff_lem_427.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← h_step_6366 w hw', iff_of_matrix_lem]; simpa only [hg, aux_sym_9320 w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [aux_sym_4750]; exact ⟨y, aux_iff_lem_427.1 hy w, rfl⟩
    · rw [aux_sym_9320 w hw', ← iff_of_matrix_lem, h_step_6366 w hw']; exact aux_iff_lem_427.1 hy w

variable [Infinite K]

theorem aux_iff_lem_1618 {D : AuxStruct29 M k} {e : ℕ} {𝔟 : AuxNs4727 M} : D.aux_sym_7152 e ≤ 𝔟 ↔ D.aux_decl_973 e ≤ 𝔟.b e :=
  ⟨fun h => (D.aux_le_lem_2179 le_rfl).trans (AuxNs4727.aux_iff_lem_16.1 h e), D.aux_le_lem_1546⟩

theorem aux_eq_lem_3175 {D : AuxStruct29 M k} {D' : AuxStruct29 M k'} {e : ℕ} (h : D'.aux_decl_973 e = D.aux_decl_973 e) :
    D'.aux_sym_7152 e = D.aux_sym_7152 e :=
  le_antisymm (aux_iff_lem_1618.2 (h ▸ aux_iff_lem_1618.1 le_rfl))
    (aux_iff_lem_1618.2 (h ▸ aux_iff_lem_1618.1 le_rfl))

private theorem aux_eq_lem_4019 {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (aux_sym_6589 : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.aux_sym_5734 = D.aux_sym_5734 + 1) (a : ℝ) :
    D'.aux_sym_228.step a = D.aux_sym_228.step a := by
  show D'.aux_sym_7152 (D'.aux_sym_204 a) = D.aux_sym_7152 (D.aux_sym_204 a)
  have key : D'.aux_sym_204 a = D.aux_sym_204 a + 1 ∨ (D'.aux_sym_204 a = 0 ∧ D.aux_sym_204 a = 0) := by
    simp only [AuxStruct29.aux_sym_204, hR]; push_cast; omega
  rcases key with hi | ⟨h0, h_step_51736⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := aux_eq_lem_5104 hg hz aux_sym_6589 hw (D.aux_sym_204 a)
    refine le_antisymm (aux_iff_lem_1618.2 ?_) (aux_iff_lem_1618.2 ?_)
    · rw [hG, iff_of_matrix_lem_7, (D.aux_sym_7152 _).sat _ _ _ hl]; exact aux_iff_lem_1618.1 le_rfl
    · rw [← (D'.aux_sym_7152 _).sat _ _ _ hl, ← iff_of_matrix_lem_7, ← hG]; exact aux_iff_lem_1618.1 le_rfl
  · rw [h0, h_step_51736]
    exact AuxNs4727.ext (funext fun e' => (D'.aux_eq_lem_9561 e').trans (D.aux_eq_lem_9561 e').symm)

private theorem aux_lem_21242 (a : ℝ) {D D' : AuxStruct29 M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.aux_sym_228.step a = D.aux_sym_228.step a := by
  obtain ⟨n, h_step_10213⟩ : ∃ n, D'.aux_sym_5734 = D.aux_sym_5734 + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [aux_eq_lem_2519 hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne h_step_10213.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, aux_sym_6589⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [AuxStruct29.aux_sym_5734, h] at h_step_10213; omega
    let D₁ := auxDef_9698 D (D.R + Pi.single v 1) fun w => aux_lem_27151 (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.aux_sym_5734 = D.aux_sym_5734 + 1 := by simp [D₁, auxDef_9698, AuxStruct29.aux_sym_5734, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, auxDef_9698, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact aux_eq_lem_4019 (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, auxDef_9698])
      (fun w hw => by simp [D₁, auxDef_9698, hw]) e1 a

theorem aux_eq_lem_13198 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) (a : ℝ) :
    (auxDef_9698 D R h).aux_sym_228.step a = D.aux_sym_228.step a := by
  let E := auxDef_9698 D (fun v => max (D.R v) (R v)) fun v => aux_lem_27151 (D.int v) (le_max_left _ _)
  rw [← aux_lem_21242 a (D := auxDef_9698 D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    aux_lem_21242 a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem aux_eq_lem_10511 (D : AuxStruct29 M k) (R : Fin k → ℕ) (h : ∀ v, AuxNs2652 (D.z v) (R v)) (p : K × K) :
    (auxDef_9698 D R h).aux_sym_228.aux_sym_347 p = D.aux_sym_228.aux_sym_347 p := by
  unfold AuxStruct29.aux_sym_228; congr 2; exact funext (aux_eq_lem_13198 D R h)

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
