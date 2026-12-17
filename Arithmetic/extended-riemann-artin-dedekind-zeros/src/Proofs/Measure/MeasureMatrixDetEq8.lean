module
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureZmodPrime107
public import Proofs.Measure.MeasureMatrixDet17
import Proofs.Measure.MeasureIntegralZmod12
import Proofs.Finset.NnrealFinsetCardEq5
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Finset.NnrealFinset20
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix AuxNs1417 MeasureMatrixNs14

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

theorem eq_of_matrix_zmod_lem_79 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_8343 : AuxNs3837 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (h_step_73 : ∀ i, IsUnit (T i i)) {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => T *ᵥ F ω) = aux_sym_9833.Cone.aux_decl_413 S n a F := by
  have key : ∀ d : ℕ, aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => matrixZmodDef T (r + 1 - d) *ᵥ F ω) =
      aux_sym_9833.Cone.aux_decl_413 S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [le_of_matrix_zmod_lem_2, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have h_step_27897 : (m : ℕ) = r - d := rfl
      have hY : AuxNs2909 fun ω => matrixZmodDef T (r + 1 - d) *ᵥ F ω := of_matrix_det_lem_47 hF (det_of_matrix_zmod_lem_2 hT h_step_73 _)
      set Y : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n) := fun ω => matrixZmodDef T (r + 1 - d) *ᵥ F ω with h_step_47949
      have h_step_32427 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => le_of_matrix_zmod_lem_2 T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have aux_sym_7610 : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have h_step_28198 : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ aux_decl_165 p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have h_step_23577 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact aux_le_lem_2876 aux_sym_8343 (Fin.le_def.2 h_step_23577.le) k μ hμ
      have step := zmod_finset_mem_lem S ha m (h_step_73 m).unit c aux_sym_7610 h_step_28198 Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, le_of_matrix_zmod_lem_2, if_pos (by omega), IsUnit.unit_spec,
          h_step_32427 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          aux_sym_7610, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have h_step_9721 : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [h_step_32427 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne h_step_9721 with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, le_of_matrix_zmod_lem_2, h_step_32427]
        split_ifs <;> first | rfl | omega
  have h0 : matrixZmodDef T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [matrixZmodDef]
  simpa only [h0] using key (r + 1)

theorem eq_of_matrix_zmod_lem_78 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hra : auxDef_11061 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (h_step_73 : ∀ i, IsUnit (T i i)) {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => T *ᵥ F ω) = aux_sym_9833.Cone.aux_decl_413 S n a F := by
  have h_step_41530 : AuxNs2909 fun ω => T *ᵥ F ω := of_matrix_det_lem_47 hF (det_of_matrix_lem_21 hT h_step_73)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := eq_of_matrix_zmod_lem_79 S (a := a ∘ Fin.rev) (fun i => ha _) (aux_lem_23014 hra) hT' (fun i => h_step_73 _)
    (of_zmod_lem_102 hF)
  rw [eq_of_zmod_lem_145 S ha h_step_41530, eq_of_zmod_lem_145 S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

private theorem matrix_det_eq_lem_60 {y a : aux_decl_584 r} (hy : auxDef_3059 n y) (ha : auxDef_3059 n a) (hfy : AuxNs3837 p y)
    (aux_sym_8343 : AuxNs3837 p a) (aux_sym_5944 : AuxNs2909 Z) {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      zmodDef_159 S n y Z v = aux_sym_9833.Cone.aux_decl_413 S n y (fun ω => C *ᵥ Z ω) ∧
      zmodDef_159 S n a Z u = aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, aux_sym_10464, h_step_55018⟩ := matrix_eq_lem_206 r (u : ZMod (p ^ n))
    have h_step_21911 := of_zmod_lem_269 aux_sym_5944 (u : ZMod (p ^ n))
    refine ⟨(matrixDef_314 r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      det_of_matrix_zmod_lem _ (by rw [det_eq_lem_36]; exact isUnit_one), ?_, ?_⟩
    · show aux_sym_9833.Cone.aux_decl_413 S n (y ∘ Fin.rev) Z = _
      have e1 : aux_sym_9833.Cone.aux_decl_413 S n (y ∘ Fin.rev) Z =
          aux_sym_9833.Cone.aux_decl_413 S n (y ∘ Fin.rev) (fun ω => aux_sym_8814 (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ aux_sym_8814 (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [aux_sym_8814, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact eq_of_matrix_zmod_lem_78 S (a := y ∘ Fin.rev) (fun i => hy _) (aux_lem_6454 hfy) aux_sym_10464 h_step_55018 h_step_21911
      have h_step_17688 : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, eq_of_zmod_lem_145 S (a := y ∘ Fin.rev) (fun i => hy _) h_step_21911, h_step_17688]
      rfl
    · show aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [eq_of_zmod_lem_145 S ha h_step_21911]
      rfl
  · obtain ⟨T₂, h1, aux_sym_10464, h_step_55018⟩ := matrix_eq_lem_206 r (v : ZMod (p ^ n))
    refine ⟨matrixDef_314 r (v : ZMod (p ^ n)), by rw [det_eq_lem_36]; exact isUnit_one, rfl, ?_⟩
    show aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (matrixDef_314 r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact eq_of_matrix_zmod_lem_78 S (a := a ∘ Fin.rev) (fun i => ha _) (aux_lem_6454 aux_sym_8343) aux_sym_10464 h_step_55018 (of_zmod_lem_269 aux_sym_5944 _)
  · have aux_sym_8036 : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [AuxNs269.aux_sym_205, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, aux_sym_9572, h_step_20074, aux_sym_10464, h_step_55018⟩ :=
      matrix_det_eq_lem_5 r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (zmod_lem_49 aux_sym_8036)
    have h_step_48370 : AuxNs2909 fun ω => C *ᵥ Z ω := of_matrix_det_lem_47 aux_sym_5944 hC
    refine ⟨C, hC, ?_, ?_⟩
    · show aux_sym_9833.Cone.aux_decl_413 S n y (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [aux_sym_8814, h1, ← Matrix.mulVec_mulVec]
      exact eq_of_matrix_zmod_lem_79 S hy hfy aux_sym_9572 h_step_20074 h_step_48370
    · show aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => aux_sym_8814 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [eq_of_zmod_lem_145 S ha (of_zmod_lem_269 aux_sym_5944 _)]
      have e : (fun ω => aux_sym_8814 (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact eq_of_matrix_zmod_lem_78 S (a := a ∘ Fin.rev) (fun i => ha _) (aux_lem_6454 aux_sym_8343) aux_sym_10464 h_step_55018 h_step_48370

theorem eq_of_zmod_lem_73 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hia : auxDef_13596 p a) (aux_sym_5944 : AuxNs2909 Z) {v v' : ℤ}
    (aux_sym_6589 : (v : ZMod p) = v') : zmodDef_34 S n a Z v = zmodDef_34 S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 aux_sym_6589
  have hQ := of_matrix_lem_291 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 G →
        aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => matrixZmodDef_22 M *ᵥ G ω) = aux_sym_9833.Cone.aux_decl_413 S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [matrix_zmod_eq_lem_27, Matrix.one_mulVec]⟩
    (fun M i y hM => aux_lem_33349 S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (of_zmod_lem_269 aux_sym_5944 (v : ZMod (p ^ n)))
  rw [zmod_eq_lem_66] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold zmodDef_34
  rw [← h]
  congr 1
  funext ω
  simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, hx]

theorem aux_eq_lem_16253 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (hc : ∀ i, a i = a 0) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) :
    zmodDef_159 S n a Z v = aux_sym_9833.Cone.aux_decl_413 S n a Z := by
  cases v with
  | none =>
    show aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show aux_sym_9833.Cone.aux_decl_413 S n a (fun ω => matrixDef_314 r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact eq_of_matrix_zmod_lem_78 S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (aux_eq_lem_12580 r _).1
      (fun i => by rw [(aux_eq_lem_12580 r _).2 i]; exact isUnit_one) aux_sym_5944

theorem aux_eq_lem_16596 {y a : aux_decl_584 r} (hy : auxDef_3059 n y) (ha : auxDef_3059 n a) (hfy : AuxNs3837 p y)
    (aux_sym_8343 : AuxNs3837 p a) (aux_sym_5944 : AuxNs2909 Z) {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) :
    aux_sym_6129 (zmodDef_159 S n y Z v) (zmodDef_159 S n a Z u) = primeDef_70 p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := matrix_det_eq_lem_60 S hy ha hfy aux_sym_8343 aux_sym_5944 huv
  rw [h1, h2]
  exact aux_sym_9833.Cone.sum_eq_lem_225 S (B := a ∘ Fin.rev) hy (fun i => ha _) (of_matrix_det_lem_47 aux_sym_5944 hC)

theorem matrix_det_eq_lem_83 {y a : aux_decl_584 r} (hy : auxDef_3059 n y) (ha : auxDef_3059 n a) (hfy : AuxNs3837 p y)
    (aux_sym_8343 : AuxNs3837 p a) (aux_sym_5944 : AuxNs2909 Z) {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      zmodDef_159 S n y Z v ⊞₂ zmodDef_159 S n a Z u = aux_sym_9833.Cone.aux_decl_413 S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := matrix_det_eq_lem_60 S hy ha hfy aux_sym_8343 aux_sym_5944 huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (aux_sym_9833.Cone.aux_eq_lem_7198 S (B := a ∘ Fin.rev) hy (fun i => ha _) (of_matrix_det_lem_47 aux_sym_5944 hC)).symm

theorem aux_eq_lem_5180 {y : aux_decl_584 r} (hy : auxDef_3059 n y) (h_step_52497 : auxDef_11061 p y) (aux_sym_5944 : AuxNs2909 Z) (s : ℤ) :
    zmodDef_34 S n y Z s = zmodDef_34 S n y Z 0 := by
  unfold zmodDef_34
  have h0 : (fun ω => aux_sym_8814 ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [aux_sym_8814, aux_eq_lem_9915]
  rw [h0]
  exact eq_of_matrix_zmod_lem_78 S hy h_step_52497 (aux_eq_lem_12580 r _).1 (fun i => by rw [(aux_eq_lem_12580 r _).2 i]; exact isUnit_one) aux_sym_5944

theorem aux_eq_lem_2989 {y a : aux_decl_584 r} (hy : auxDef_3059 n y) (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) :
    aux_sym_6129 (zmodDef_159 S n y Z v) (zmodDef_159 S n a Z v) = primeSumDef p n y a := by
  cases v with
  | none =>
    show aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (y ∘ Fin.rev) Z) (aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) Z) = _
    rw [aux_sym_9833.Cone.sum_eq_lem_225 S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) aux_sym_5944]
    exact Equiv.sum_comp Fin.revPerm fun i => aux_sym_9833.Cone.aux_decl_156 p n (y i) (a i)
  | some v => exact aux_sym_9833.Cone.sum_eq_lem_225 S hy ha (of_zmod_lem_269 aux_sym_5944 _)

theorem aux_eq_lem_12746 {a b : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) :
    zmodDef_159 S n (a + b) Z v = zmodDef_159 S n a Z v ⊞₂ zmodDef_159 S n b Z v := by
  cases v with
  | none => exact aux_sym_9833.Cone.aux_eq_lem_7198 S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) aux_sym_5944
  | some v => exact aux_sym_9833.Cone.aux_eq_lem_7198 S ha hb (of_zmod_lem_269 aux_sym_5944 _)

theorem eq_of_nnreal_lem_439 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (t : ℝ≥0) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) :
    zmodDef_159 S n (t • a) Z v = t • zmodDef_159 S n a Z v := by
  cases v with
  | none => exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (A := a ∘ Fin.rev) (fun i => ha _) t aux_sym_5944
  | some v => exact aux_sym_9833.Cone.eq_of_nnreal_lem_142 S ha t (of_zmod_lem_269 aux_sym_5944 _)

theorem aux_lem_4526 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) : aux_sym_34 Z (zmodDef_159 S n a Z v) := by
  cases v with
  | none => exact aux_sym_9833.Cone.aux_lem_11205 S (A := a ∘ Fin.rev) (fun i => ha _) aux_sym_5944
  | some v =>
    exact (aux_sym_9833.Cone.aux_lem_11205 S ha (of_zmod_lem_269 aux_sym_5944 (v : ZMod (p ^ n)))).mono
      (AuxNs6234.aux_lem_24822 (aux_sym_8814 (v : ZMod (p ^ n))) Z)

theorem aux_lem_11483 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) : AuxNs3846 (zmodDef_159 S n a Z v) := by
  cases v with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 S (A := a ∘ Fin.rev) fun i => ha _).aux_sym_3123 Z aux_sym_5944
  | some v => exact (aux_sym_9833.Cone.aux_lem_11819 S ha).aux_sym_3123 _ (of_zmod_lem_269 aux_sym_5944 _)

theorem aux_le_lem_1898 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) {u : W.M.F} (hu : AuxNs3134 u) :
    0 ≤ aux_sym_6129 (zmodDef_159 S n a Z v) u := by
  cases v with
  | none => exact le_of_zmod_lem_10 S (A := a ∘ Fin.rev) (fun i => ha _) aux_sym_5944 hu
  | some v => exact le_of_zmod_lem_10 S ha (of_zmod_lem_269 aux_sym_5944 _) hu

theorem aux_le_lem_8471 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) (B : aux_sym_788) :
    -aux_sym_8858 p n a ≤ aux_sym_6129 (zmodDef_159 S n a Z v) (B.aux_sym_191 W) := by
  cases v with
  | none =>
    have h := aux_sym_9833.Cone.sum_le_lem_65 S (A := a ∘ Fin.rev) (fun i => ha _) aux_sym_5944 B
    have hm : ∑ α, aux_sym_9833.Cone.aux_sym_127 p n ((a ∘ Fin.rev) α) = aux_sym_8858 p n a :=
      Equiv.sum_comp Fin.revPerm fun i => aux_sym_9833.Cone.aux_sym_127 p n (a i)
    rw [hm] at h
    exact h
  | some v => exact aux_sym_9833.Cone.sum_le_lem_65 S ha (of_zmod_lem_269 aux_sym_5944 _) B

theorem eq_of_zmod_lem_188 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (aux_sym_5944 : AuxNs2909 Z) {g : auxDef_4947} {v : ℤ}
    (hg : aux_decl_574 g Z = fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • zmodDef_34 S n a Z s = zmodDef_34 S n a Z (s + v) := by
  unfold zmodDef_34
  rw [(aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (of_zmod_lem_269 aux_sym_5944 _)]
  congr 1
  funext ω
  show aux_sym_8814 (s : ZMod (p ^ n)) (aux_decl_574 g Z ω) = _
  simp only [hg, aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, Int.cast_add]

end aux_sym_10207.AuxNs829
