module

public import Proofs.Measure.MeasureIntegralZmod15
public import Proofs.Finset.NnrealFinsetDefs

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs6542 aux_eq_zero_lem_277 Span aux_eq_zero_lem_1626 aux_iff_lem_910 aux_sym_85)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_670)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Span
export _root_.aux_sym_4249.aux_sym_1256.Span (aux_sym_4518)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Span
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive AuxStruct27 (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | aux_sym_3864 (l : Λ) {j : ℕ} (hj : j ≤ n) : AuxStruct27 T E ((T l).G j E) (nnreal_aux_3 D n (nnrealDef_20 η l j) E)
  | aux_sym_5108 : AuxStruct27 T E (finsetSumDef_101 D n η Λ E) (finsetSumDef_101 D n η Λ E)
  | top : AuxStruct27 T E (aux_sym_9505 W E) (aux_sym_9505 W E)
def aux_decl_194 (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (AuxStruct27 T E) x y}
structure AuxNs5211 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, aux_sym_5591 p η l
  aux_sym_9193 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l'

variable (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n))
theorem aux_lem_31904 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ aux_decl_194 T E := ⟨_, .gen (.aux_sym_3864 l hj)⟩
theorem aux_lem_533 : aux_sym_9505 W E ∈ aux_decl_194 T E := ⟨_, .gen .top⟩
theorem finset_of_nnreal_lem_2 (a : Λ × Fin n → ℝ≥0) : Span (AuxStruct27 T E) (nnrealFinsetDef_7 T a E)
    (aux_sym_4518 Finset.univ fun q => a q • nnreal_aux_3 D n (nnrealDef_20 η q.1 (q.2 + 1)) E) :=
  Span.aux_sym_4518 fun q _ => .smul _ (.gen (.aux_sym_3864 q.1 q.2.isLt))
theorem aux_mem_lem_47 (a : Λ × Fin n → ℝ≥0) : nnrealFinsetDef_7 T a E ∈ aux_decl_194 T E := ⟨_, finset_of_nnreal_lem_2 T E a⟩
variable [W.IsDense] {E} (hE : AuxNs2909 E)
include hE
omit T in
theorem aux_lem_16044 : aux_sym_34 E (finsetSumDef_101 D n η Λ E) :=
  (of_nnreal_lem_153 fun _ => aux_lem_3161).eqv.aux_sym_35 hE
theorem AuxStruct27.aux_sym_35 {T : ∀ l : Λ, AuxNs218 D n η l} {x y : W.M.F} (h : AuxStruct27 T E x y) : aux_sym_34 E x := by
  cases h
  exacts [((T _).aux_sym_10068 _ ‹_›).eqv.aux_sym_35 hE, aux_lem_16044 hE, aux_sym_9660 hE.1]
theorem aux_le_lem_377 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : aux_sym_34 E u) :
    0 ≤ aux_sym_6129 ((T l).G j E) u :=
  aux_le_lem_4315 ((T l).aux_sym_10068 j hj) ((T l).aux_sym_5971 j j le_rfl hj) hE (hu.aux_lem_32935 hE.1)
theorem aux_le_lem_5469 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * aux_sym_197 η ≤ aux_sym_6129 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := le_of_nnreal_lem_94 ((T l).aux_sym_10068 j hn) (ϱ := 1) (by simpa using (T l).aux_sym_9613 j hn) hE.1
    (f := id) hE (((T l).aux_sym_10068 j' hj').eqv.aux_sym_35 hE)
    (aux_iff_lem_910.1 (aux_sym_85.1 ((T l).aux_sym_5971 j j' hj hj')) E hE)
  simpa [((T l).aux_sym_3703 j hn E hE).2] using this
variable {T} (h : AuxNs5211 p η Λ)
include h
private theorem aux_le_lem_5406 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : AuxStruct27 T E x y) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) y ≤ aux_sym_6129 ((T l).G j E) x := by
  have fix := AuxStruct27.aux_sym_35 hE hx
  have hl := h.par l l.2
  cases hx with
  | @aux_sym_3864 l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with h_step_34372 | h_step_34372
      · exact (aux_eq_lem_12818 hE hl h_step_34372 hj').trans_le (aux_le_lem_5469 T hE l h_step_34372 hj')
      · simpa only [aux_sym_876] using (aux_eq_lem_12818 hE hl h_step_34372 hj).trans_le (aux_le_lem_5469 T hE l h_step_34372 hj)
    · exact (aux_lem_2193 hE h.aux_sym_9193 l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (aux_le_lem_377 T hE l hj fix)
  | aux_sym_5108 => exact (aux_eq_zero_lem_756 hE l.2 hj).trans_le (aux_le_lem_377 T hE l hj fix)
  | top => rw [aux_eq_lem_10891 hE hl hj, aux_sym_876, ((T l).aux_sym_3703 j hj E hE).1]
private theorem aux_le_lem_7905 {x y x' y' : W.M.F} (hx : AuxStruct27 T E x y) (hx' : AuxStruct27 T E x' y') :
    aux_sym_6129 y y' ≤ aux_sym_6129 x x' := by
  cases hx with
  | aux_sym_3864 l hj => exact aux_le_lem_5406 hE h l hj hx'
  | aux_sym_5108 => cases hx' with
    | aux_sym_3864 l hj => simpa only [aux_sym_876] using aux_le_lem_5406 hE h l hj .aux_sym_5108
    | _ => exact le_rfl
  | top => cases hx' with
    | aux_sym_3864 l hj => simpa only [aux_sym_876] using aux_le_lem_5406 hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem aux_lem_5915 : ∃ h_step_14826, AuxNs6542 (aux_sym_6141 W n E) h_step_14826 (zmodDef_190 D E) (AuxStruct27 T E) ∧
    ∀ u : W.M.F, aux_sym_6945 u → aux_sym_6440.AuxNs5301 (aux_sym_6141 W n E) h_step_14826 u ∧ aux_sym_6129 (aux_sym_6141 W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨aux_sym_2786, ⟨h_step_43117, aux_sym_10451⟩, ⟨h_step_27177, h_step_25589⟩, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨_, ⟨aux_sym_2786, aux_lem_26008 hE, fun _ ⟨γ, hγ, e⟩ => e ▸ aux_sym_10934 γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => aux_le_lem_7905 hE h⟩,
    fun u hu => (aux_eq_zero_lem_277 aux_sym_2786 ⟨h_step_43117, aux_sym_10451.aux_sym_6757 hE.1⟩ ⟨h_step_27177, h_step_25589.aux_sym_6757⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => aux_lem_30232 _ _ i, rfl⟩, ⟨_, fun _ => aux_lem_3161, rfl⟩,
    ⟨_, fun _ => aux_lem_24873, (aux_sym_10185 hE).symm⟩, (T _).aux_sym_8155 _ ‹_› E hE, .aux_sym_169 _ _, .aux_sym_169 _ _]
variable (T) in
theorem aux_lem_1612 : AuxNs938 (aux_decl_194 T E) :=
  let ⟨_, hG, _⟩ := aux_lem_5915 T hE h
  hG.aux_exists_lem_135
theorem aux_lem_25958 {x : W.M.F} (hx : x ∈ aux_decl_194 T E) : AuxNs3846 x ∧ aux_sym_34 E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := aux_lem_5915 T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.aux_lem_4523 hy
  refine ⟨?_, hy.aux_sym_10355 (aux_lem_5172 E).1 fun _ _ => AuxStruct27.aux_sym_35 hE⟩
  simpa using aux_sym_7087.aux_sym_3123 hG.aux_sym_2786 (hG.aux_sym_10934 _ (hG.aux_lem_4523 hy)) (hG.aux_lem_29589 hy)
    ((of_nnreal_lem_153 hγ).aux_sym_3123 E hE) hk 0
variable (T)
theorem aux_eq_lem_14130 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    aux_sym_6129 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * aux_sym_197 η else 0 := by
  obtain ⟨_, hG, -⟩ := aux_lem_5915 T hE h
  have hl := h.par l l.2
  rw [hG.aux_eq_lem_5742 (.gen (.aux_sym_3864 l hj)) (.gen (.aux_sym_3864 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_step_34372 | h_step_34372
    · rw [aux_eq_lem_12818 hE hl h_step_34372 hj', min_eq_left h_step_34372]
    · rw [aux_sym_876, aux_eq_lem_12818 hE hl h_step_34372 hj, min_eq_right h_step_34372]
  · exact aux_lem_2193 hE h.aux_sym_9193 l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem finset_eq_lem_135 :
    aux_sym_4518 Finset.univ (fun l => (T l).G n E) ⊞₂ finsetSumDef_101 D n η Λ E = aux_sym_9505 W E := by
  obtain ⟨_, hG, -⟩ := aux_lem_5915 T hE h
  have s := (Span.aux_sym_4518 (S := AuxStruct27 T E) (s := .univ) fun l _ => .gen (.aux_sym_3864 l le_rfl)).box (.gen .aux_sym_5108)
  rw [finset_eq_lem_84 hE h.aux_sym_9193] at s
  exact hG.aux_eq_lem_950 s (.gen .top)
theorem sum_le_of_nnreal_lem_14 (a : Λ × Fin n → ℝ≥0) : aux_sym_7087 (aux_sym_6141 W n E) (nnrealFinsetDef_7 T a E)
    (nnreal_aux_3 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • aux_sym_6937 η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := aux_lem_5915 T hE h
  convert hG.aux_lem_29589 (finset_of_nnreal_lem_2 T E a) using 1
  rw [aux_eq_lem_11186 fun q _ => (eq_of_nnreal_lem_90 hE (aux_lem_30232 q.1 (q.2 + 1)) (a q)).symm,
    sum_eq_of_nnreal_finset_lem_5 (γ := fun q => a q • nnrealDef_20 η q.1 (q.2 + 1)) hE _
      fun q i => (aux_lem_30232 _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, nnrealDef_20, Nat.lt_add_one_iff, smul_ite]
private theorem aux_lem_6181 (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ aux_decl_194 T E :=
  ⟨_, .smul _ (.gen (.aux_sym_3864 q.1 q.2.isLt))⟩
theorem aux_sym_10549 (a b : Λ × Fin n → ℝ≥0) :
    nnrealFinsetDef_7 T (a + b) E = nnrealFinsetDef_7 T a E ⊞₂ nnrealFinsetDef_7 T b E := by
  simp only [nnrealFinsetDef_7, Pi.add_apply, ← aux_sym_2792]
  exact (aux_lem_1612 T hE h).aux_sym_8544 (fun q _ => aux_lem_6181 T hE h a q) fun q _ => aux_lem_6181 T hE h b q
theorem aux_lem_3686 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    nnrealFinsetDef_7 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (aux_lem_1612 T hE h).aux_eq_lem_3505 (Finset.mem_univ q) (aux_lem_6181 T hE h a q)
    fun q' _ e => by rw [ha q' e, aux_sym_10020.nnreal_eq_zero_lem_2]
theorem aux_sym_6209 {z : W.M.F} (hz : z ∈ aux_decl_194 T E) (a : Λ × Fin n → ℝ≥0) :
    aux_sym_6129 z (nnrealFinsetDef_7 T a E) = ∑ l, ∑ j, a (l, j) * aux_sym_6129 z ((T l).G (j + 1) E) := by
  simp only [nnrealFinsetDef_7, (aux_lem_1612 T hE h).sum_lem_175 hz fun q _ => aux_lem_6181 T hE h a q, eq_of_nnreal_lem_359]
  exact Fintype.sum_prod_type _
private theorem sum_of_nnreal_lem_6 (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    aux_sym_6129 (nnrealFinsetDef_7 T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * aux_sym_197 η) := by
  rw [aux_sym_876, aux_sym_6209 T hE h (aux_lem_31904 T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [aux_eq_lem_14130 T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [aux_eq_lem_14130 T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem sum_of_nnreal_lem_9 (a b : Λ × Fin n → ℝ≥0) : aux_sym_6129 (nnrealFinsetDef_7 T a E) (nnrealFinsetDef_7 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η := by
  simp only [aux_sym_6209 T hE h (aux_mem_lem_47 T E a), sum_of_nnreal_lem_6 T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem sum_eq_of_nnreal_lem_5 (a : Λ × Fin n → ℝ≥0) :
    aux_sym_6129 (nnrealFinsetDef_7 T a E) (aux_sym_9505 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * aux_sym_197 η := by
  simp [aux_sym_876 _ (aux_sym_9505 W E), aux_sym_6209 T hE h (aux_lem_533 T E), ((T _).aux_sym_3703 _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem of_nnreal_lem_337 (a : Λ × Fin n → ℝ≥0) : AuxStruct273 (nnrealFinsetDef_7 T a) := by
  refine ⟨fun g E' h_step_42058 => ?_, fun E' h_step_42058 => (aux_lem_25958 h_step_42058 h (aux_mem_lem_47 T E' a)).1⟩
  simp only [nnrealFinsetDef_7, eq_of_finset_lem_52, smul_comm g, ((T _).aux_sym_10068 _ (Fin.isLt _)).eqv g E' h_step_42058]
omit [W.IsDense] hE h
theorem aux_sym_6338 (E : aux_sym_1797 → ZMod (p ^ n)) : nnrealFinsetDef_7 T 0 E = 0 :=
  aux_eq_zero_lem_1626 fun _ _ => aux_sym_10020.nnreal_eq_zero_lem_2 _
theorem aux_sym_9718 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) :
    nnrealFinsetDef_7 T (t • a) E = t • nnrealFinsetDef_7 T a E :=
  (aux_sym_670 _ _ _).trans (aux_eq_lem_11186 fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem eq_of_zmod_nnreal_lem_54 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    nnrealFinsetDef_7 T a (fun ω => β * E ω) = nnrealFinsetDef_7 T a E :=
  aux_eq_lem_11186 fun q _ => by rw [(T q.1).aux_sym_2542 _ q.2.isLt β E hE]
theorem eq_of_zmod_nnreal_lem_37 (a : Λ × Fin n → ℝ≥0) {E E' : aux_sym_1797 → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    nnrealFinsetDef_7 T a E = nnrealFinsetDef_7 T a E' :=
  aux_eq_lem_11186 fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).zmod_fld_2 _ q.2.isLt E E' (e q.1 q.2 hq)]
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4970
