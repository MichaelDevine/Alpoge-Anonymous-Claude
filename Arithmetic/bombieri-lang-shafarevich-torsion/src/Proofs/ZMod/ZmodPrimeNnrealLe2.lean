module

public import Proofs.Measure.MeasureIntegralZmod3
public import Proofs.Finset.NnrealFinsetListDefs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4970
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive AuxStruct27 (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | aux_sym_3864 (l : Λ) {j : ℕ} (hj : j ≤ n) : AuxStruct27 T E ((T l).G j E) (nnreal_aux_3 D n (nnrealDef_20 η l j) E)
  | aux_sym_5108 : AuxStruct27 T E (finsetSumDef_101 D n η Λ E) (finsetSumDef_101 D n η Λ E)
  | top : AuxStruct27 T E (aux_sym_9505 W E) (aux_sym_9505 W E)
def aux_decl_194 (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (AuxStruct27 T E) x y}
structure AuxNs5211 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, aux_sym_5591 p η l
  aux_sym_9193 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l'

variable (T : ∀ l : Λ, AuxNs218 D n η l) (E : aux_sym_1797 → ZMod (p ^ n))
theorem aux_lem_31904 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ aux_decl_194 T E := ⟨_, .gen (.aux_sym_3864 l hj)⟩
theorem aux_lem_533 : aux_sym_9505 W E ∈ aux_decl_194 T E := ⟨_, .gen .top⟩
theorem finset_of_nnreal_lem_2 (a : Λ × Fin n → ℝ≥0) : Span (AuxStruct27 T E) (nnrealFinsetDef_7 T a E)
    (aux_sym_4518 Finset.univ fun q => a q • nnreal_aux_3 D n (nnrealDef_20 η q.1 (q.2 + 1)) E) :=
  Span.aux_sym_4518 fun q _ => .smul _ (.gen (.aux_sym_3864 q.1 q.2.2))
theorem aux_mem_lem_47 (a : Λ × Fin n → ℝ≥0) : nnrealFinsetDef_7 T a E ∈ aux_decl_194 T E := ⟨_, finset_of_nnreal_lem_2 T E a⟩

variable [W.IsDense] {E} (hE : AuxNs2909 E)
include hE
omit T in
theorem aux_lem_16044 : aux_sym_34 E (finsetSumDef_101 D n η Λ E) := (of_nnreal_lem_153 fun _ => aux_lem_3161).eqv.aux_sym_35 hE
theorem AuxStruct27.aux_sym_35 {T : ∀ l : Λ, AuxNs218 D n η l} {x y : W.M.F} (h : AuxStruct27 T E x y) : aux_sym_34 E x := by
  cases h with
  | aux_sym_3864 l hj => exact ((T l).aux_sym_10068 _ hj).eqv.aux_sym_35 hE
  | aux_sym_5108 => exact aux_lem_16044 hE
  | top => exact aux_sym_9660 hE.1

theorem aux_le_lem_377 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : aux_sym_34 E u) : 0 ≤ aux_sym_6129 ((T l).G j E) u :=
  aux_le_lem_4315 ((T l).aux_sym_10068 j hj) ((T l).aux_sym_5971 j j le_rfl hj) hE (hu.aux_lem_32935 hE.1)
theorem aux_le_lem_5469 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * aux_sym_197 η ≤ aux_sym_6129 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := le_of_nnreal_lem_94 (ϱ := 1) ((T l).aux_sym_10068 j hn) (by simpa using (T l).aux_sym_9613 j hn) hE.1 (f := id) hE
    (((T l).aux_sym_10068 j' hj').eqv.aux_sym_35 hE) (aux_iff_lem_910.1 (aux_sym_85.1 ((T l).aux_sym_5971 j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).aux_sym_3703 j hn E hE).2] at this

variable {T} (h : AuxNs5211 p η Λ)
include h
private theorem aux_le_lem_5406 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : AuxStruct27 T E x y) :
    aux_sym_6129 (nnreal_aux_3 D n (nnrealDef_20 η l j) E) y ≤ aux_sym_6129 ((T l).G j E) x := by
  have fix := hx.aux_sym_35 hE
  cases hx with
  | aux_sym_5108 => exact (aux_eq_zero_lem_756 hE l.2 hj).trans_le (aux_le_lem_377 T hE l hj fix)
  | top => rw [aux_eq_lem_10891 hE (h.par l l.2) hj, aux_sym_876, ((T l).aux_sym_3703 j hj E hE).1]
  | @aux_sym_3864 l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with h_step_34372 | h_step_34372
      · exact (aux_eq_lem_12818 hE (h.par l l.2) h_step_34372 hj').trans_le (aux_le_lem_5469 T hE l h_step_34372 hj')
      · rw [aux_sym_876, aux_sym_876 ((T l).G j E)]
        exact (aux_eq_lem_12818 hE (h.par l l.2) h_step_34372 hj).trans_le (aux_le_lem_5469 T hE l h_step_34372 hj)
    · exact (aux_lem_2193 hE h.aux_sym_9193 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (aux_le_lem_377 T hE l hj fix)

private theorem aux_le_lem_7905 {x y x' y' : W.M.F} (hx : AuxStruct27 T E x y) (hx' : AuxStruct27 T E x' y') : aux_sym_6129 y y' ≤ aux_sym_6129 x x' := by
  cases hx with
  | aux_sym_3864 l hj => exact aux_le_lem_5406 hE h l hj hx'
  | aux_sym_5108 =>
    cases hx' with
    | aux_sym_3864 l hj => rw [aux_sym_876, aux_sym_876 (finsetSumDef_101 D n η Λ E)]; exact aux_le_lem_5406 hE h l hj .aux_sym_5108
    | aux_sym_5108 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | aux_sym_3864 l hj => rw [aux_sym_876, aux_sym_876 (aux_sym_9505 W E)]; exact aux_le_lem_5406 hE h l hj .top
    | aux_sym_5108 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem aux_lem_5915 : ∃ h_step_14826, AuxNs6542 (aux_sym_6141 W n E) h_step_14826 (zmodDef_190 D E) (AuxStruct27 T E) ∧
    ∀ u : W.M.F, aux_sym_6945 u → aux_sym_6440.AuxNs5301 (aux_sym_6141 W n E) h_step_14826 u ∧ aux_sym_6129 (aux_sym_6141 W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨aux_sym_2786, aux_sym_6817, h_step_11430, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨finsetDef_338 W n B E, ⟨aux_sym_2786, aux_lem_26008 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => aux_le_lem_7905 hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact aux_sym_10934 γ hγ
  · cases hx with
    | aux_sym_3864 l hj => exact ⟨_, aux_lem_30232 l _, rfl⟩
    | aux_sym_5108 => exact ⟨_, fun _ => aux_lem_3161, rfl⟩
    | top => exact ⟨_, fun _ => aux_lem_24873, (aux_sym_10185 hE).symm⟩
  · cases hx with
    | aux_sym_3864 l hj => exact (T l).aux_sym_8155 _ hj E hE
    | aux_sym_5108 => exact aux_sym_7087.aux_sym_169 _ _
    | top => exact aux_sym_7087.aux_sym_169 _ _
  · have := aux_eq_zero_lem_277 aux_sym_2786 ⟨aux_sym_6817.1, aux_sym_6817.2.aux_sym_6757 hE.1⟩ ⟨h_step_11430.1, h_step_11430.2.aux_sym_6757⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem aux_lem_1612 : AuxNs938 (aux_decl_194 T E) :=
  let ⟨_, G, _⟩ := aux_lem_5915 T hE h
  G.aux_exists_lem_135

theorem aux_lem_25958 {x : W.M.F} (hx : x ∈ aux_decl_194 T E) : AuxNs3846 x ∧ aux_sym_34 E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := aux_lem_5915 T hE h
  refine ⟨?_, hx.aux_sym_10355 (aux_lem_5172 E).1 fun _ _ hS => hS.aux_sym_35 hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.aux_lem_4523 hx
  simpa using (G.aux_lem_29589 hx).aux_sym_3123 G.aux_sym_2786 (G.aux_sym_10934 _ (G.aux_lem_4523 hx)) ((of_nnreal_lem_153 hγ).aux_sym_3123 E hE) inv 0

variable (T)
theorem aux_eq_lem_14130 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    aux_sym_6129 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * aux_sym_197 η else 0 := by
  obtain ⟨_, G, -⟩ := aux_lem_5915 T hE h
  rw [G.aux_eq_lem_5742 (.gen (.aux_sym_3864 l hj)) (.gen (.aux_sym_3864 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_step_34372 | h_step_34372
    · rw [aux_eq_lem_12818 hE (h.par l l.2) h_step_34372 hj', min_eq_left h_step_34372]
    · rw [aux_sym_876, aux_eq_lem_12818 hE (h.par l l.2) h_step_34372 hj, min_eq_right h_step_34372]
  · exact aux_lem_2193 hE h.aux_sym_9193 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem finset_eq_lem_135 : aux_sym_4518 Finset.univ (fun l => (T l).G n E) ⊞₂ finsetSumDef_101 D n η Λ E = aux_sym_9505 W E := by
  obtain ⟨_, G, -⟩ := aux_lem_5915 T hE h
  refine G.aux_eq_lem_950 ?_ (.gen .top)
  rw [← finset_eq_lem_84 (D := D) hE h.aux_sym_9193]
  exact .box (Span.aux_sym_4518 fun l _ => .gen (.aux_sym_3864 l le_rfl)) (.gen .aux_sym_5108)

theorem sum_le_of_nnreal_lem_14 (a : Λ × Fin n → ℝ≥0) : aux_sym_7087 (aux_sym_6141 W n E) (nnrealFinsetDef_7 T a E)
    (nnreal_aux_3 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • aux_sym_6937 η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := aux_lem_5915 T hE h
  have := G.aux_lem_29589 (finset_of_nnreal_lem_2 T E a)
  simp only [← eq_of_nnreal_lem_90 hE (aux_lem_30232 _ _)] at this
  rw [sum_eq_of_nnreal_finset_lem_5 hE _ (γ := fun q : Λ × Fin n => a q • nnrealDef_20 η q.1 (q.2 + 1)) fun q i =>
    (aux_lem_30232 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, nnrealDef_20, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem aux_lem_6181 (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ aux_decl_194 T E :=
  (aux_lem_1612 T hE h).smul _ _ (aux_lem_31904 T E q.1 q.2.2)
theorem aux_sym_10549 (a b : Λ × Fin n → ℝ≥0) : nnrealFinsetDef_7 T (a + b) E = nnrealFinsetDef_7 T a E ⊞₂ nnrealFinsetDef_7 T b E := by
  rw [nnrealFinsetDef_7, nnrealFinsetDef_7, nnrealFinsetDef_7,
    ← (aux_lem_1612 T hE h).aux_sym_8544 (fun q _ => aux_lem_6181 T hE h a q) fun q _ => aux_lem_6181 T hE h b q]
  exact aux_eq_lem_11186 fun q _ => (aux_sym_2792 _ _ _).symm
theorem aux_lem_3686 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    nnrealFinsetDef_7 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (aux_lem_1612 T hE h).aux_eq_lem_3505 (Finset.mem_univ q) (aux_lem_6181 T hE h a q) fun q' _ e => by
    rw [ha q' e, aux_sym_10020.nnreal_eq_zero_lem_2]
theorem aux_sym_6209 {z : W.M.F} (hz : z ∈ aux_decl_194 T E) (a : Λ × Fin n → ℝ≥0) :
    aux_sym_6129 z (nnrealFinsetDef_7 T a E) = ∑ l, ∑ j, a (l, j) * aux_sym_6129 z ((T l).G (j + 1) E) := by
  rw [nnrealFinsetDef_7, (aux_lem_1612 T hE h).sum_lem_175 hz fun q _ => aux_lem_6181 T hE h a q, Fintype.sum_prod_type]
  simp only [eq_of_nnreal_lem_359]
theorem sum_of_nnreal_lem_9 (a b : Λ × Fin n → ℝ≥0) : aux_sym_6129 (nnrealFinsetDef_7 T a E) (nnrealFinsetDef_7 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η := by
  rw [aux_sym_876, aux_sym_6209 T hE h (aux_mem_lem_47 T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [aux_sym_876, aux_sym_6209 T hE h (aux_lem_31904 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [aux_eq_lem_14130 T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [aux_eq_lem_14130 T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem sum_eq_of_nnreal_lem_5 (a : Λ × Fin n → ℝ≥0) :
    aux_sym_6129 (nnrealFinsetDef_7 T a E) (aux_sym_9505 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * aux_sym_197 η := by
  rw [aux_sym_876, aux_sym_6209 T hE h (aux_lem_533 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).aux_sym_3703 _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem of_nnreal_lem_337 (a : Λ × Fin n → ℝ≥0) : AuxStruct273 (nnrealFinsetDef_7 T a) where
  eqv g E hE := by
    rw [nnrealFinsetDef_7, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun q _ => by rw [smul_comm, ((T q.1).aux_sym_10068 _ q.2.2).eqv g E hE]
  aux_sym_3123 E hE := (aux_lem_25958 hE h (aux_mem_lem_47 T E a)).1

omit [W.IsDense] hE h
theorem aux_sym_6338 (E : aux_sym_1797 → ZMod (p ^ n)) : nnrealFinsetDef_7 T 0 E = 0 := aux_eq_zero_lem_1626 fun _ _ => aux_sym_10020.nnreal_eq_zero_lem_2 _
theorem aux_sym_9718 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) : nnrealFinsetDef_7 T (t • a) E = t • nnrealFinsetDef_7 T a E := by
  rw [nnrealFinsetDef_7, nnrealFinsetDef_7, aux_sym_670]
  exact aux_eq_lem_11186 fun q _ => mul_smul _ _ _
theorem eq_of_zmod_nnreal_lem_54 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    nnrealFinsetDef_7 T a (fun ω => β * E ω) = nnrealFinsetDef_7 T a E :=
  aux_eq_lem_11186 fun q _ => by rw [(T q.1).aux_sym_2542 _ q.2.2 β E hE]
theorem eq_of_zmod_nnreal_lem_37 (a : Λ × Fin n → ℝ≥0) {E E' : aux_sym_1797 → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    nnrealFinsetDef_7 T a E = nnrealFinsetDef_7 T a E' :=
  aux_eq_lem_11186 fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
    · rw [(T q.1).zmod_fld_2 _ q.2.2 E E' (e q.1 q.2 h0)]

end aux_sym_4249.aux_sym_1256.AuxNs4970
