import Proofs.Matrix.MatrixFinrankSubmoduleEq16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix Module aux_sym_6671.L
variable {n m : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {D F : AuxStruct54} {U W : aux_sym_5898 D.n}

theorem aux_sym_10453.aux_decl_157 (i : aux_sym_3583 m ℚ →ₗ[ℚ] aux_sym_3583 n ℚ) (p : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    aux_sym_10453 L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem aux_sym_10453.hom {ι π} (s : aux_sym_10453 D.L F.L ι π) (e : aux_sym_4062 π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.aux_sym_3763, fun y a => by
  have := aux_mem_lem_231 (fun _ => (s.aux_decl_221 ℝ).aux_sym_283) a
  rwa [show aux_sym_3042 ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def AuxNs3201 (U : aux_sym_5898 D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem AuxNs3201.aux_sym_7045 (h : AuxNs3201 D U) : ∃ W, AuxNs3201 D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (aux_sym_9261 D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (aux_sym_9261 D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((aux_eq_lem_8861 x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply'] at a
  · by_contra z
    have i := mem_of_submodule_lem_51 (L := D.L) (U := ⊤) (V := U) (W := aux_sym_4713 U) (fun x _ y a => aux_sym_7515 (h x y a)) D.y₀ aux_lem_29828
    have t : aux_sym_2332 D.L D.y₀ *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U := by
      rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (aux_sym_7515 a) (Submodule.smul_mem _ _ (i _ (i _ (aux_sym_7515 a))))
    have k := aux_lem_31391 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) (aux_sym_8218 x))).2 (fun u c => by
      have : (((u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', aux_eq_lem_3627, ← this]
      simp [aux_sym_9261, aux_sym_8218, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := aux_sym_8218 x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem AuxNs3201.aux_sym_10990 (h : AuxNs3201 D U) (h' : AuxNs3201 D W) (c : IsCompl U W) : ∃ (F : AuxStruct54) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    aux_sym_10453 D.L F.L ι π ∧ aux_sym_4062 π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := finrank_linear_map_eq_lem_4 (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [aux_sym_5935, add_mulVec])) (fun x y z => Subtype.ext (by simp [aux_sym_8511, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (aux_eq_lem_10312 _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (aux_sym_211 _ _ _))
  let q := U.projectionOnto W c
  have aux_sym_1323 : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have aux_sym_1492 : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, aux_sym_1323, aux_sym_1492 w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [aux_eq_lem_10312]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : aux_sym_10453 D.L L' _ _ := aux_sym_10453.aux_decl_157 (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [aux_sym_1323]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := aux_sym_1492 _ (by rw [aux_eq_lem_10312]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, aux_sym_1323, aux_sym_1492 w a, add_zero, aux_sym_5935, add_mulVec, this]
      rw [z]
      exact congrArg e (aux_sym_1323 ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.aux_decl_221 ℝ).aux_sym_283 D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [aux_sym_1323 ⟨x, a⟩]
  · simp [aux_sym_1492 x a]
  · exact (e.symm x).2

theorem aux_eq_zero_lem_225 (hc : Lie.aux_sym_8163) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem aux_lem_19925 (hc : Lie.aux_sym_8163) (N : ℕ) : ∀ D : AuxStruct54, D.n = N → ∃ S : Set (Σ F : AuxStruct54, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.AuxNs46 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [aux_eq_zero_lem_225 hc z a, aux_eq_zero_lem_1359, zero_mulVec]⟩
  by_cases s : Lie.AuxNs46 D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : aux_sym_5046 D.n ℚ).map _ = _ from aux_eq_lem_4667, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : AuxNs3201 D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.aux_sym_7045
  have key : ∀ U W, AuxNs3201 D U → AuxNs3201 D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : AuxStruct54, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.AuxNs46 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.aux_sym_10990 i' c
    obtain ⟨S, x1, aux_sym_9368, aux_sym_9616⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := aux_sym_9368 p hp
      refine ⟨aux_sym_2778, y2, ⟨s.aux_sym_3763.mul h_step_28263.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change aux_sym_4062 (p.2 * π) *ᵥ y ∈ _
        rw [aux_eq_lem_15563, ← mulVec_mulVec]
        exact h_step_28263.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := aux_sym_9215 x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.aux_decl_151]⟩
    · have := aux_sym_9616 (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * aux_sym_4062 ι = aux_sym_4062 ι * ad F.L ℝ (aux_sym_4062 π *ᵥ y) := (s.aux_decl_221 ℝ).aux_sym_5436 y
      rw [← a u hu, ← eq_of_matrix_lem_481, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, aux_sym_9368, aux_sym_9616⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', aux_sym_2778, y2, h_step_28263⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union aux_sym_2778, fun p a => a.elim (aux_sym_9368 p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [aux_eq_lem_16176, mulVec_add, aux_sym_9616 u hu w hw (fun p k => a p (.inl k)) y b,
    h_step_28263 w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem aux_decl_456 (hc : Lie.aux_sym_8163) : auxDef_650 := fun D => by
  obtain ⟨S, a, b, c⟩ := aux_lem_19925 hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure aux_sym_9779 (D : AuxStruct54) (F : Fin m → AuxStruct54) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  aux_sym_10448 : ∀ j, aux_sym_10453 D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  aux_sym_4253 : ∀ i j, j ≠ i → π i * ι j = 0
  aux_sym_3129 : ∀ j, aux_sym_4062 (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem sum_eq_lem_358 (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, aux_sym_3583 (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem aux_lem_14623 (e : ∑ j, ι j * π j = 1) (y : aux_sym_3583 n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem eq_of_sum_lem_25 (e : ∑ j, ι j * π j = 1) {x y : aux_sym_3583 n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← aux_lem_14623 e x, ← aux_lem_14623 e y]; simp only [h]
theorem eq_of_matrix_sum_lem (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => eq_of_sum_lem_25 e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem aux_exists_lem_358 (F : Fin m → AuxStruct54) : ∃ D ι π, aux_sym_9779 D F ι π := by
  obtain ⟨L, e, he⟩ := finrank_linear_map_eq_lem_4 (V := ∀ j, aux_sym_3583 (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [aux_sym_5935, add_mulVec]) (fun x y z => funext fun j => by simp [aux_sym_8511, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => aux_eq_lem_10312 _ _) fun x y z => funext fun j => sub_eq_of_eq_add (aux_sym_211 _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => aux_sym_3583 (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => aux_sym_3583 (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, aux_sym_10453 L (F j).L (ι j) (π j) := fun j => aux_sym_10453.aux_decl_157 _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, aux_eq_zero_lem_1359]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := sum_eq_lem_358 (fun j => ((s j).aux_decl_221 ℝ).one) (fun i j d => by rw [← eq_of_matrix_lem_643, o i j d, matrix_eq_zero_lem_18]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, mem_of_matrix_sum_lem (fun j => (s j).aux_decl_221 ℝ) (by simp only [← eq_of_matrix_lem_643, ← sum_eq_of_matrix_lem_35, t, aux_eq_lem_9661]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end aux_sym_6671.Top.U
