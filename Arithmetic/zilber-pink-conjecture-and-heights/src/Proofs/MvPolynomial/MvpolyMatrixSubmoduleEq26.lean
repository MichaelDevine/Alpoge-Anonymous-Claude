import Proofs.MvPolynomial.MvpolyMatrixLinIndep4
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
namespace aux_sym_122
open aux_sym_6671.L
variable {n : ℕ} {D : AuxStruct54} {U U' : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}

theorem aux_sym_10662 (γ δ : aux_sym_5527 n) (v : aux_sym_3583 n ℝ) : aux_sym_47 (γ * δ) v = aux_sym_47 γ (aux_sym_47 δ v) := by
  change aux_sym_7426 ℝ (γ * δ) *ᵥ v = aux_sym_7426 ℝ γ *ᵥ aux_sym_7426 ℝ δ *ᵥ v
  rw [aux_eq_lem_4990, mulVec_mulVec]
theorem aux_sym_324 (v : aux_sym_3583 n ℝ) : aux_sym_47 1 v = v := by
  change aux_sym_7426 ℝ 1 *ᵥ v = v
  rw [aux_eq_lem_9070, one_mulVec]
theorem aux_eq_lem_9447 (γ : aux_sym_5527 n) : (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ := by
  have : aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ := by ext i j; simp [aux_sym_4062, aux_sym_5088]
  rw [this]; rfl
theorem subset_of_subgroup_lem_4 (Γ : Subgroup (aux_sym_5527 n)) (S : Set (aux_sym_3583 n ℝ)) : S ⊆ aux_sym_1032 Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (aux_sym_324 v).symm⟩
theorem aux_sym_7798 (h : auxDef_4889 D.L D.y₀ γ) (hx : x ∈ D.X) : aux_sym_47 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem aux_sym_4841 (hx : x ∈ D.X) : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx
theorem eq_of_matrix_lem_167 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : aux_sym_3583 n ℚ) : aux_sym_8218 (A *ᵥ a) = aux_sym_4062 A *ᵥ aux_sym_8218 a := by
  funext i; simp [aux_sym_8218, aux_sym_4062, mulVec, dotProduct]
theorem aux_eq_lem_11509 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_7755 (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ aux_sym_7755 a := by
  funext i; simp [aux_sym_7755, mulVec, dotProduct]
theorem aux_eq_lem_11692 (a : aux_sym_3583 D.n ℚ) : ad D.L ℝ (aux_sym_8218 a) = aux_sym_4062 (ad D.L ℚ a) := by
  ext p q; simp [ad, aux_sym_8218, aux_sym_4062, Matrix.sum_apply]
theorem aux_eq_lem_5730 (a b : aux_sym_3583 D.n ℚ) : aux_sym_8218 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 b = ((a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [aux_sym_8218, aux_sym_9261, mulVec, dotProduct]
theorem aux_lem_33201 {V : aux_sym_5898 n} {a : aux_sym_3583 n ℚ} (h : a ∈ V) : aux_sym_8218 a ∈ aux_sym_4713 V := Submodule.subset_span ⟨a, h, rfl⟩
theorem aux_sym_7129 {V V' : aux_sym_5898 n} (h : V ≤ V') : aux_sym_4713 V ≤ aux_sym_4713 V' := Submodule.span_mono (Set.image_mono h)
theorem aux_lem_7492 {V : aux_sym_5898 n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : aux_sym_3583 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (aux_sym_8218 a) ∈ W) {v : aux_sym_3583 n ℝ} (aux_sym_6589 : v ∈ aux_sym_4713 V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) aux_sym_6589
theorem aux_mem_lem_2277 (h : D.aux_sym_5787 U y) {v : aux_sym_3583 D.n ℝ} (aux_sym_6589 : v ∈ aux_sym_4713 U) : ad D.L ℝ y *ᵥ v ∈ aux_sym_4713 U :=
  aux_lem_7492 (ad D.L ℝ y).mulVecLin _ h.2.2 aux_sym_6589
theorem aux_mem_lem_1262 (h : D.aux_sym_5787 U y) {v : aux_sym_3583 D.n ℝ} (aux_sym_6589 : v ∈ aux_sym_4713 U) : aux_sym_2332 D.L y *ᵥ v ∈ aux_sym_4713 U := by
  rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem aux_sym_6589 (Submodule.smul_mem _ _ (aux_mem_lem_2277 h (aux_mem_lem_2277 h aux_sym_6589)))
theorem aux_lem_4423 (h : D.aux_sym_7570 U y) : D.aux_sym_5787 U y := ⟨h.1, h.2.1, fun a ha => by
  rw [aux_eq_lem_10312]
  exact neg_mem (aux_lem_7492 (ad D.L ℝ (aux_sym_8218 a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, aux_eq_lem_11692, ← eq_of_matrix_lem_167]; exact aux_lem_33201 (h.2.1 a ha b hb)) h.2.2)⟩
theorem aux_lem_18342 (h : y ∈ D.X) : D.aux_sym_5787 ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 by funext i; simp [aux_sym_8218], mulVec_zero]; exact zero_mem _⟩
theorem aux_mem_lem_1481 (h : y ∈ D.X) : y ∈ D.aux_sym_179 U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem aux_eq_lem_15017 (h : x - y ∈ aux_sym_4713 U) : D.aux_sym_179 U x = D.aux_sym_179 U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem aux_lem_20054 (h : IsClosed D.X) : IsClosed (D.aux_sym_179 U y) :=
  h.inter ((aux_sym_4713 U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem aux_lem_31129 (u v : aux_sym_3583 D.n ℝ) : u ⬝ᵥ D.aux_sym_6532 y *ᵥ v = -(u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ v) := by
  rw [AuxStruct54.aux_sym_6532, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem aux_lem_24295 (h : y ∈ D.X) : (D.aux_sym_6532 y).PosDef := (aux_sym_4841 h).2
theorem aux_sym_5360 (h : D.aux_sym_5787 U y) {w : aux_sym_3583 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (aux_lem_24295 h.1).dotProduct_mulVec_pos (x := aux_sym_8218 w) fun e => ne (funext fun i => by simpa [aux_sym_8218] using congrFun e i)
  have z := aux_lem_7492 (Matrix.toLinearMap₂' ℝ (aux_sym_9261 D.L ℝ) (aux_sym_8218 w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', aux_eq_lem_5730, o a ha]; simp) (aux_mem_lem_1262 h (aux_lem_33201 hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, aux_lem_31129, z, neg_zero] at p
  exact p.false
theorem aux_lem_17073 (h : auxDef_4889 D.L D.y₀ γ) {N : ℕ} (d : D.AuxNs313 U N) : D.AuxNs313 (U.map (aux_sym_5088 γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (aux_eq_lem_11509 _ _).symm⟩, ?_⟩
  rintro _ ⟨v, aux_sym_6589, rfl⟩
  have e : (N : ℚ) • aux_sym_7755 a - aux_sym_7755 (γ.1 *ᵥ b) = aux_sym_7426 ℚ γ *ᵥ ((N : ℚ) • aux_sym_7755 (γ⁻¹.1 *ᵥ a) - aux_sym_7755 b) := by
    rw [mulVec_sub, mulVec_smul, aux_eq_lem_11509, aux_eq_lem_11509, mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
  rw [e, ← o v aux_sym_6589, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ aux_sym_7426 ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, aux_eq_lem_15457 h]
theorem aux_sym_79 (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (h : auxDef_4889 D.L D.y₀ γ) (o : D.aux_sym_5787 U y) :
    D.aux_sym_5787 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) ∧ aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) ∧
      D.aux_sym_5355 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) = D.aux_sym_5355 U y := by
  obtain ⟨a, b, c, -⟩ := aux_sym_6849 D D _ U y ((lv D 1).2 γ h) o
  rw [aux_eq_lem_9447] at a b c
  exact ⟨a, b, c⟩
theorem aux_mem_lem_127 {v : aux_sym_3583 D.n ℝ} (aux_sym_6589 : v ∈ aux_sym_4713 U) : aux_sym_47 γ v ∈ aux_sym_4713 (U.map (aux_sym_5088 γ).mulVecLin) := by
  rw [← aux_eq_lem_9447]
  exact aux_lem_7492 (aux_sym_4062 (aux_sym_5088 γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← eq_of_matrix_lem_167]; exact aux_lem_33201 ⟨a, ha, rfl⟩) aux_sym_6589

theorem aux_sym_4850 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (alg : auxDef_9491) : F.auxDef_4846 := by
  rintro D _ κ _ θ 𝒯 m0 aux_sym_9946 b rfl
  have aux_sym_1254 : ∀ U y, D.aux_sym_7570 U y → aux_sym_108 D.L D.y₀ U = D.aux_sym_179 U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.aux_sym_1043 S ↔ ∃ U y, D.aux_sym_7570 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← aux_sym_1254 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [aux_sym_1254 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (aux_sym_10256 D ⊥ p (aux_lem_18342 hp)).2.2.2.2.1
  have le : ∀ U, D.aux_sym_7570 U p → D.aux_sym_179 (D.aux_decl_364 p) p ⊆ D.aux_sym_179 U p := fun U a v h => ⟨h.1, aux_sym_7129 (V := D.aux_decl_364 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.aux_sym_7570 U y → p ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) → ∃ γ ∈ D.aux_sym_5807 3, D.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) p ∧
      aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 (U.map (aux_sym_5088 γ).mulVecLin) p ∧ D.aux_sym_5355 (U.map (aux_sym_5088 γ).mulVecLin) p = D.aux_sym_5355 U y := by
    rintro U y a ⟨γ, hγ, v, aux_sym_6589, rfl⟩
    obtain ⟨o, e⟩ := (aux_sym_5791 D U y (aux_lem_4423 a)).1 v aux_sym_6589
    obtain ⟨c, d, f⟩ := aux_sym_79 lv aux_sym_6849 (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, aux_mem_lem_127 (by simpa using add_mem aux_sym_6589.2 a.2.2)⟩, by rw [← d, aux_eq_lem_15017 aux_sym_6589.2], f.trans e⟩
  have aux_sym_3558 := fun U y (a : D.aux_sym_7570 U y) => (alg D 3 κ θ 𝒯 m0 aux_sym_9946 b U y (aux_lem_4423 a)).2
  have aux_sym_5495 : p ∈ D.aux_sym_3023 p := subset_of_subgroup_lem_4 _ _ (aux_mem_lem_1481 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, aux_sym_5495⟩, fun S h => ?_⟩, aux_sym_3558 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, aux_sym_6589, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c aux_sym_6589)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (aux_sym_10662 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ aux_sym_5495)
    exact ⟨_, c, f.trans ((aux_sym_3558 U y a).symm.trans ((congrArg _ e.symm).trans (aux_sym_3558 _ _ am))),
      aux_lem_17073 (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (aux_sym_1032 (D.aux_sym_5807 3)) (((aux_sym_5791 D _ p (aux_lem_4423 am)).2.1 U (aux_lem_4423 a) (le U a)).2 e.le)⟩
end aux_sym_122

end aux_sym_6671
