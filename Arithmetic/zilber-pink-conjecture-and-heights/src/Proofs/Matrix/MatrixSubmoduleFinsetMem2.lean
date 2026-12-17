import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero9
import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_6529.AuxNs5161 AuxNs4961
open W (aux_sym_5458 aux_sym_816 matrixDef_334)

variable {D : AuxStruct54}

theorem aux_mem_lem_2023 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) : aux_sym_47 γ y ∈ D.X :=
  aux_sym_6759 γ y ▸ (aux_sym_2279 h).2.2.2 y m
theorem aux_eq_lem_4360 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) {U : aux_sym_5898 D.n} (h : D.aux_sym_1508 U = ⊥) :
    D.aux_sym_1508 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : aux_sym_5898 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem aux_lem_8046 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) {x : aux_sym_3583 D.n ℝ} (c : D.aux_sym_3590 x) : D.aux_sym_3590 (aux_sym_47 γ x) := by
  have a := aux_sym_2279 h
  obtain ⟨-, -, -, m, -⟩ := aux_lem_25332 D D (aux_sym_3395 γ) _ x a (aux_lem_4423 (aux_lem_32166 c.1))
  refine ⟨aux_mem_lem_2023 h c.1, ?_⟩
  rw [← aux_sym_6759]
  change D.aux_sym_1508 (D.aux_decl_364 (aux_sym_4062 (aux_sym_3395 γ) *ᵥ x)) = ⊥
  rw [m]
  exact aux_eq_lem_4360 a c.2
theorem aux_eq_zero_lem_1090 {y : aux_sym_3583 D.n ℝ} (c : D.aux_sym_3590 y) {U : aux_sym_5898 D.n} (a : D.aux_sym_7570 U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.aux_decl_364 y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.aux_decl_364 y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have aux_sym_3184 : y ∈ aux_sym_4713 (D.aux_decl_364 y) := (aux_lem_32166 c.1).2.2
  have aux_sym_1303 : ∀ b ∈ D.aux_decl_364 y, ∀ b' ∈ D.aux_decl_364 y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.aux_decl_364 y, b ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    aux_sym_6671.aux_sym_2902.aux_sym_8566.aux_eq_zero_lem_192 (aux_sym_6671.aux_sym_2902.aux_sym_8566.aux_eq_zero_lem_1652 c.1 (aux_eq_zero_lem_1726 c.2 y aux_sym_3184 _ (aux_sym_7515 m)) (by
      rw [aux_sym_6671.aux_sym_2902.aux_decl_12, aux_sym_122.aux_eq_lem_5730, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.aux_decl_364 y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have aux_sym_9404 := hU b (le m) x hx
    refine z _ aux_sym_9404 ?_
    rw [aux_eq_lem_8861, aux_sym_1303 b m _ aux_sym_9404, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have aux_sym_9440 := hU x hx x' hx'
  refine z _ aux_sym_9440 ?_
  rw [aux_eq_lem_8861, aux_eq_lem_10312, s1 _ aux_sym_9440 x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem aux_lem_28187 {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} {y : aux_sym_3583 D.n ℝ} (s : aux_sym_2788 D R) (sp : aux_sym_5458 D R y) {α : aux_sym_5046 D.n ℚ}
    (a : D.AuxNs199 D α) (q : AuxNs4330 R α) (q' : AuxNs4330 R α⁻¹) : aux_sym_5458 D (aux_sym_8270 F R) (aux_sym_816 α y) := by
  have aux_sym_9054 : ∀ β : aux_sym_5046 D.n ℚ, AuxNs4330 R β → matrixDef_334 R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (aux_lem_24355 (h i j)).1⟩
  refine aux_sym_6529.aux_sym_7990.aux_lem_29261 (aux_sym_6529.aux_sym_7990.aux_lem_21359 a (aux_sym_9054 α q) (aux_sym_9054 _ q') sp) ?_
  have aux_sym_8675 := s.1
  have f1 : R.factorial ≤ A 1 R := aux_sym_3081 aux_sym_8675 le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := aux_sym_9569 aux_sym_8675 f1 (aux_sym_2745 aux_sym_8675 (by decide))
  have aux_sym_2616 : R * R.factorial ^ 2 ≤ A 3 R := aux_sym_255 aux_sym_8675 (aux_sym_151 le_rfl) (up f2)
  have aux_sym_9157 : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := aux_sym_255 aux_sym_8675 aux_sym_2616 (up f1)
  have e : F R ≤ aux_sym_8270 F R := aux_le_lem_6760 g (j := 0) (by decide)
  exact (up aux_sym_9157 (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem aux_mem_lem_1013 {F : ℕ → ℕ} (g : AuxStruct114 F) (red : aux_sym_4729.auxDef_12687 F) (aux_sym_9323 : aux_sym_5021.aux_sym_8373 F) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) {R : ℕ} {y : aux_sym_3583 D.n ℝ}
    (s : aux_sym_2788 D R) (sp : aux_sym_5458 D R y) : ∃ γ ∈ D.aux_sym_5807 3, aux_sym_6445.aux_sym_1951 D (aux_sym_8270 F R) (aux_sym_47 γ y) := by
  obtain ⟨aux_sym_5344, aux_sym_5911, N, hN, U, hA, hU, den⟩ := sp
  have aux_sym_4298 : y ∈ D.X := aux_sym_5344.1
  have c : D.aux_sym_3590 y := ((aux_sym_1033 D).2.1 y aux_sym_4298).2 aux_sym_5911
  have aux_sym_1303 := aux_eq_zero_lem_1090 c hA hU
  obtain ⟨γ, hγ, aux_sym_3555⟩ := (red D R s).1 y aux_sym_4298
  have aux_sym_1524 := aux_decl_416 hγ
  obtain ⟨h_step_35601, -, -⟩ := aux_sym_122.aux_sym_79 aux_lem_8125 aux_lem_25332 aux_sym_1524 (aux_lem_4423 hA)
  have den' := aux_sym_122.aux_lem_17073 aux_sym_1524 den
  choose v aux_sym_6589 using fun i => den'.2 (Pi.single i 1)
  have pr : D.AuxNs244 (U.map (aux_sym_5088 γ).mulVecLin) N (of v)ᵀ :=
    aux_lem_31429 den'.1 v fun i => ⟨(aux_sym_6589 i).1, fun x m => by simpa only [aux_eq_lem_6205] using (aux_sym_6589 i).2 x m⟩
  have aux_sym_2767 := (red D (F R) (aux_lem_30134 s (aux_sym_10656 g R))).2.1 _ (aux_sym_47 γ y) N (of v)ᵀ aux_sym_3555 h_step_35601 pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (aux_sym_10656 g R)).trans (aux_sym_10656 g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (aux_sym_2767 i j).trans (by
    push_cast; gcongr)
  have aux_sym_4680 : U.map (aux_sym_5088 γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (aux_sym_5088 γ).mulVecLin | aux_sym_5021.aux_sym_8288 (F (F R) * R ^ 2) w} := by
    intro x m
    have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ aux_sym_3759).1 ?_
    have col : ∀ j, aux_sym_7755 ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (aux_sym_5088 γ).mulVecLin | aux_sym_5021.aux_sym_8288 (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => AuxNs924.aux_lem_17504 (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • aux_sym_7755 ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (aux_sym_122.aux_sym_5360 h_step_35601 (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • aux_sym_7755 (Pi.single j 1 : aux_sym_3583 D.n ℤ) by
        simp only [aux_eq_lem_6205, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : aux_sym_5021.aux_sym_9112 (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have h_step_7231 : aux_sym_5021.aux_sym_5784 (F (F R) * R ^ 2 + R) (U.map (aux_sym_5088 γ).mulVecLin) :=
    aux_sym_4680.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => AuxNs924.aux_sym_8505 (h.2 i) le_self_add⟩)
  have h_step_264 : D.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) := ⟨h_step_35601.1, h_step_35601.2.1, aux_sym_122.aux_mem_lem_127 hA.2.2⟩
  have hom : ∀ x, aux_sym_5088 γ * ad D.L ℚ x = ad D.L ℚ (aux_sym_5088 γ *ᵥ x) * aux_sym_5088 γ := (aux_sym_2279 hγ).2.2.1
  have aux_sym_5107 : U.map (aux_sym_5088 γ).mulVecLin ≤ D.aux_sym_5619 (U.map (aux_sym_5088 γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine aux_iff_lem_1823.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (aux_sym_5088 γ *ᵥ u) *ᵥ (aux_sym_5088 γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, aux_sym_1303 u hu w hw, mulVec_zero]
  have aux_sym_8367 := ((aux_sym_9323 D _ (U.map (aux_sym_5088 γ).mulVecLin) (U.map (aux_sym_5088 γ).mulVecLin) sl).2.2.2 h_step_7231).2.2.2.2.1 _ h_step_264 aux_sym_5107
  have Q : aux_sym_6058 (F (F R)) := (s.1.trans (aux_sym_10656 g R)).trans (aux_sym_10656 g _)
  have aux_sym_6612 : R ≤ A 0 (F (F R)) := (aux_sym_10656 g R).trans (aux_sym_10656 g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := aux_sym_9569 Q aux_sym_6612 (aux_sym_2745 Q (by decide))
  have aux_sym_1252 : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := aux_sym_255 Q (aux_sym_151 le_rfl) (up r2)
  have aux_sym_8663 : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q aux_sym_1252 (up aux_sym_6612)
  have aux_sym_1726 : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up aux_sym_8663 (by decide : 3 ≤ 9)).trans (g.le _))
  have aux_sym_9842 : F (F (F (F R))) ≤ aux_sym_8270 F R := aux_sym_249 g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, aux_lem_8046 hγ c, fun j => AuxNs924.aux_sym_8505 (aux_sym_8367 j.1) (aux_sym_1726.trans aux_sym_9842)⟩
theorem aux_lem_25902 (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) : auxDef_1618 := fun F g red aux_sym_9323 D R y s sp =>
  ⟨aux_mem_lem_1013 g red aux_sym_9323 aux_sym_1033 s sp, fun _ a q q' => aux_lem_28187 g s sp a q q'⟩
theorem aux_lem_13870 : auxDef_1618 := aux_lem_25902 (aux_lem_13045 aux_lem_25823 aux_lem_31058)
end aux_sym_4729.AuxNs4685
