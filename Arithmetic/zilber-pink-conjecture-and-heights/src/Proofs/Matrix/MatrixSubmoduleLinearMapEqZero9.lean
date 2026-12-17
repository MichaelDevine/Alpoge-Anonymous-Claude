import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_8566
open Matrix aux_sym_6671.L
variable {D : AuxStruct54} {x y z : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {a : aux_sym_3583 D.n ℚ}
theorem aux_eq_zero_lem_2033 (d : D.aux_sym_1508 U = U) : ∀ a ∈ aux_sym_4713 U, ∀ z ∈ aux_sym_4713 (D.aux_sym_5619 U), aux_decl_12 D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((aux_lem_31391 (W := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((aux_eq_lem_3627 _ _).trans (aux_eq_zero_lem_1400 (fun x hx => ?_) a m))) c)
  have : D.aux_sym_1508 U ≤ LinearMap.ker (toBilin' (aux_sym_9261 D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_iff_lem_1823.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem linear_map_lem_18 (a : aux_sym_3583 D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [aux_sym_211, m, m', aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
theorem linear_map_mem_lem_7 (h : aux_sym_8701 D y a) : y ∈ aux_sym_4713 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := aux_lem_33201.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, aux_eq_lem_10312, ← aux_eq_lem_3564, show ad D.L ℝ y *ᵥ aux_sym_8218 a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem mem_of_linear_map_lem_5 (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.aux_sym_5619 U := aux_iff_lem_1823.2 fun x m => by
  rw [aux_eq_lem_10312, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem aux_eq_zero_lem_1652 (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ aux_decl_12 D z z) : z = 0 := by_contra fun d => by
  have := aux_lt_lem_592 h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem aux_eq_zero_lem_192 (h : aux_sym_8218 a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem aux_lem_1043 (h : y ∈ D.X) : D.aux_sym_5787 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
theorem aux_sym_9828 : auxDef_11408 := fun D => by
  have aux_sym_10256 := aux_lem_15211 aux_lem_25823 aux_lem_31058 aux_lem_6194 aux_lem_11768
  have aux_sym_5655 := aux_lem_26434 aux_lem_25823 aux_lem_31058 aux_sym_10256 (aux_lem_27623 aux_lem_25823 aux_lem_31058 aux_lem_6194)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => aux_iff_lem_1689.1 (aux_sym_7515 k) y (aux_lem_32166 h).2.2, fun k =>
    mem_of_linear_map_lem_5 (sInf_le ⟨linear_map_lem_18 a, linear_map_mem_lem_7 k⟩)⟩, fun _ => aux_eq_zero_lem_1652 h, fun _ => aux_eq_zero_lem_2033⟩⟩
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, aux_sym_6643⟩ := (aux_sym_5655 D ⊤ D.y₀).1 (aux_lem_1043 aux_sym_3129)
  have w : ∀ y ∈ D.X, y ∈ D.aux_sym_179 U D.y₀ := fun y m => aux_sym_6643 ▸ ⟨m, aux_lem_29828⟩
  obtain ⟨tt, aux_sym_1596, -⟩ := (aux_sym_5655 D U _).2 t0
  have aux_sym_10648 : ∀ y V, D.aux_sym_5787 V y → (∀ x ∈ D.X, x - y ∈ aux_sym_4713 V) → D.pp y ≤ aux_sym_4713 V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := iff_of_nhds_lem aux_lem_25823 aux_lem_31058 aux_lem_6194 v.1 Filter.univ_mem p
    exact (e _ (aux_lem_13239 v.2.1) (aux_sym_10238 v.2.2)).1 (k x a)
  have aux_sym_9199 : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ aux_sym_4713 U := fun y m v => aux_sym_10648 y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have aux_sym_4131 : ∀ y ∈ D.X, y ∈ aux_sym_4713 U := fun y m => by
    obtain ⟨a, ha, c⟩ := (aux_sym_10256 D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1689.1 c _ (aux_sym_9199 y m v), neg_zero, zero_mulVec]
    have e := aux_sym_6513 (L := D.L) (y - a)
    rw [aux_sym_6328, sub_mulVec, aux_iff_lem_1689.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (aux_eq_zero_lem_1652 m e (by
      rw [aux_decl_12, sub_dotProduct, show a ⬝ᵥ _ = 0 from aux_eq_zero_lem_2033 aux_sym_1596 a ha _ c, aux_eq_lem_3627, trace_eq_lem_82, z, trace_zero, sub_zero]))]
  have h_step_24890 : ∀ a, a ∈ D.aux_sym_5619 U ↔ ∀ x ∈ D.X, aux_sym_8701 D x a := fun a => ⟨fun k x m => aux_iff_lem_1689.1 (aux_sym_7515 k) x (aux_sym_4131 x m), fun k =>
    mem_of_linear_map_lem_5 (t0.2 _ (linear_map_lem_18 a) (inf_le_right.trans (aux_sym_10648 _ _ (aux_lem_4423 ⟨aux_sym_3129, linear_map_lem_18 a, linear_map_mem_lem_7 (k _ aux_sym_3129)⟩) fun x b =>
      sub_mem (linear_map_mem_lem_7 (k x b)) (linear_map_mem_lem_7 (k _ aux_sym_3129)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => aux_eq_zero_lem_192 (aux_eq_zero_lem_1310 t0.1 _ (aux_sym_7515 m) fun x b =>
    (aux_eq_lem_3627 _ _).trans (aux_eq_zero_lem_2033 aux_sym_1596 x b _ (aux_sym_7515 k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, h_step_24890, fun y m =>
      ⟨tt y (w y m), aux_sym_4131 y m, fun V v => ((aux_sym_5655 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := eq_zero_of_submodule_lem_9 (L := D.L) U (fun w a k => aux_eq_zero_lem_192 (aux_eq_zero_lem_1310 t0.1 _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (h_step_24890 _).2 fun x a => aux_eq_zero_lem_1310 (aux_lem_1043 a) _ aux_lem_29828 fun v _ => ?_, add_sub_cancel _ _⟩
  rw [aux_eq_lem_8861, aux_eq_zero_lem_1400 k _ (aux_sym_9199 x a v), neg_zero]

end aux_sym_6671.aux_sym_2902.aux_sym_8566
