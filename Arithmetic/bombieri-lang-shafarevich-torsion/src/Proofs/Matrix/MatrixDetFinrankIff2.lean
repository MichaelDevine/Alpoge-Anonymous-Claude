import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module
variable {n n' : ℕ} {U V : aux_sym_5898 n} {y : aux_sym_3583 n ℝ}

theorem aux_sym_4674 {R : Type} [Field R] [CharZero R] {y : aux_sym_3583 n R} :
    y ∈ Submodule.span R ((fun x i => (x i : R)) '' (U : Set (aux_sym_3583 n ℚ))) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
theorem aux_lem_33201 : y ∈ aux_sym_4713 U ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := aux_sym_4674
theorem aux_lem_3956 {y : aux_sym_3583 n ℂ} : y ∈ aux_sym_13 U ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := aux_sym_4674
theorem aux_sym_7515 {x : aux_sym_3583 n ℚ} (h : x ∈ U) : aux_sym_8218 x ∈ aux_sym_4713 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem aux_iff_lem_1369 {x : aux_sym_3583 n ℚ} : aux_sym_8218 x ∈ aux_sym_4713 U ↔ x ∈ U := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact ⟨fun h => (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e (x i))).mp (aux_lem_33201.1 h φ), aux_sym_7515⟩
theorem aux_lem_31391 {W : Submodule ℝ (aux_sym_3583 n ℝ)} : aux_sym_4713 U ≤ W ↔ ∀ x ∈ U, aux_sym_8218 x ∈ W := Submodule.span_le.trans Set.image_subset_iff
theorem aux_sym_2070 : aux_sym_4713 U ≤ aux_sym_4713 V ↔ U ≤ V := aux_lem_31391.trans (forall₂_congr fun _ _ => aux_iff_lem_1369)
theorem aux_lem_29828 : y ∈ aux_sym_4713 ⊤ := aux_lem_33201.2 fun _ => trivial
theorem aux_eq_lem_7561 : aux_sym_4713 (U ⊓ V) = aux_sym_4713 U ⊓ aux_sym_4713 V := Submodule.ext fun _ => by
  simp only [aux_lem_33201, Submodule.mem_inf, forall_and]
theorem aux_eq_lem_4102 : aux_sym_13 (U ⊓ V) = aux_sym_13 U ⊓ aux_sym_13 V := Submodule.ext fun _ => by
  simp only [aux_lem_3956, Submodule.mem_inf, forall_and]
theorem aux_iff_lem_1676 {S : Set (aux_sym_5898 n)} : y ∈ aux_sym_4713 (sInf S) ↔ ∀ U ∈ S, y ∈ aux_sym_4713 U := by
  simp only [aux_lem_33201, Submodule.mem_sInf]
  exact ⟨fun h U a φ => h φ U a, fun h φ U a => h U a φ⟩
theorem aux_eq_lem_16176 (x x' : aux_sym_3583 n ℚ) : aux_sym_8218 (x + x') = aux_sym_8218 x + aux_sym_8218 x' := funext fun _ => Rat.cast_add _ _
theorem aux_eq_lem_6613 : aux_sym_4713 (U ⊔ V) = aux_sym_4713 U ⊔ aux_sym_4713 V := by
  refine le_antisymm (aux_lem_31391.2 fun x h => ?_) (sup_le (aux_sym_2070.2 le_sup_left) (aux_sym_2070.2 le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  exact aux_eq_lem_16176 a b ▸ Submodule.add_mem_sup (aux_sym_7515 ha) (aux_sym_7515 hb)
theorem eq_of_matrix_lem_481 (α : Matrix (Fin n') (Fin n) ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_4062 α *ᵥ aux_sym_8218 x = aux_sym_8218 (α *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm
theorem aux_eq_lem_15563 {m : ℕ} (α : Matrix (Fin m) (Fin n') ℚ) (β : Matrix (Fin n') (Fin n) ℚ) : aux_sym_4062 (α * β) = aux_sym_4062 α * aux_sym_4062 β :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_4667 : aux_sym_4062 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem eq_of_matrix_linear_map_lem_13 (φ : ℝ →ₗ[ℚ] ℚ) (α : Matrix (Fin n') (Fin n) ℚ) (y : aux_sym_3583 n ℝ) : φ ∘ (aux_sym_4062 α *ᵥ y) = α *ᵥ (φ ∘ y) :=
  funext fun i => by simp [aux_sym_4062, mulVec, dotProduct, ← Rat.smul_def]
theorem comap_iff_of_matrix_lem {α : Matrix (Fin n') (Fin n) ℚ} {U' : aux_sym_5898 n'} : y ∈ aux_sym_4713 (U'.comap α.mulVecLin) ↔ aux_sym_4062 α *ᵥ y ∈ aux_sym_4713 U' := by
  simp only [aux_lem_33201, eq_of_matrix_linear_map_lem_13, Submodule.mem_comap, mulVecLin_apply]
theorem aux_lem_7492 (α : Matrix (Fin n') (Fin n) ℚ) : aux_sym_4713 (U.map α.mulVecLin) = (aux_sym_4713 U).map (aux_sym_4062 α).mulVecLin := by
  simp only [aux_sym_4713, Submodule.map_span, Submodule.map_coe, Set.image_image, mulVecLin_apply, eq_of_matrix_lem_481]
theorem finrank_eq_lem_83 : finrank ℝ (aux_sym_4713 U) = finrank ℚ U := by
  have b := finBasis ℚ U
  have e : aux_sym_4713 U = Submodule.span ℝ (Set.range fun k => aux_sym_8218 (b k)) := le_antisymm (aux_lem_31391.2 fun x h =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun k => b.repr ⟨x, h⟩ k, funext fun i => by
      simpa [aux_sym_8218, -Basis.sum_repr] using congrArg (fun z : U => (z.1 i : ℝ)) (b.sum_repr ⟨x, h⟩)⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => aux_sym_7515 (b k).2))
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  exact ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2 (b.linearIndependent.map' U.subtype U.ker_subtype) :)

variable {L : MatrixSumStruct n}
theorem aux_eq_lem_11692 (x : aux_sym_3583 n ℚ) : ad L ℝ (aux_sym_8218 x) = aux_sym_4062 (ad L ℚ x) := Matrix.ext fun i j => by
  simp [ad, aux_sym_4062, aux_sym_8218, Matrix.sum_apply]
theorem aux_eq_lem_7051 (x x' : aux_sym_3583 n ℚ) : ad L ℝ (aux_sym_8218 x) *ᵥ aux_sym_8218 x' = aux_sym_8218 (ad L ℚ x *ᵥ x') := by
  rw [aux_eq_lem_11692, eq_of_matrix_lem_481]
theorem aux_eq_lem_3564 (φ : ℝ →ₗ[ℚ] ℚ) (y : aux_sym_3583 n ℝ) (x : aux_sym_3583 n ℚ) : φ ∘ (ad L ℝ y *ᵥ aux_sym_8218 x) = ad L ℚ (φ ∘ y) *ᵥ x := by
  rw [aux_eq_lem_10312 (φ ∘ y), ← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_11692, aux_eq_lem_10312 y]
  exact funext fun i => φ.map_neg _
theorem aux_sym_10238 {W : Submodule ℝ (aux_sym_3583 n ℝ)} (h : ∀ x ∈ U, ad L ℝ y *ᵥ aux_sym_8218 x ∈ W) : ∀ x ∈ aux_sym_4713 U, ad L ℝ y *ᵥ x ∈ W :=
  (aux_lem_31391 (W := W.comap (ad L ℝ y).mulVecLin)).2 h
theorem mem_of_submodule_lem_51 {W : Submodule ℝ (aux_sym_3583 n ℝ)} (h : ∀ x ∈ U, ∀ x' ∈ V, aux_sym_8218 (ad L ℚ x *ᵥ x') ∈ W) :
    ∀ x ∈ aux_sym_4713 U, ∀ x' ∈ aux_sym_4713 V, ad L ℝ x *ᵥ x' ∈ W := by
  refine fun x a => aux_sym_10238 fun x' b => ?_
  rw [aux_eq_lem_10312]
  refine neg_mem (aux_sym_10238 (fun z c => ?_) x a)
  rw [aux_eq_lem_10312, aux_eq_lem_7051]
  exact neg_mem (h z c x' b)

variable {D : AuxStruct54} {U V : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}
theorem aux_lem_13239 (h : D.Sub U) : Lie.Sub D.L (aux_sym_4713 U) := mem_of_submodule_lem_51 fun x a x' b => aux_sym_7515 (h x a x' b)
theorem aux_iff_lem_1823 {z : aux_sym_3583 D.n ℚ} : z ∈ D.aux_sym_5619 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  simp [AuxStruct54.aux_sym_5619]
theorem aux_iff_lem_1689 : y ∈ aux_sym_4713 (D.aux_sym_5619 U) ↔ ∀ x ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ y = 0 := by
  refine ⟨fun h x a => mem_of_submodule_lem_51 (W := ⊥) (fun x a z b => ?_) x a y h, fun h => aux_lem_33201.2 fun φ => aux_iff_lem_1823.2 fun x a => ?_⟩
  · rw [aux_iff_lem_1823.1 b x a]
    exact funext fun _ => Rat.cast_zero
  · rw [← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_11692, h _ (aux_sym_7515 a)]
    exact funext fun _ => φ.map_zero
theorem aux_lem_26039 {S : Set (aux_sym_5898 D.n)} (h : ∀ U ∈ S, D.Sub U) : D.Sub (sInf S) :=
  fun x a x' b => Submodule.mem_sInf.2 fun U c => h U c x (Submodule.mem_sInf.1 a U c) x' (Submodule.mem_sInf.1 b U c)
theorem aux_lem_32166 (h : y ∈ D.X) : D.aux_sym_7570 (D.aux_decl_364 y) y := ⟨h, aux_lem_26039 fun _ => And.left, aux_iff_lem_1676.2 fun _ => And.right⟩
theorem aux_lem_4423 (h : D.aux_sym_7570 U y) : D.aux_sym_5787 U y := ⟨h.1, h.2.1, fun _ a => aux_lem_13239 h.2.1 y h.2.2 _ (aux_sym_7515 a)⟩
theorem aux_lem_24833 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) : D.aux_sym_5787 (U ⊓ V) y :=
  ⟨h.1, fun x a z b => ⟨h.2.1 x a.1 z b.1, h'.2.1 x a.2 z b.2⟩, fun x a => aux_eq_lem_7561.ge ⟨h.2.2 x a.1, h'.2.2 x a.2⟩⟩
theorem aux_eq_lem_12914 (h : y ∈ D.X) (a : x ∈ D.pp y) : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x = -x := by
  obtain ⟨z, rfl⟩ := a
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', (connectedComponentIn_subset _ _ h).1, neg_mulVec]
theorem finrank_eq_lem_40 (h : D.aux_sym_5787 U y) : finrank ℝ ↥(aux_sym_4713 U ⊓ D.pp y) = 2 * D.aux_sym_5355 U y := by
  let J := (ad D.L ℝ y).mulVecLin.restrict (p := aux_sym_4713 U ⊓ D.pp y) (q := aux_sym_4713 U ⊓ D.pp y) fun x a =>
    ⟨aux_sym_10238 h.2.2 x a.1, x, rfl⟩
  have e : J * J = (-1 : ℝ) • 1 := LinearMap.ext fun x => Subtype.ext ((aux_eq_lem_12914 h.1 x.2.2).trans (neg_one_smul ℝ _).symm)
  have k := mul_self_nonneg (LinearMap.det J)
  rw [← map_mul, e, LinearMap.det_smul, map_one, mul_one] at k
  exact (Nat.two_mul_div_two_of_even (Nat.not_odd_iff_even.1 fun o => (k.trans_eq o.neg_one_pow).not_gt
    neg_one_lt_zero)).symm
theorem aux_sym_271 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (h : y ∈ D.X) (h' : x ∈ D.X) : ∃ b ∈ D.pp y, ∀ W, Lie.Sub D.L W →
    (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨aux_sym_5336, -, -, -, -, -, aux_sym_5555⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  obtain ⟨b, aux_sym_8407, rfl⟩ := aux_sym_5336.surjOn ((co D y h).1.ge h')
  exact ⟨b, (co D y h).2.1.le aux_sym_8407.1, (aux_sym_5555 b aux_sym_8407).2.2⟩

end aux_sym_6671.L
