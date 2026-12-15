module

public import Proofs.MatrixLinear.CoreArithmeticEntriesNsValMatrixLinearMem

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def IsMatrixLinearMemPred32 (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ CoreArithmeticNs16 s
abbrev IsAbelianHeightsLePred24 (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def matrixLinearDef_558 (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (threeSiteGhzOrWittVar c ^ n) (pow_ne_zero n (core_arithmetic_ne_zero_lem_172 c))
def matrixLinearDef_1072 (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure CoreArithmeticNs3616 {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, IsMatrixLinearMemPred32 (b v : OnePoint K) r ∧ g = IsAbelianHeightsLePred24 (κ v) * detDef_24 (matrixLinearDef_558 (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → IsMatrixLinearMemPred32 (s : OnePoint K) g
  infty : ∃ r, IsMatrixLinearMemPred32 OnePoint.infty r ∧ g = r * detDef_24 (matrixLinearDef_1072 K G)

structure CoreArithmeticNs42 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends MatrixLinearNs2256 K W m where
  idem : ∀ i, π i * π i = π i
  matrix_linear_eq_zero_lem_1342 : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  prop_fld_990 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  prop_fld_1020 : ∀ g, (ϱ (IsAbelianHeightsLePred24 g)).1 = (ρ g).1.baseChange (RatFunc K)
  sum_mem_fld_4 : ∀ β, (ϱ (detDef_8 β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  prop_fld_1618 : ∀ t : (RatFunc K)ˣ, (ϱ (detDef_24 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  prop_fld_1094 : ∀ s g, IsMatrixLinearMemPred32 s g → ∀ S, toMatrixLinearNs2256.CoreArithmeticNs50 S → ∀ w ∈ cont_eventually_lem_24 s S, (ϱ g).1 w ∈ cont_eventually_lem_24 s S
  prop_fld_980 : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, IsSubmoduleNeZeroPred4 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, MatrixLinearNs1646 c w x → MatrixLinearNs1646 c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace CoreArithmeticNs42
variable (R : CoreArithmeticNs42 K W m)
abbrev matrixLinearDef_738 (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem matrix_linear_eq_lem_8272 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem matrix_linear_eq_lem_11480 : R.toMatrixLinearNs2256.CoreArithmeticNs50 ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem matrix_linear_eq_lem_6012 (i j : ℤ) (w) : R.matrixLinearDef_738 i (R.matrixLinearDef_738 j w) = if i = j then R.matrixLinearDef_738 j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.matrix_linear_eq_zero_lem_1342 i j h]

theorem matrix_linear_eq_lem_10654 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.matrixLinearDef_738 i w = w) :
    (R.ϱ (detDef_24 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.prop_fld_1618, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.matrix_linear_eq_lem_6012, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, matrixLinearDef_738, R.out i hi]; simp
    simp

variable {R}
theorem matrix_linear_mem_of_submodule_lem_158 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z a)) {g}
    (hg : IsMatrixLinearMemPred32 (c : OnePoint K) g) {w} (hw : w ∈ MatrixLinearNs596 c z) : (R.ϱ g).1 w ∈ MatrixLinearNs596 c z :=
  matrix_linear_mem_of_submodule_lem_214 _ _ (fun a _ hr _ hx => submodule_mem_lem_44 a (R.prop_fld_1094 _ g hg _ (hz a) _ (matrix_linear_mem_of_submodule_lem_130 hr hx))) hw

theorem matrix_linear_mem_of_submodule_lem_92 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ MatrixLinearNs596 c z) :
    (R.ϱ (IsAbelianHeightsLePred24 κ * detDef_24 (matrixLinearDef_558 c n))).1 w ∈ MatrixLinearNs596 c z' := by
  refine matrix_linear_mem_of_submodule_lem_214 _ _ (fun a r hr x hx => ?_) hw
  rw [R.matrix_linear_eq_lem_8272, R.prop_fld_1618, R.prop_fld_1020, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : threeSiteGhzOrWittVar c ^ (-a) * ((matrixLinearDef_558 c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      threeSiteGhzOrWittVar c ^ (-(a + n * (2 * i + 1))) := by
    rw [matrixLinearDef_558, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (core_arithmetic_ne_zero_lem_172 c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact matrix_linear_mem_lem_784 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem matrix_linear_prop_lem_498 (hg : CoreArithmeticNs3616 b κ n G g) (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : CoreArithmeticStepNs2 b z c w) (hi : R.matrixLinearDef_738 i w = w) : CoreArithmeticStepNs2 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.prop_fld_1094 _ g (hg.off s h) _ R.matrix_linear_eq_lem_11480 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.matrix_linear_eq_lem_8272]
    exact matrix_linear_mem_of_submodule_lem_92 (hz v) (matrix_linear_mem_of_submodule_lem_158 (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((matrixLinearDef_1072 K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [matrixLinearDef_1072, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.matrix_linear_eq_lem_8272, R.matrix_linear_eq_lem_10654 _ hi, ← map_smul, smul_smul, e]
    exact R.prop_fld_1094 _ r hr _ R.matrix_linear_eq_lem_11480 _ hw.infty

variable (R b z) in
def IsSubmoduleAbsExistsPred54 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, CoreArithmeticStepNs2 b z (c - G * (2 * i + 1)) w ∧ R.matrixLinearDef_738 i w = w}

theorem matrix_linear_mem_lem_2264 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.matrixLinearDef_738 i w ∈ R.IsSubmoduleAbsExistsPred54 b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.IsSubmoduleAbsExistsPred54 b z G _).comap (R.matrixLinearDef_738 i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.matrix_linear_eq_lem_6012, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact CoreArithmeticStepNs2.injDef hw _ fun v a => hπ v a i

theorem matrix_linear_mem_lem_1128 (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.IsSubmoduleAbsExistsPred54 b z G c) : (R.ϱ (detDef_24 t * detDef_8 β)).1 w ∈ R.IsSubmoduleAbsExistsPred54 b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.IsSubmoduleAbsExistsPred54 b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.IsSubmoduleAbsExistsPred54 b z G c := by
    refine (Submodule.span_le (p := (R.IsSubmoduleAbsExistsPred54 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.injDef _ fun v a => (hs v a l).2).norm_sum_le_lem ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.prop_fld_990, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.IsSubmoduleAbsExistsPred54 b z G c, (R.ϱ (detDef_24 t)).1 w ∈ R.IsSubmoduleAbsExistsPred54 b z G c := by
    refine (Submodule.span_le (p := (R.IsSubmoduleAbsExistsPred54 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.matrix_linear_eq_lem_10654 t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.matrix_linear_eq_lem_8272, R.sum_mem_fld_4, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem matrix_linear_mem_lem_1148 (hg : CoreArithmeticNs3616 b κ n G g) (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (detDef_24 t * detDef_8 β))).1 (R.matrixLinearDef_738 i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.matrix_linear_eq_lem_8272]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (matrix_linear_mem_lem_1128 hs t β (matrix_linear_mem_lem_2264 (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := matrix_linear_prop_lem_498 hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end CoreArithmeticNs42

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
