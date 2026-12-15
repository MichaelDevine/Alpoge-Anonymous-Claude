module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsValMatrixLinearMemPart2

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
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem matrix_linear_eq_lem_11480 : R.toMatrixLinearNs2256.CoreArithmeticNs50 ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem matrix_linear_eq_lem_6012 (i j : ℤ) (w) : R.matrixLinearDef_738 i (R.matrixLinearDef_738 j w) = if i = j then R.matrixLinearDef_738 j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.matrix_linear_eq_zero_lem_1342 i j h, LinearMap.baseChange_zero]; rfl

theorem matrix_linear_eq_lem_10654 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.matrixLinearDef_738 i w = w) :
    (R.ϱ (detDef_24 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.matrixLinearDef_738 i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.matrix_linear_eq_lem_6012, h]
  simp only [R.prop_fld_1618, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem matrix_linear_mem_of_submodule_lem_158 {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z a)) {g}
    (hg : IsMatrixLinearMemPred32 (c : OnePoint K) g) {w} (hw : w ∈ MatrixLinearNs596 c z) : (R.ϱ g).1 w ∈ MatrixLinearNs596 c z :=
  matrix_linear_mem_of_submodule_lem_214 (R.ϱ g).1 (MatrixLinearNs596 c z) (fun a _ hr _ hx => submodule_mem_lem_44 a
    (R.prop_fld_1094 _ g hg _ (hz a) _ (matrix_linear_mem_of_submodule_lem_130 hr hx))) hw

theorem matrix_linear_mem_of_submodule_lem_92 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ MatrixLinearNs596 c z) :
    (R.ϱ (IsAbelianHeightsLePred24 κ * detDef_24 (matrixLinearDef_558 c n))).1 w ∈ MatrixLinearNs596 c z' := by
  refine matrix_linear_mem_of_submodule_lem_214 _ (MatrixLinearNs596 c z') (fun a r hr x hx => ?_) hw
  simp only [R.matrix_linear_eq_lem_8272, R.prop_fld_1618, R.prop_fld_1020, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : threeSiteGhzOrWittVar c ^ (-a) * (matrixLinearDef_558 c n : RatFunc K) ^ (-2 * i - 1) = threeSiteGhzOrWittVar c ^ (-(a + n * (2 * i + 1))) := by
    rw [matrixLinearDef_558, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (core_arithmetic_ne_zero_lem_172 c)]
    congr 1; ring
  rw [e]
  exact matrix_linear_mem_lem_784 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem matrix_linear_prop_lem_498 (hg : CoreArithmeticNs3616 b κ n G g) (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : CoreArithmeticStepNs2 b z c w) (hi : R.matrixLinearDef_738 i w = w) : CoreArithmeticStepNs2 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.matrix_linear_eq_lem_8272]
    exact matrix_linear_mem_of_submodule_lem_92 (hz v) (matrix_linear_mem_of_submodule_lem_158 (hs v) hr (hw.node v))
  off s hb := R.prop_fld_1094 _ g (hg.off s hb) ⊤ R.matrix_linear_eq_lem_11480 _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (matrixLinearDef_1072 K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [matrixLinearDef_1072, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.prop_fld_1094 _ r hr ⊤ R.matrix_linear_eq_lem_11480 _ hw.infty
    rw [map_smul] at this
    rwa [e, R.matrix_linear_eq_lem_8272, R.matrix_linear_eq_lem_10654 _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def IsSubmoduleAbsExistsPred54 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, CoreArithmeticStepNs2 b z (c - G * (2 * i + 1)) w ∧ R.matrixLinearDef_738 i w = w}

theorem matrix_linear_mem_lem_2264 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.matrixLinearDef_738 i w ∈ R.IsSubmoduleAbsExistsPred54 b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.IsSubmoduleAbsExistsPred54 b z G (c + G * (2 * i + 1))).comap (R.matrixLinearDef_738 i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : CoreArithmeticStepNs2 b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, IsSubmoduleAbsExistsPred54]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.matrix_linear_eq_lem_6012]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.injDef _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem matrix_linear_mem_lem_1128 (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.IsSubmoduleAbsExistsPred54 b z G c) : (R.ϱ (detDef_24 t * detDef_8 β)).1 w ∈ R.IsSubmoduleAbsExistsPred54 b z G c := by
  have key : R.IsSubmoduleAbsExistsPred54 b z G c ≤ (R.IsSubmoduleAbsExistsPred54 b z G c).comap (R.ϱ (detDef_24 t * detDef_8 β)).1 := by
    conv_lhs => rw [IsSubmoduleAbsExistsPred54]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.matrix_linear_eq_lem_8272, R.sum_mem_fld_4]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.matrixLinearDef_738 (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.prop_fld_990 i l)
      have h_eq_hyp_1642 : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, h_eq_hyp_1642] using this
    rw [R.matrix_linear_eq_lem_10654 t hc, IsSubmoduleAbsExistsPred54]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.injDef _ fun v a x hx =>
      (hs v a l).2 x hx).norm_sum_le_lem ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem matrix_linear_mem_lem_1148 (hg : CoreArithmeticNs3616 b κ n G g) (hs : ∀ v a, R.toMatrixLinearNs2256.CoreArithmeticNs50 (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (detDef_24 t * detDef_8 β))).1 (R.matrixLinearDef_738 i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.IsSubmoduleAbsExistsPred54 b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [IsSubmoduleAbsExistsPred54, Submodule.span_le]
    rintro u ⟨j, hu, h_val_hyp_190⟩
    have := matrix_linear_prop_lem_498 hg hs hz hu h_val_hyp_190
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.matrix_linear_eq_lem_8272]
  exact key (matrix_linear_mem_lem_1128 hs t β (matrix_linear_mem_lem_2264 hπ i hw))
end CoreArithmeticNs42

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
