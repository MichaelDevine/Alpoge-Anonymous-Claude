module

public import Proofs.Polynomial.PolyMatrixDetIff3
public import Proofs.Measure.MeasureIntegrableIntegralLe20
public import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M)

theorem aux_lem_20923 (y : M.F) : aux_sym_5591 c.z c.z' (c.aux_sym_10573.aux_sym_4638 y) := (c.aux_sym_2786.aux_sym_6701 _).1 fun _ => c.aux_lem_19189 _

theorem aux_lem_14393 (y : M.F) : aux_sym_6440.AuxNs5301 c.z c.z' (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') :=
  (c.aux_sym_2786.aux_sym_6701 _).2 (aux_sym_5591.box c.aux_sym_2786 (aux_lem_20923 c y) (aux_lem_7677 (swap c).aux_sym_2786).symm)

theorem aux_lem_12947 {y : M.F} {S : ℕ} (hy : AuxNs2652 y S) : AuxNs2652 (c.aux_sym_10573.aux_sym_4638 y) S :=
  ⟨fun a => congrArg (c.aux_decl_958 Unit) (hy.1 a), (congrArg (c.aux_decl_958 Unit) hy.2.1).trans (c.aux_eq_lem_10261 _),
    (congrArg (c.aux_decl_958 Unit) hy.2.2).trans (c.aux_eq_lem_1035 _)⟩

private theorem aux_le_lem_5418 {U : M.Sub Unit} (hU : aux_sym_6440.AuxNs6352 c.z c.z' U) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_124 𝔟 g c ⊓ U) ≤ aux_sym_3844.aux_sym_6360 (M := M) (𝔟.auxDef_6872 g c ⊓ U) := by
  rw [← (swap c).aux_eq_lem_15836, eq_of_matrix_lem_95]
  refine aux_sym_3844.aux_le_lem_1915 (le_inf ((swap c).aux_mono_lem_64 _ inf_le_left) ?_)
  exact ((swap c).aux_mono_lem_64 _ inf_le_right).trans ((swap c).aux_eq_lem_15472 (aux_iff_lem_555.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem aux_eq_lem_11421 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + 1)) = 𝔟.aux_sym_332 := by
  rw [← aux_eq_lem_6577 𝔟 hg c, ← aux_lem_19918 𝔟 hg h₀ h₁, aux_lem_2339 (aux_le_lem_6196 _ _), aux_decl_349, inf_assoc,
    inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 _) _ _), aux_decl_349]

private theorem aux_eq_lem_1592 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + D)) = D * 𝔟.aux_sym_332 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := aux_eq_lem_11421 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem aux_le_lem_6007 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n N) -
        aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ≤
      aux_sym_3844.aux_sym_6360 (M := M) (𝔟.auxDef_6872 g c ⊓ aux_sym_212 (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') (L - N)) := by
  have aux_sym_2433 := aux_lem_2339 (S := aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 _) _ _)] at aux_sym_2433
  rw [← aux_sym_2433]
  refine (aux_sym_3844.aux_le_lem_1915 (le_inf ?_ ?_)).trans (aux_le_lem_5418 𝔟 c (aux_lem_14393 c y _))
  · exact (aux_lem_29006 (inf_le_inf_right _ inf_le_left)).trans (aux_lem_19918 𝔟 hg h₀ h₁).le
  · refine aux_le_lem_9455 fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_1583 inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := aux_sym_6440.aux_le_lem_6193 (c.aux_sym_10573.aux_sym_4638 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact aux_lem_11169 box (aux_iff_lem_830.2 ⟨aux_mem_lem_2755 (aux_lem_5941.1 hx.1.2 i) (aux_lem_5941.1 hx.2 i), aux_mem_lem_2584 c _ _⟩)

omit hg in
private theorem aux_le_lem_3005 {y y' : M.F} {S S' : ℕ} (hy : AuxNs2652 y S) (hy' : AuxNs2652 y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : aux_sym_3054 (aux_sym_212 y) n N ≤ aux_sym_3054 (aux_sym_212 y') n N' := aux_le_lem_7601 fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [aux_eq_lem_14655 hy hi]; exact bot_le
  · rw [aux_eq_lem_2535 hy' (by omega)]; exact le_top

theorem aux_le_lem_1880 {y : M.F} {S : ℕ} (hy : AuxNs2652 y S) :
    𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g (2 * L) L ⊓ aux_sym_3054 (aux_sym_212 c.z) (2 * L) (L - D + i))
  have first : F 0 = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 y) g (2 * L) L) :=
    congrArg aux_sym_3844.aux_sym_6360 (inf_eq_left.2 ((aux_le_lem_6196 _ _).trans (aux_le_lem_3005 hy c.int (by omega))))
  have last : F (2 * D) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, aux_decl_349]
    rw [inf_assoc, inf_eq_right.2 (aux_le_lem_3005 c.int hy (by omega))]
  have aux_sym_5493 : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      aux_sym_3844.aux_sym_6360 (M := M) (𝔟.auxDef_6872 g c ⊓ (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [aux_eq_lem_10181 _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact aux_le_lem_6007 hg 𝔟 c y (by omega) (by omega)
  have steps := aux_eq_lem_1592 hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := AuxNs2652.aux_eq_lem_11018 (hD ▸ (aux_lem_12947 c hy).box c.aux_sym_3811) (𝔟.auxDef_6872 g c)
  rw [aux_eq_lem_5322 hg] at total
  rw [𝔟.aux_eq_lem_10030 hg (hy.mono (R' := L) (by omega)), 𝔟.aux_eq_lem_10030 hg (c.int.mono (R' := L) (by omega)),
    AuxNs4727.matrixDef_241, AuxNs4727.matrixDef_241, aux_eq_lem_6900, aux_eq_lem_6900]
  simp only [aux_decl_349] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem dist_le_lem_165 (y y' : M.F) : 𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g y' ≤ √𝔟.aux_sym_332 * dist y y' := by
  have hr : 0 ≤ 𝔟.aux_sym_332 := aux_eq_lem_6577 𝔟 hg ⟨0, 0, 0, aux_sym_4274 0, AuxNs2652.aux_sym_256⟩ ▸ aux_sym_3844.aux_le_lem_9167 _
  refine le_of_tendsto ((𝔟.tendsto_nhds_lem_195 hg y).sub (𝔟.tendsto_nhds_lem_195 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : aux_sym_2804 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) * dist (auxDef_6773 y q) (auxDef_6773 y' q) = √𝔟.aux_sym_332 * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (aux_sym_6881 _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, aux_sym_6440.aux_eq_lem_10643, aux_sym_3844.aux_eq_lem_4150, 𝔟.aux_eq_lem_8157 hg, dist_eq_lem_10, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, aux_sym_876, aux_sym_876 (auxDef_6773 y' q)]
  exact dist_le_lem_5 _ _ _

private theorem continuous_lem_132 : Continuous (𝔟.aux_sym_281 g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.aux_sym_332 fun y y' => sub_le_iff_le_add'.1 (dist_le_lem_165 hg 𝔟 y y')).continuous

private theorem measure_lem_22 (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.aux_sym_281 g ((x.aux_sym_366 θ).aux_decl_82 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.aux_le_lem_20 hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem aux_lem_27904 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs2652 (((y.aux_decl_133 A).aux_sym_366 θ).aux_decl_82 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.aux_decl_133 A).aux_sym_366 θ).aux_decl_82 1 0 one_pos).step m = (y.aux_decl_133 A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, aux_sym_6440.aux_sym_7525, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, aux_sym_6440.aux_sym_7525, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem aux_lem_1563 (y : M.F) : aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') =
    (AuxNs4727.const (𝔟.auxDef_6872 g c)).aux_sym_281 g (c.aux_sym_10573.aux_sym_4638 y) + aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) c.z' := by
  rw [AuxNs4727.aux_eq_lem_1293 hg]
  exact aux_sym_5591.aux_lem_27896 (swap c).aux_sym_2786 (aux_lem_20923 c y).symm (aux_sym_5591.symm (aux_lem_4314 𝔟 g c))

private theorem aux_le_lem_1235 (y : M.F) (A : ℕ) :
    𝔟.aux_sym_281 g (y.aux_decl_133 A) - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 (y.aux_decl_133 A) ⊞₂ c.z') := by
  have int := measure_lem_22 hg (AuxNs4727.const (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 (y.aux_decl_133 A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (measure_lem_22 hg 𝔟 (y.aux_decl_133 A))
    (int.add (intervalIntegrable_const (c := aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) c.z' + 𝔟.aux_sym_281 g c.z))) fun θ hθ => by
      have := aux_le_lem_1880 hg 𝔟 c (aux_lem_27904 y A hθ)
      rw [aux_lem_1563 hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← AuxNs4727.integral_eq_lem_69 hg,
    ← AuxNs4727.integral_eq_lem_69 hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [aux_lem_1563 hg]
  linarith

theorem aux_le_lem_9143 (y : M.F) :
    𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.aux_decl_133 A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using aux_sym_6440.tendsto_nhds_lem_263 y)
  have aux_sym_8744 : Continuous c.aux_sym_10573.aux_sym_4638 :=
    (aux_sym_6440.aux_lem_22837 _ (c.aux_sym_10573.aux_sym_6370 Unit) (c.aux_sym_10573.aux_sym_6579 Unit)).continuous
  have right : Continuous fun y => aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') :=
    continuous_lem_125.comp (continuous_const.prodMk (continuous_lem_69.comp (aux_sym_8744.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_lem_132 hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (aux_le_lem_1235 hg 𝔟 c y)

end aux_sym_10033.AuxNs1315
end aux_sym_4249
