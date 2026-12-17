module
public import Proofs.Polynomial.PolyMatrixDetIff9
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M)

theorem aux_lem_20923 (y : M.F) : aux_sym_5591 c.z c.z' (c.aux_sym_10573.aux_sym_4638 y) :=
  c.aux_sym_2786.aux_iff_lem_232.1 fun a => by rw [aux_sym_3844.AuxStruct334.aux_sym_1662]; exact c.aux_lem_19189 _

theorem aux_lem_14393 (y : M.F) : aux_sym_6440.AuxNs5301 c.z c.z' (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') :=
  c.aux_sym_2786.aux_lem_29127 (c.aux_sym_2786.aux_iff_lem_232.2 (aux_lem_20923 c y)) c.aux_sym_2786.aux_lem_6816

theorem aux_lem_12947 {y : M.F} {S : ℕ} (hy : AuxNs2652 y S) : AuxNs2652 (c.aux_sym_10573.aux_sym_4638 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [aux_sym_3844.AuxStruct334.aux_sym_1662]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.aux_sym_10573.aux_sym_6579 Unit
  · rw [hy.2.2]; exact c.aux_eq_lem_1035 Unit

variable {n : ℕ} {N L : ℤ}

private theorem aux_le_lem_5418 {U : M.Sub Unit} (hU : aux_sym_6440.AuxNs6352 c.z c.z' U) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_124 𝔟 g c ⊓ U) ≤ aux_sym_3844.aux_sym_6360 (M := M) (𝔟.auxDef_6872 g c ⊓ U) := by
  rw [← (swap c).aux_eq_lem_15836 Unit, eq_of_matrix_lem_95]
  refine aux_sym_3844.aux_le_lem_1915 (le_inf ((swap c).aux_mono_lem_64 Unit inf_le_left) ?_)
  exact ((swap c).aux_mono_lem_64 Unit inf_le_right).trans ((swap c).aux_eq_lem_15472 (aux_iff_lem_555.2 hU)).le

omit hg in
private theorem aux_le_lem_3005 {y y' : M.F} {S S' : ℕ} (hy : AuxNs2652 y S) (hy' : AuxNs2652 y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : aux_sym_3054 (aux_sym_212 y) n N ≤ aux_sym_3054 (aux_sym_212 y') n N' :=
  aux_le_lem_7601 fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [aux_eq_lem_2535 hy' h']; exact le_top
    · rw [aux_eq_lem_14655 hy (by omega)]; exact bot_le

include hg

private theorem aux_eq_lem_11421 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + 1)) = 𝔟.aux_sym_332 := by
  have e : aux_decl_349 𝔟 (aux_sym_212 c.z) g n N ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1) = aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + 1) := by
    rw [aux_decl_349, aux_decl_349, inf_assoc, inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 _) n N)]
  rw [← e, ← aux_lem_2339 (aux_le_lem_6196 𝔟 _), aux_lem_19918 𝔟 hg h₀ h₁, aux_eq_lem_6577 𝔟 hg]

private theorem aux_eq_lem_1592 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n N) - aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g n (N + D)) = D * 𝔟.aux_sym_332 := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [aux_eq_lem_11421 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem aux_le_lem_6007 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n N) -
        aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) ≤
      aux_sym_3844.aux_sym_6360 (M := M) (𝔟.auxDef_6872 g c ⊓ aux_sym_212 (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') (L - N)) := by
  have hY : aux_decl_349 𝔟 (aux_sym_212 y) g n L ⊓ aux_sym_3054 (aux_sym_212 c.z) n N ≤ aux_sym_3054 (aux_sym_212 c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (aux_le_lem_3619 (aux_lem_13597 _) n N), ← inf_assoc, ← aux_lem_2339 hY]
  refine (aux_sym_3844.aux_le_lem_1915 (le_inf ?_ ?_)).trans (aux_le_lem_5418 𝔟 c (aux_lem_14393 c y _))
  · rw [← aux_lem_19918 𝔟 hg h₀ h₁]
    exact aux_lem_29006 (inf_le_inf_right _ inf_le_left)
  · refine AuxStruct26.Sub.aux_le_lem_9455 fun v aux_sym_6589 => ?_
    obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_1583 hY).1 aux_sym_6589
    have hy := aux_lem_5941.1 ((inf_le_left.trans (aux_le_lem_6196 𝔟 (aux_sym_212 y))) hx)
    have hz := aux_lem_5941.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := aux_sym_6440.aux_le_lem_6193 (c.aux_sym_10573.aux_sym_4638 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact AuxStruct26.Sub.aux_lem_11169 h ⟨aux_mem_lem_2755 (hy i) (hz i), aux_mem_lem_2584 c _ _⟩

theorem aux_le_lem_1880 {y : M.F} {S : ℕ} (hy : AuxNs2652 y S) :
    𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.auxDef_6872 g c
  set w := c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z'
  have hw : AuxNs2652 w D := ((aux_lem_12947 c hy).box c.aux_sym_3811).mono (by omega)
  have aux_sym_9200 : ∀ {x : M.F} {P : ℕ}, AuxNs2652 x P → P ≤ T →
      𝔟.aux_sym_281 g x = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 x) g (2 * T) T) - T * 𝔟.aux_sym_332 := fun hx hP => by
    rw [AuxNs4727.aux_eq_lem_10030 hg 𝔟 (hx.mono hP), AuxNs4727.matrixDef_241, aux_eq_lem_6900]; rfl
  rw [aux_sym_9200 hy (by omega), aux_sym_9200 c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    aux_sym_3844.aux_sym_6360 (M := M) (aux_decl_349 𝔟 (aux_sym_212 y) g (2 * T) T ⊓ aux_sym_3054 (aux_sym_212 c.z) (2 * T) ((T : ℤ) - D + k))
  have aux_sym_1305 : f 0 = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((aux_le_lem_6196 𝔟 (aux_sym_212 y)).trans
      (aux_le_lem_3005 hy c.int (N := T) (N' := T - D) (by omega)))]
  have aux_sym_9992 : f (2 * D) = aux_sym_3844.aux_sym_6360 (aux_decl_349 𝔟 (aux_sym_212 c.z) g (2 * T) (T + D)) := by
    simp only [f, aux_decl_349]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (aux_le_lem_3005 c.int hy (by omega))]
  have aux_sym_8131 : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ aux_sym_3844.aux_sym_6360 (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := aux_le_lem_6007 hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [aux_sym_212, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum aux_sym_8131
  have h_step_55448 := hw.aux_eq_lem_11018 φ
  rw [Finset.sum_range_sub', aux_sym_1305, aux_sym_9992] at sum
  rw [aux_eq_lem_5322 hg] at h_step_55448
  linarith [aux_eq_lem_1592 hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem dist_le_lem_165 (y y' : M.F) : 𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g y' ≤ √𝔟.aux_sym_332 * dist y y' := by
  refine le_of_tendsto ((AuxNs4727.tendsto_nhds_lem_195 hg 𝔟 y).sub (AuxNs4727.tendsto_nhds_lem_195 hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : aux_sym_2804 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) = √(q * 𝔟.aux_sym_332) := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_sym_6440.aux_eq_lem_10643, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_eq_lem_8157 𝔟 hg]
  have hb : dist (auxDef_6773 y q) (auxDef_6773 y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, dist_eq_lem_10, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := dist_le_lem_5 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_3864 g q)) (auxDef_6773 y q) (auxDef_6773 y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, aux_sym_876, aux_sym_876 (aux_sym_6440.aux_sym_294 _) (auxDef_6773 y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem aux_mono_lem_110 (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.aux_sym_281 g ((x.aux_sym_366 θ).aux_decl_82 1 0 one_pos) :=
  fun θ θ' h => AuxNs4727.aux_le_lem_20 hg 𝔟 fun a => by
    simp only [aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_3903]
    exact x.anti (by linarith)

omit hg in
private theorem aux_lem_3205 (x : M.F) (θ : ℝ) :
    c.aux_sym_10573.aux_sym_4638 ((x.aux_sym_366 θ).aux_decl_82 1 0 one_pos) =
      ((c.aux_sym_10573.aux_sym_4638 x).aux_sym_366 θ).aux_decl_82 1 0 one_pos := by
  ext a
  simp only [aux_sym_3844.AuxStruct334.aux_sym_1662, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_3903]

omit hg in
private theorem aux_lem_27904 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs2652 (((y.aux_decl_133 A).aux_sym_366 θ).aux_decl_82 1 0 one_pos) (A + 1) := by
  have hA := aux_sym_6440.of_nnreal_lem_371 y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_3903]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem aux_lem_1563 (y : M.F) : aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') =
    (AuxNs4727.const (𝔟.auxDef_6872 g c)).aux_sym_281 g (c.aux_sym_10573.aux_sym_4638 y) + aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) c.z' := by
  rw [AuxNs4727.aux_eq_lem_1293 hg]
  exact aux_sym_5591.aux_lem_27896 c.aux_sym_2786.symm (aux_lem_20923 c y).symm (aux_lem_4314 𝔟 g c).symm

private theorem aux_le_lem_1235 (y : M.F) (A : ℕ) :
    𝔟.aux_sym_281 g (y.aux_decl_133 A) - 𝔟.aux_sym_281 g c.z ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 (y.aux_decl_133 A) ⊞₂ c.z') := by
  have i₁ := (aux_mono_lem_110 hg 𝔟 (y.aux_decl_133 A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (aux_mono_lem_110 hg (AuxNs4727.const (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 (y.aux_decl_133 A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) c.z'))) fun θ hθ => by
      rw [← aux_lem_3205, ← aux_lem_1563 hg 𝔟 c]
      exact aux_le_lem_1880 hg 𝔟 c (aux_lem_27904 y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← AuxNs4727.integral_eq_lem_69 hg,
    ← AuxNs4727.integral_eq_lem_69 hg] at h
  rw [aux_lem_1563 hg 𝔟 c]
  simpa using h

theorem aux_le_lem_9143 (y : M.F) :
    𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') := by
  set φ := 𝔟.auxDef_6872 g c
  set k := √𝔟.aux_sym_332 + aux_sym_2804 (aux_sym_6440.aux_sym_294 φ)
  have bound : ∀ A : ℕ, 𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z - aux_sym_6129 (aux_sym_6440.aux_sym_294 φ) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') ≤
      k * dist y (y.aux_decl_133 A) := fun A => by
    have h₁ := dist_le_lem_165 hg 𝔟 y (y.aux_decl_133 A)
    have h₂ := aux_le_lem_1235 hg 𝔟 c y A
    rw [aux_lem_1563 hg 𝔟 c, AuxNs4727.aux_eq_lem_1293 hg] at h₂ ⊢
    have h₃ := dist_le_lem_5 (aux_sym_6440.aux_sym_294 φ) (c.aux_sym_10573.aux_sym_4638 (y.aux_decl_133 A)) (c.aux_sym_10573.aux_sym_4638 y)
    have h₄ := c.aux_sym_10573.aux_lem_6366.dist_le_mul (y.aux_decl_133 A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.aux_decl_133 A)] at h₄
    nlinarith [aux_sym_6881 (aux_sym_6440.aux_sym_294 φ)]
  have lim := (aux_sym_6440.tendsto_nhds_lem_263 y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end aux_sym_10033.AuxNs1315
end aux_sym_4249
