import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

open MatrixLinearNs696

namespace MatrixLinearNs1352

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem matrix_linear_eq_lem_2028 (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem matrix_linear_eq_lem_1960 (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  matrix_linear_eq_lem_2028 f g u

theorem matrix_linear_eq_lem_3344 (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem matrix_linear_eq_lem_12276 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (sumDef_32 e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold sumDef_32
  rw [matrix_linear_eq_lem_2028, matrix_linear_eq_lem_2028]

theorem matrix_linear_eq_lem_844 (x x' : S →L[ℂ] S) (h : MatrixLinearNs42 (matrix_linear_eq_lem_166 x) (matrix_linear_eq_lem_166 x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : MatrixLinearNs696 S} {P₀ : MatrixLinearNs696 S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem matrix_linear_eq_lem_3584 (hI : P.MatrixLinearStruct14 P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [MatrixLinearNs696.Q] using hI.Q a b

theorem matrix_linear_prop_lem_1214 (hI : P.MatrixLinearStruct14 P₀ e e') : P₀.MatrixLinearStruct14 P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem matrix_linear_prop_lem_1730 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : MatrixLinearNs2860 X u a) : MatrixLinearNs2860 X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem matrix_linear_eq_lem_1336 {X : Module.End ℂ S} {u a : Completion S} (hl : MatrixLinearNs2860 X u a) : MatrixLinearNs2860 X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem matrix_linear_eq_zero_lem_900 {X : Module.End ℂ S} {u a w : Completion S} (hl : MatrixLinearNs2860 X u a) (hw : ConvexMeasureNs724 X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem matrix_linear_eq_lem_3064 (hd : P.d = P.derivDef_8 + P.IsPolynomialRingsExistsPred102) {u : Completion S} (h : P.IsTendstoExistsPred u) : MatrixLinearNs2860 P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.derivDef_8 (by simp)).add (h2 P.IsPolynomialRingsExistsPred102 (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem matrix_linear_eq_lem_4072 (hσ : MatrixLinearNs42 (matrix_linear_eq_lem_166 P.σ) (matrix_linear_eq_lem_166 P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [MatrixLinearNs696.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← matrix_linear_eq_lem_844 _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def IsMatrixSumEqPred2 {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem matrix_linear_eq_lem_14124 (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem matrix_linear_eq_lem_9706 (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (IsMatrixSumEqPred2 b β)) = matrixDef_164 b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem sum_eq_lem_740 (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪IsMatrixSumEqPred2 b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold IsMatrixSumEqPred2
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem supp_sum_mem_lem_38 (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * matrixLinearDef_1188 b x * B) i j = ⟪IsMatrixSumEqPred2 b fun l => A l i, x.completion (IsMatrixSumEqPred2 b fun l => B l j)⟫_ℂ := by
  rw [sum_eq_lem_740, matrix_linear_eq_lem_9706, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure CoreArithmeticNs3170 (P : MatrixLinearNs696 S) (b : Fin r → Completion S) : Prop where
  polynomialRingsDef_692 : MatrixLinearNs42 (matrix_linear_eq_lem_166 P.σ) (matrix_linear_eq_lem_166 P.σ)
  sq : P.σ * P.σ = 1
  fr : P.IsFrame b
  solve : ∀ a ∈ P.ConvexMeasureNs1628ᗮ, ConvexMeasureNs724 P.d' a → ∃ u, MatrixLinearNs2860 P.d u a
  mvpoly_poly_supp_eq_zero_lem_18 : ∀ u, co b u = 0 → u ∈ P.ConvexMeasureNs1628ᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem IsMatrixLinearPropPred (hK : IsMatrixLinearMemPred6) (hSo : IsMatrixLinearExistsPred76) (hM : IsFinrankMemPred4) (hP : P.IsMatrixLinearExistsPred410) (hb : P.IsFrame b) : CoreArithmeticNs3170 P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, h_dvd_hyp_98, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (h_dvd_hyp_98 u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem CoreArithmeticNs3170.matrix_linear_iff_lem_974 (G : CoreArithmeticNs3170 P b) (u : Completion S) : ConvexMeasureNs724 P.d' u ↔ ConvexMeasureNs724 P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [matrix_linear_eq_lem_4072 G.polynomialRingsDef_692, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [matrix_linear_eq_lem_4072 G.polynomialRingsDef_692, h (P.σ s), neg_zero]

theorem CoreArithmeticNs3170.submodule_mem_lem_354 (G : CoreArithmeticNs3170 P b) (i : Fin r) : b i ∈ P.ConvexMeasureNs1628 := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem CoreArithmeticNs3170.submodule_mem_lem_296 (G : CoreArithmeticNs3170 P b) (β : Fin r → ℂ) : IsMatrixSumEqPred2 b β ∈ P.ConvexMeasureNs1628 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.submodule_mem_lem_354 i)

theorem CoreArithmeticNs3170.matrix_linear_exists_lem_1290 (G : CoreArithmeticNs3170 P b) (β : Fin r → ℂ) : co b (IsMatrixSumEqPred2 b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem CoreArithmeticNs3170.split (G : CoreArithmeticNs3170 P b) {z : Completion S} (hz : ConvexMeasureNs724 P.d' z) : ∃ u, MatrixLinearNs2860 P.d u (z - IsMatrixSumEqPred2 b (co b z)) := by
  refine G.solve _ (G.mvpoly_poly_supp_eq_zero_lem_18 _ ?_) fun s => ?_
  · rw [matrix_linear_eq_lem_14124, G.matrix_linear_exists_lem_1290, sub_self]
  · rw [inner_sub_right, hz s, (G.submodule_mem_lem_296 _).2 s, sub_zero]

theorem CoreArithmeticNs3170.matrix_linear_eq_zero_lem_1196 (G : CoreArithmeticNs3170 P b) {u a : Completion S} (hl : MatrixLinearNs2860 P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (matrix_linear_eq_zero_lem_900 hl (G.submodule_mem_lem_354 i).1)

theorem sum_eq_lem_20 (G : CoreArithmeticNs3170 P b) (G₀ : CoreArithmeticNs3170 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : ConvexMeasureNs724 P.d' z) : co b₀ (f.completion z) = matrixDef_164 b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.matrix_linear_eq_zero_lem_1196 (matrix_linear_prop_lem_1730 f g h hu)
  rwa [map_sub, matrix_linear_eq_lem_14124, matrix_linear_eq_lem_9706, sub_eq_zero] at this

theorem matrix_linear_eq_lem_24 (G : CoreArithmeticNs3170 P b) (G₀ : CoreArithmeticNs3170 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, ConvexMeasureNs724 P.d' (x.completion (b₁ j))) :
    matrixDef_164 b₀ b f * matrixDef_164 b b₁ x = matrixDef_164 b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (sum_eq_lem_20 G G₀ f g h (hx j)) i
  rw [← matrix_linear_eq_lem_2028] at h1
  exact h1.symm

theorem matrix_linear_prop_lem_1418 (G : CoreArithmeticNs3170 P b) (G₀ : CoreArithmeticNs3170 P₀ b₀) (hI : P.MatrixLinearStruct14 P₀ e e') {z : Completion S} (hz : ConvexMeasureNs724 P.d' z) :
    ConvexMeasureNs724 P₀.d' (e.completion z) := by
  rw [G₀.matrix_linear_iff_lem_974]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, matrix_linear_eq_lem_3584 hI]
  exact (G.matrix_linear_iff_lem_974 z).1 hz _

theorem matrixMatrixDef_4 (G : CoreArithmeticNs3170 P b) (G₀ : CoreArithmeticNs3170 P₀ b₀) (hI : P.MatrixLinearStruct14 P₀ e e') :
    (matrixDef_164 b b₀ e')ᴴ * matrixLinearDef_1188 b P.σ * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, ConvexMeasureNs724 P.d' (e'.completion (b₀ j)) := fun j => matrix_linear_prop_lem_1418 G₀ G (matrix_linear_prop_lem_1214 hI) (G₀.submodule_mem_lem_354 j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨core_arithmetic_eq_lem_20322, h2⟩ := G.split (hz j)
  have a1 := matrix_linear_eq_zero_lem_900 h1 ((G.matrix_linear_iff_lem_974 _).1 (G.submodule_mem_lem_296 (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (matrix_linear_eq_zero_lem_900 h2 ((G.matrix_linear_iff_lem_974 _).1 (hz i)))
  have polynomial_rings_le_lem_1128 := matrix_linear_eq_lem_3584 (matrix_linear_prop_lem_1214 hI) (b₀ i) (b₀ j)
  rw [matrix_linear_eq_lem_844 _ _ G.polynomialRingsDef_692, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [supp_sum_mem_lem_38]
  show ⟪IsMatrixSumEqPred2 b (co b (e'.completion (b₀ i))), P.σ.completion (IsMatrixSumEqPred2 b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination polynomial_rings_le_lem_1128 - a1 - a2

theorem lam (hS : TensorLiouvilleStruct42) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : TensorLiouvilleStruct50 L Λ h) (s₀ : TensorLiouvilleStruct50 L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have matrix_linear_le_of_matrix_lem_2 : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := matrix_linear_le_of_matrix_lem_2 L Λ
  have h2 := matrix_linear_le_of_matrix_lem_2 h Λ
  have e1 : L * Λ - Λ * L = h := s.prop_fld_2216
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have h_step_hyp_36592 : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.prop_fld_2216
  have h_step_hyp_58676 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, h_step_hyp_36592, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← h_step_hyp_58676]
    abel

end MatrixLinearNs1352

open MatrixLinearNs1352 in
theorem matrix_linear_eq_lem_4190 : TensorLiouvilleStruct42 → IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsMatrixLinearExistsPred76 → IsFinrankMemPred4 → IsMatrixLinearExistsPred6 := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := IsMatrixLinearPropPred hK hSo hM hP hb
  have G₀ := IsMatrixLinearPropPred hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, h_step_hyp_40506, h_lt_hyp_1910, -⟩ := hK S P hP.1
  obtain ⟨-, m1, h_step_hyp_50638, -, -, -, h_step_hyp_18736, -⟩ := hM S P hP r b hb
  obtain ⟨-, h_step_hyp_3932, -, -, -, -, h_step_hyp_41636, -, -, h_step_hyp_13364, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, ConvexMeasureNs724 P.d' (e'.completion (b₀ j)) := fun j => matrix_linear_prop_lem_1418 G₀ G (matrix_linear_prop_lem_1214 hI) (G₀.submodule_mem_lem_354 j).2
  have hz₀ : ∀ j, ConvexMeasureNs724 P₀.d' (e.completion (b j)) := fun j => matrix_linear_prop_lem_1418 G G₀ hI (G.submodule_mem_lem_354 j).2
  have h_step_hyp_31472 : matrixDef_164 b₀ b e * matrixDef_164 b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [matrix_linear_eq_lem_24 G G₀ e e hI.d b₀ e' hz, h1]
    exact h_step_hyp_3932
  have h_step_hyp_53028 : matrixDef_164 b b₀ e' * matrixDef_164 b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [matrix_linear_eq_lem_24 G₀ G e' e' (matrix_linear_prop_lem_1214 hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (IsMatrixSumEqPred2 b fun l => matrixDef_164 b b₀ e' l j) := fun _ => rfl
  have val_lt_lem_128 : ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      matrixDef_164 b₀ b e * matrixLinearDef_1188 b y * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ (sumDef_32 e e' y) := by
    intro y hy y' h
    have h1 : matrixDef_164 b₀ b e * matrixLinearDef_1188 b y = matrixDef_164 b₀ b (e ∘L y) :=
      matrix_linear_eq_lem_24 G G₀ e e hI.d b y fun j => (keep y hy _ (G.submodule_mem_lem_354 j)).2
    rw [h1]
    exact matrix_linear_eq_lem_24 G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, h_step_hyp_31472, h_step_hyp_53028, matrixMatrixDef_4 G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (matrixDef_164 b₀ b e) (matrixDef_164 b b₀ e')
    rw [h_step_hyp_31472, h_step_hyp_53028, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : ConvexMeasureNs724 P.d' (s : Completion S) := (G.matrix_linear_iff_lem_974 _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.prop_fld_1966 t s
      rw [hs] at this
      simpa [MatrixLinearNs696.Q] using this
    have := sum_eq_lem_20 G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : matrixLinearDef_1188 b₀ P₀.σ * (matrixDef_164 b₀ b e * matrixLinearDef_1188 b y * matrixDef_164 b b₀ e') =
        (matrixDef_164 b b₀ e')ᴴ * matrixLinearDef_1188 b (P.σ * y) * matrixDef_164 b b₀ e' := by
      rw [← matrixMatrixDef_4 G G₀ hI, ((h_step_hyp_50638 _ h_step_hyp_40506).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrixDef_164 b b₀ e') (matrixDef_164 b₀ b e), h_step_hyp_53028, Matrix.one_mul]
    rw [h1, supp_sum_mem_lem_38, matrix_linear_eq_lem_1960, matrix_linear_eq_lem_1960, matrix_linear_eq_lem_12276, hr i, hr j, matrix_linear_eq_lem_3344 e' e hI.left, matrix_linear_eq_lem_3584 hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := matrix_linear_prop_lem_1730 e e hI.d (matrix_linear_eq_lem_1336 hu)
    rw [neg_sub, map_sub, matrix_linear_eq_lem_3344 e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [matrix_linear_eq_lem_12276, hr j, matrix_linear_eq_lem_3344 e' e hI.left]
    have := matrix_linear_prop_lem_1730 e e hI.d (matrix_linear_eq_lem_3064 hd ((st _).1.1 (keep y hy _ (G.submodule_mem_lem_296 fun l => matrixDef_164 b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.L * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.L := by
      rw [val_lt_lem_128 P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.ArtinGaloisNs1516.eq s]
      have := (h_step_hyp_13364 P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : matrixDef_164 b₀ b e * matrixLinearDef_1188 b P.h * matrixDef_164 b b₀ e' = matrixLinearDef_1188 b₀ P₀.h := by
      have h0 : matrix_linear_eq_lem_166 P.h * P.d - P.d * matrix_linear_eq_lem_166 P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : sumDef_32 e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [val_lt_lem_128 P.h h_lt_hyp_1910 (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ h_step_hyp_53028 _ _ _ _ _ _ h_step_hyp_18736 h_step_hyp_41636 hL hh⟩

end ProjectiveVarieties.CoreArithmeticNs3214
