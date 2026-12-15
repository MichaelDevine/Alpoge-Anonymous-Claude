module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs830MatrixZmodMatrix
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConvexMeasureNs794Zmod194
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs144
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_158 (U : Set ℝ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → Node2) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem matrix_prime_eq_lem_2 (γ : ℝ → ℝ≥0) : ConvexMeasureNs1216 p (convexMeasureDef_56 r n γ) := by
  intro i j μ _
  simp only [convexMeasureDef_56, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem prime_eq_lem_62 (γ : ℝ → ℝ≥0) : ConvexMeasureNs1216 p (artinGaloisDef_1596 r n γ) := by
  intro _ j μ _
  simp [artinGaloisDef_1596]

omit [Fact p.Prime] [W.IsDense] in
private theorem convex_measure_eq_lem_1748 (γ : ℝ → ℝ≥0) : IsConvexMeasureLePred114 p (artinGaloisDef_1596 r n γ) := by
  intro _ j μ _
  simp [artinGaloisDef_1596]

private theorem sum_eq_zero_lem_254 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (k : ℕ) : AnalyticZeroFree.ConvexMeasureNs1910 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem convex_measure_prop_lem_216 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) := fun _ =>
  sum_eq_zero_lem_254 (AnalyticZeroFree.Cone.ConvexMeasureNs794.convex_measure_prop_of_measurable_lem_56 hW hUo.measurableSet hUI le_rfl) _

private theorem convex_measure_prop_lem_1062 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) := fun _ =>
  sum_eq_zero_lem_254 (AnalyticZeroFree.Cone.ConvexMeasureNs794.convex_measure_prop_of_measurable_lem_56 hW hUo.measurableSet hUI le_rfl) _

private theorem convex_measure_eq_lem_210 (γ : ℝ → ℝ≥0) : convexMeasureDef_56 r n γ + convexMeasureDef_56 r n γ ∘ Fin.rev = artinGaloisDef_1596 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, convexMeasureDef_56, artinGaloisDef_1596, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem convex_measure_eq_lem_2458 (γ : ℝ → ℝ≥0) : convexMeasureDef_56 r n γ ∘ Fin.rev + convexMeasureDef_56 r n γ = artinGaloisDef_1596 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, convexMeasureDef_56, artinGaloisDef_1596, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem combinatorics_graph_eq_lem_4196 (x : Fin (r + 1) → ZMod (p ^ n)) : sumDef_528 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [sumDef_528, matrix_ne_lem_16]

private theorem convex_measure_eq_of_zmod_lem_118 {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b)
    {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a + b) F = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a F ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b F := by
  have h := convex_measure_eq_lem_5826 S ha hb hF (some 0)
  simp only [IsAbsZmodPropPred8, zmodZmodDef_46, combinatorics_graph_eq_lem_4196] at h
  exact h

private theorem convex_measure_eq_of_zmod_lem_390 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {F : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) F ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) F =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) F ∧
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) F ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) F =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) F := by
  have hU := convex_measure_prop_lem_216 (n := n) (r := r) hW hUo hUI
  have h_le_hyp_1910 : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← convex_measure_eq_of_zmod_lem_118 S hU h_le_hyp_1910 hF, convex_measure_eq_lem_210]
  · rw [← convex_measure_eq_of_zmod_lem_118 S h_le_hyp_1910 hU hF, convex_measure_eq_lem_2458]

open Matrix in
private theorem convex_measure_eq_lem_2716 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {u v : Node2} (huv : u.IsSubmoduleIffPred p ≠ v.IsSubmoduleIffPred p) :
    IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z u ⊞₂ IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z v = zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0 := by
  have hU := convex_measure_prop_lem_216 (n := n) (r := r) hW hUo hUI
  have h_le_hyp_1910 : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := convex_measure_prop_lem_1062 (n := n) (r := r) hW hUo hUI
  have hfU := matrix_prime_eq_lem_2 (p := p) (r := r) (n := n) (artinGaloisDef_1432 U)
  have h_poly_hyp_18 := MatrixLinearNs532.prime_eq_lem_48 hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, val_fld_6406, h_step_hyp_62148⟩ := matrix_eq_lem_1828 r (b : ZMod (p ^ n))
    have hF := MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ sumDef_528 (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [sumDef_528, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z none =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) fun ω => sumDef_528 (b : ZMod (p ^ n)) (Z ω) := by
      show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact convex_measure_eq_of_matrix_zmod_lem_6 S h_le_hyp_1910 h_poly_hyp_18 val_fld_6406 h_step_hyp_62148 hF
    rw [hx]
    show _ ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (fun ω => sumDef_528 (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(convex_measure_eq_of_zmod_lem_390 S hW hUo hUI hF).2]
    exact convex_measure_eq_lem_2354 S hV (convex_measure_eq_lem_1748 _) IsConvexMeasureExistsPred82 b
  ·
    obtain ⟨T₂, h1, val_fld_6406, h_step_hyp_62148⟩ := matrix_eq_lem_1828 r (a : ZMod (p ^ n))
    have hF := MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ sumDef_528 (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [sumDef_528, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z none =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) fun ω => sumDef_528 (a : ZMod (p ^ n)) (Z ω) := by
      show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact convex_measure_eq_of_matrix_zmod_lem_6 S h_le_hyp_1910 h_poly_hyp_18 val_fld_6406 h_step_hyp_62148 hF
    rw [hx]
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (fun ω => sumDef_528 (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(convex_measure_eq_of_zmod_lem_390 S hW hUo hUI hF).1]
    exact convex_measure_eq_lem_2354 S hV (convex_measure_eq_lem_1748 _) IsConvexMeasureExistsPred82 a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [Node2.IsSubmoduleIffPred, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, val_fld_5822, h_step_hyp_22696, val_fld_6406, h_step_hyp_62148⟩ :=
      matrix_det_eq_lem_22 r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (MatrixLinearNs830.prime_zmod_eq_lem_8 hab)
    have hF := MatrixLinearNs532.matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC
    have artin_galois_le_lem_2990 : (fun ω => sumDef_528 (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [sumDef_528, h1, Matrix.mulVec_mulVec]
    have matrix_linear_eq_lem_13958 : (fun ω => sumDef_528 (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have coreArithmeticDef_2134 : IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (some b) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) fun ω => C *ᵥ Z ω := by
      show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (fun ω => sumDef_528 (b : ZMod (p ^ n)) (Z ω)) = _
      rw [artin_galois_le_lem_2990]
      exact convex_measure_eq_of_matrix_zmod_lem_8 S hU hfU val_fld_5822 h_step_hyp_22696 hF
    have xa : IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (some a) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (fun ω => sumDef_528 (a : ZMod (p ^ n)) (Z ω)) = _
      rw [MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_80 S hU (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _), matrix_linear_eq_lem_13958]
      exact convex_measure_eq_of_matrix_zmod_lem_6 S h_le_hyp_1910 h_poly_hyp_18 val_fld_6406 h_step_hyp_62148 hF
    rw [xa, coreArithmeticDef_2134, (convex_measure_eq_of_zmod_lem_390 S hW hUo hUI hF).2, ← convex_measure_eq_of_matrix_zmod_lem_8 S hV (prime_eq_lem_62 _) val_fld_5822 h_step_hyp_22696 hF, ← artin_galois_le_lem_2990]
    exact convex_measure_eq_lem_2354 S hV (convex_measure_eq_lem_1748 _) IsConvexMeasureExistsPred82 b

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_372 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold zmodDef_6
  have hinj := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective
  have hg : ∀ v, z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [convex_measure_eq_lem_1262 (p := p) (z := fun w => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)) (s := linear_recurrence_le_lem p s)
    (N := {linear_recurrence_le_lem p v₁, linear_recurrence_le_lem p v₂}) (N' := N.map (linear_recurrence_le_lem p)) ?_ ?_]
  · rw [inj_eq_lem_210 (p := p) (z := fun w => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w)) (s := linear_recurrence_le_lem p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v core_arithmetic_eq_lem_15176 (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem convex_measure_eq_of_zmod_lem_266 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (h_step_hyp_13304 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    (s : OnePoint (ZMod p)) :
    zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_158 S U Z v₁ v₂ ℓ) s = zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0 := by
  have coeff_ne_zero_of_val_lem : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → zmodDef_158 S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [zmodDef_158, e1, e2]
  rw [convex_measure_eq_of_zmod_lem_372 h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) coeff_ne_zero_of_val_lem s]
  have e1 : zmodDef_158 S U Z v₁ v₂ ℓ v₁ = IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (ℓ v₁) := by simp [zmodDef_158]
  have e2 : zmodDef_158 S U Z v₁ v₂ ℓ v₂ = IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (ℓ v₂) := by simp [zmodDef_158]
  rw [e1, e2]
  exact convex_measure_eq_lem_2716 S hW IsConvexMeasureExistsPred82 hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs144
