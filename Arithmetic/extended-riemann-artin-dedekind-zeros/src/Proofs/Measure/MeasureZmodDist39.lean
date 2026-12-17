module

public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Metric.DistNnrealFinset19
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurePrimeFilterLe12
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem aux_sym_7087.aux_sym_254 {f : Γ' → Γ} (hf : AuxNs234 f) {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (aux_sym_254 f hf y) (aux_sym_254 f hf y') e := by
  intro X hX
  exact h _ (aux_lem_24513 hf X hX)

theorem aux_sym_7087.add {y y' z z' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e) (h' : aux_sym_7087 z z' e') :
    aux_sym_7087 (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_sym_7087.smul (c : ℝ≥0) {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem aux_sym_7087.nnreal_aux (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (nnreal_aux ρ φ y) (nnreal_aux ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ≤ e
  refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem aux_sym_7087.push [Nonempty Φ] {y y' : AuxStruct302 w (Γ × Φ)} {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Φ hX.1
  have hex : ∃ U : aux_sym_1797 → Φ, AuxNs2909 (aux_sym_352 X U) := ⟨U, aux_sym_3104.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (auxDef_1542 y X) (auxDef_1542 y' X) ≤ e
  simp only [auxDef_1542, dif_pos hex]
  exact (AuxNs1721.dist_le_lem_83 X _ _).trans (h _ hex.choose_spec)

theorem aux_sym_7087.aux_sym_1960 (θ : ℝ≥0) {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (aux_sym_1960 θ y) (aux_sym_1960 θ y') e := by
  intro X hX
  exact (aux_sym_4249.aux_sym_1256.dist_le_of_nnreal_lem_42 ((y.fix X hX).aux_lem_32935 hX.1) ((y'.fix X hX).aux_lem_32935 hX.1) θ).trans (h X hX)

theorem aux_sym_7087.aux_sym_314 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 (aux_sym_314 ρ φ ψ y) (aux_sym_314 ρ φ ψ y') e :=
  aux_sym_7087.aux_sym_1960 ρ (aux_sym_7087.nnreal_aux ρ ψ (aux_sym_7087.nnreal_aux ρ φ h))

end One

section AuxNs1836

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem zmod_lem_31 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    AuxNs234 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmodDef_292 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem zmod_lem_18 {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    AuxNs234 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_292 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmodDef_292 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmodDef_292]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmodDef_292] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem of_zmod_nnreal_lem_50 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : AuxStruct302 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 (zmodNnrealDef_21 θ q' y) (zmodNnrealDef_21 θ q' y') e := by
  intro V hV
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := hV.comp zmod_lem_31
  show dist (y.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2)
    (y'.Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) ≤ e
  refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem of_zmod_nnreal_lem_65 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : AuxStruct302 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 (zmodNnrealDef_24 ρ q' y) (zmodNnrealDef_24 ρ q' y') e := by
  intro V hV
  have hu : AuxNs2909 fun o => zmodDef_292 (V o).2 (V o).1 := hV.comp zmod_lem_18
  show dist (y.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2)
    (y'.Y (fun o => zmodDef_292 (V o).2 (V o).1) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).2) ≤ e
  refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem aux_sym_7087.zmod_nnreal_aux_2 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : AuxStruct302 w (∀ α, ZMod (q α))} {e : ℝ}
    (h : aux_sym_7087 y y' e) : aux_sym_7087 (zmod_nnreal_aux_2 θ q' y) (zmod_nnreal_aux_2 θ q' y') e :=
  aux_sym_7087.push (aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd (of_zmod_nnreal_lem_50 θ q' h))

theorem aux_sym_7087.aux_decl_105 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : AuxStruct302 w (∀ α, ZMod (q α))}
    {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 (aux_decl_105 ρ q' y) (aux_decl_105 ρ q' y') e :=
  aux_sym_7087.push (of_zmod_nnreal_lem_65 ρ q' h)

end AuxNs1836

section AuxStruct209

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem dist_le_of_nnreal_lem_9 (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (aux_sym_10033.aux_decl_664 R (t • y)) (aux_sym_10033.aux_decl_664 R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_3783 : ∀ u : w.A.M.F, dist (u.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R u) ≤ 1 := by
    intro u
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (u.aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).aux_decl_133 (R : ℝ≥0)) ((t • y').aux_decl_133 (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem] at h
    exact h
  have h4 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0)) ((t • y').aux_decl_133 (R : ℝ≥0))
    (aux_sym_10033.aux_decl_664 R (t • y'))
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • y)) ((t • y).aux_decl_133 (R : ℝ≥0)), aux_sym_3783 (t • y), aux_sym_3783 (t • y')]

theorem aux_sym_7087.aux_sym_5632 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → AuxStruct302 w Γ} {e : ℝ} (h : ∀ v, aux_sym_7087 (z v) (z' v) e) :
    aux_sym_7087 (aux_sym_5632 hν pt t R z) (aux_sym_5632 hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  have aux_sym_9320 : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (aux_sym_10033.aux_decl_664 R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (dist_le_of_nnreal_lem_9 _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := aux_sym_2202
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = nnrealDef_29 hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = nnrealDef_29 hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_step_11302 : ∀ v, D.z v = aux_sym_10033.aux_decl_664 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have h_step_41584 : ∀ v, D'.z v = aux_sym_10033.aux_decl_664 R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 D D' hgg _ aux_sym_2439
  have aux_sym_5488 : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_step_11302, h_step_41584]; exact aux_sym_9320 v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_56180 := aux_sym_6440.dist_le_lem_184 hm (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (aux_sym_6799 : Fin k → AuxStruct302 w Γ) (aux_sym_2727 : aux_sym_10033.AuxStruct29 w.A.M k), aux_sym_2727 = nnrealDef_29 hν t R aux_sym_6799 X →
      (AuxNs207.aux_sym_5632 hν pt t R aux_sym_6799).Y X = ((k : ℝ≥0) * t)⁻¹ • (aux_sym_2727.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728 := by
    intro aux_sym_6799 aux_sym_2727 hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have h_step_32563 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [h_step_32563]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (h_step_56180.trans (aux_sym_1538.trans aux_sym_5488)) (inv_nonneg.mpr aux_sym_7550.le)
    _ = e + 2 / t := h5

end AuxStruct209

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem aux_sym_7087.aux_decl_151 {F F' : ∀ α, AuxStruct302 w (Γ α)} {e : σ → ℝ} (h : ∀ α, aux_sym_7087 (F α) (F' α) (e α)) :
    aux_sym_7087 (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h_step_18364 : (∀ α, AuxNs2909 fun o => X o α) ∧ AuxNs2970 fun α o => X o α :=
    (aux_iff_lem_1763 (E := fun α o => X o α)).mp hX
  have hsq := aux_sym_9833.dist_finset_eq_lem_8 w.A h_step_18364.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (h_step_18364.1 α), (F α).mean _ (h_step_18364.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (h_step_18364.1 α), (F' α).mean _ (h_step_18364.1 α)⟩)
  show dist (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
    (aux_sym_4518 Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
        (aux_sym_4518 Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
          (aux_sym_4518 Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (h_step_18364.1 α)) 2)

end Pi

end AuxNs207

end aux_sym_10207
