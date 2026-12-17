module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureDistSqrtEq3
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureNnreal10
public import Proofs.Measure.MeasureZmodDist46
public import Proofs.Measure.MeasureZmodDistLe41
public import Proofs.Measure.MeasureZmodDistLe69
public import Proofs.Measure.MeasureZmodEventuallyEq5
public import Proofs.Measure.MeasurableMeasureZmodLe7
public import Proofs.Measure.MeasureZmodDist54
public import Proofs.Measure.MeasureZmodExpEqZero
public import Proofs.Measure.MeasurableMeasureZmodLe4
public import Proofs.Measure.MeasureZmodDist21
public import Proofs.Measure.MeasureZmodNnreal23
import Proofs.Measure.MeasureFilterContinuousEq3


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace aux_sym_10207.AuxNs77.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open aux_sym_10207.AuxNs77.AuxNs1884

theorem zmod_dist_le_of_log_lem_6 (aux_sym_6910 : lam ≤ 1) (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_4520 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : aux_sym_9833.AuxNs5949 sc.n p ∧ aux_sym_9833.AuxNs5949 sc.n g ∧ aux_sym_9833.AuxNs5949 sc.n g' ∧ aux_sym_9833.AuxNs5949 sc.n top)
    (h_step_41141 : aux_sym_8744.AuxNs4445 p ∧ aux_sym_8744.AuxNs4445 g ∧ aux_sym_8744.AuxNs4445 g' ∧ aux_sym_8744.AuxNs4445 top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (h_step_36036 : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (h_step_38245 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 sc.n a → aux_sym_8744.AuxNs4445 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q a)) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc q a, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q' a, aux_sym_7357.ZmodNnrealStruct ζ))
    (h_step_55426 : (q' : ℝ) * sc.T ^ 10 ≤ q) (h_step_38262 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodDistLogStruct2 w sc q' g} {ζ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g)}
    (hζ₁ : aux_sym_7357.ZmodNnrealStruct ζ₁) (hζ₂ : aux_sym_7357.ZmodNnrealStruct ζ₂) (hζ : aux_sym_7357.ZmodNnrealStruct ζ)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_decl_921 Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • aux_sym_9505 w.A.toAuxStruct53 X')) (ζ.Y Z) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have H : AuxNs3131.AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam :=
    ⟨aux_sym_6910, hT, h_step_4520, hst, h_step_41141, hg, hg', h_step_36036, hgg', hp, h_step_38245, htop, hsup, h_step_55426, h_step_38262⟩
  obtain ⟨⟨h_step_50171, h_step_35904⟩, ⟨h_step_16259, h_step_6654⟩, ⟨h_step_2587, h_step_23532⟩, ⟨h_step_47783, h_step_8702⟩, ⟨h_step_41490, h_step_1747⟩⟩ := AuxNs3131.aux_exists_lem_395 H
  have hU : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V →
      AuxNs2909 fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    aux_lem_24513 (zmod_lem_110 q q')
  have hF : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).1 :=
    aux_lem_24513 aux_lem_22755
  have hS : ∀ V : aux_sym_1797 → ZMod q × ZMod q', AuxNs2909 V → AuxNs2909 fun o => (V o).2 :=
    aux_lem_24513 aux_lem_22134
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : AuxStruct302 w (ZMod q × ZMod q') :=
    nnreal_aux lam Prod.snd (add (ζ₁.toAuxStruct302.aux_sym_254 sh hU) ((ζ₂.toAuxStruct302.aux_sym_254 Prod.snd hS).smul (1 - lam)))
  let y₁ : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux lam Prod.snd (h_step_50171.toAuxStruct302.aux_sym_254 sh hU)
  let y₂ : AuxStruct302 w (ZMod q × ZMod q') := add (h_step_16259.toAuxStruct302.aux_sym_254 sh hU) (h_step_2587.toAuxStruct302.aux_sym_254 Prod.snd hS)
  let h_step_11537 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux lam Prod.snd (h_step_50171.toAuxStruct302.aux_sym_254 Prod.fst hF)
  let y₂' : AuxStruct302 w (ZMod q × ZMod q') := add (h_step_47783.toAuxStruct302.aux_sym_254 Prod.snd hS) (h_step_41490.toAuxStruct302.aux_sym_254 Prod.fst hF)
  have hsum : aux_sym_7087 y₀ (add y₁ y₂) (3 * aux_sym_7357.aux_decl_302 sc 2) := fun W hW =>
    AuxNs3131.zmod_dist_le_lem_21 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ h_step_35904 h_step_6654 h_step_23532 hW
  have hg₁ : aux_sym_7087 (aux_sym_314 2 Prod.fst Prod.snd y₁) h_step_11537 (aux_sym_7357.aux_decl_302 sc 2) := fun W hW =>
    AuxNs3131.zmod_dist_le_lem_9 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_step_35904 hW
  have hg₂ : aux_sym_7087 (aux_sym_314 2 Prod.fst Prod.snd y₂) y₂' (aux_sym_7357.aux_decl_302 sc 3) := fun W hW =>
    AuxNs3131.zmod_dist_le_lem_15 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_step_6654 h_step_23532 h_step_8702 h_step_1747 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_step_11537.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 :=
    AuxNs3131.zmod_dist_le_lem_33 H h_step_35904 h_step_6654 h_step_23532 h_step_8702 h_step_1747 h_step_24688
  have aux_sym_2965 : dist (h_step_11537.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    AuxNs3131.dist_le_of_zmod_lem_9 H h_step_35904 h_step_8702 h_step_1747 h_step_24688
  have h_step_30236 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_1806 : ∀ k : ℕ, 0 ≤ aux_sym_7357.aux_decl_302 sc k := fun k => Real.rpow_nonneg h_step_30236 _
  have h23 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have aux_sym_706 : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have h_step_6520 : ∀ {y y' : AuxStruct302 w (ZMod q × ZMod q')} {e : ℝ}, aux_sym_7087 (aux_sym_314 2 Prod.fst Prod.snd y) y' e →
      aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := eq_of_nnreal_lem_332 2 hf aux_sym_706 Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd (y₁.smul hf)) (h_step_11537.smul hf) (aux_sym_7357.aux_decl_302 sc 3) := fun W hW =>
    (h_step_6520 hg₁ W hW).trans (by rw [hfr]; linarith [h_step_1806 2])
  have hz₂ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (aux_sym_7357.aux_decl_302 sc 3) := fun W hW =>
    (h_step_6520 hg₂ W hW).trans (by rw [hfr]; linarith [h_step_1806 3])
  set D' := dist (h_step_11537.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg h_step_30236 _) (h_step_1806 2)
  have h_step_39816 : dist ((h_step_11537.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, hfr]
  have h_step_24935 : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((h_step_11537.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [h_step_39816]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, hfr]
    nlinarith [hd]
  have hmid := aux_sym_10207.aux_sym_7357.AuxNs2771.dist_le_lem_379 (h_step_1806 3) (by positivity) hz₁ hz₂ h_step_24688 h_step_24935
  rw [h_step_39816] at hmid
  have hsum' : aux_sym_7087 (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * aux_sym_7357.aux_decl_302 sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd hsum' _ h_step_24688
  have h_step_485 : 0 ≤ D' := dist_nonneg
  have h_step_17645 : dist ((aux_sym_314 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (h_step_11537.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * aux_sym_7357.aux_decl_302 sc 3 * √(D' ^ 2 + s) + 4 * aux_sym_7357.aux_decl_302 sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [h_step_1806 3] : (0 : ℝ) ≤ 4 * aux_sym_7357.aux_decl_302 sc 3)
    linarith
  have hnum := aux_le_lem_2457 hT (dA := (hf : ℝ) * (3 * aux_sym_7357.aux_decl_302 sc 2)) (by rw [hfr]; linarith [h_step_1806 2])
    dist_nonneg h_step_485 aux_sym_2965 h_step_17645
  have h_step_34970 : dist ((aux_sym_314 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (h_step_11537.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ aux_sym_7357.aux_decl_302 sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := AuxNs3131.dist_le_of_zmod_lem_2 h_step_24688 (y₀ := y₀.smul hf) (y := ζ.toAuxStruct302.smul hf) (ε' := (hf : ℝ) * aux_sym_7357.aux_decl_302 sc 2)
    (δ := (hf : ℝ) ^ 2 * aux_sym_7357.aux_decl_302 sc 3) h_step_34970
    (fun v aux_sym_6589 aux_sym_10642 => by
      show aux_sym_6129 (hf • (h_step_11537.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        aux_sym_6129 (hf • ζ.Y Z) v + (hf : ℝ) * aux_sym_7357.aux_decl_302 sc 2 * aux_sym_2804 v
      have h_step_16059 : aux_sym_6129 ((h_step_11537.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          aux_sym_6129 (ζ.Y Z) v + aux_sym_7357.aux_decl_302 sc 2 * aux_sym_2804 v := AuxNs3131.eq_zero_of_zmod_lem_42 H h_step_35904 h_step_8702 h_step_1747 hζ h_step_24688 v aux_sym_6589 aux_sym_10642
      exact le_of_nnreal_lem_91 hf _ _ _ v _ h_step_16059)
    (by
      show aux_sym_2804 (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * aux_sym_7357.aux_decl_302 sc 3 ≤
        aux_sym_6129 (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have aux_sym_8976 : aux_sym_2804 (ζ.Y Z) ^ 2 - aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_6129 (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        AuxNs3131.zmod_le_lem_10 H hζ₁ hζ₂ hζ h_step_24688
      exact le_of_nnreal_lem_8 hf _ _ _ aux_sym_8976)
  change dist (aux_decl_921 Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (aux_sym_7357.aux_decl_302 sc 4 + (hf : ℝ) * aux_sym_7357.aux_decl_302 sc 2) * aux_sym_2804 (aux_decl_921 Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * aux_sym_7357.aux_decl_302 sc 3 at hpr
  rw [eq_of_nnreal_lem_85, aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.aux_eq_lem_14871, hfr] at hpr
  set m := aux_decl_921 Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := AuxNs3131.le_of_zmod_lem_36 H hζ (hF _ h_step_24688)
  have hN : aux_sym_2804 m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change aux_sym_2804 (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * aux_sym_7357.aux_decl_302 sc 4 + aux_sym_7357.aux_decl_302 sc 2) * aux_sym_2804 m + aux_sym_7357.aux_decl_302 sc 3 := by
    nlinarith [h_step_1806 2, h_step_1806 3, h_step_1806 4]
  exact aux_le_lem_10371 hT dist_nonneg hN hD

end aux_sym_10207.AuxNs77.AuxNs3855
