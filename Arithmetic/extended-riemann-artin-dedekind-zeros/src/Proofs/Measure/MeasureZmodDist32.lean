module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDist60
public import Proofs.Measure.MeasureZmodDistLe22
public import Proofs.Measure.MeasureZmodDistLe63
public import Proofs.Measure.MeasureZmodDist29
public import Proofs.Measure.MeasureZmodDistLe31
public import Proofs.Measure.MeasureDistSqrtEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem zmod_lem_135 (n m : ℕ) [NeZero n] [NeZero m] :
    AuxNs234 fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem of_nnreal_lem_301 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : AuxStruct302 w Γ) (y : AuxStruct302 w Δ)
    {V : aux_sym_1797 → Γ × Δ} (hV : AuxNs2909 V) :
    aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : aux_sym_1797 → Γ := fun o => (V o).1
  set X : aux_sym_1797 → Δ := fun o => (V o).2
  have h : AuxNs2909 (aux_sym_352 A X) := hV
  obtain ⟨hA, hX, hi⟩ := aux_sym_3104.1 h
  have aux_sym_1252 : ∀ (ξ₁ : AuxStruct302 w Γ) (y₁ p₁ : AuxStruct302 w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (dist_eq_lem_62 (W := w.A.toAuxStruct53) hi (aux_lem_17726 (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have aux_sym_8663 : ∀ (ξ₁ ξ₂ : AuxStruct302 w Γ) (y₁ y₂ : AuxStruct302 w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((dist_eq_lem_155 (W := w.A.toAuxStruct53) hi (aux_lem_17726 (ξ₁.mean A hA)) (aux_lem_17726 (ξ₂.mean A hA))
      (aux_lem_17726 hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := eq_of_nnreal_lem_395 θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (AuxStruct302.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : aux_sym_1797 → Γ'), (aux_sym_256 : AuxStruct302 w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A =
      (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X) := by
    have a1 := aux_sym_1252 ξ (AuxStruct302.aux_sym_8746 θ) y
    have a2 := aux_sym_8663 ξ (AuxStruct302.aux_sym_8746 θ) (add (AuxStruct302.aux_sym_8746 θ) y) aux_sym_256
    simp only [hz, aux_sym_10020.aux_sym_4274] at a2
    change ξ.Y A ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X)) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X =
      (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X) := by
    have aux_sym_8407 := aux_sym_8663 ξ (AuxStruct302.aux_sym_8746 θ) y aux_sym_256
    simp only [hz, aux_sym_10020.aux_sym_4274] at aux_sym_8407
    change (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A at aux_sym_8407
    have aux_sym_6691 := aux_sym_1252 (add ξ (AuxStruct302.aux_sym_8746 θ)) y (AuxStruct302.aux_sym_8746 θ)
    change (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ (y.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) =
      ((ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) ⊞₂ y.Y X) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X at aux_sym_6691
    rw [← aux_sym_8407, ← aux_sym_6691, aux_sym_10020.aux_sym_7494 (y.Y X)]
  change aux_sym_23 w.A.toAuxStruct53 θ (ξ.Y A ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X ⊞₂ y.Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 A) = _
  rw [e1, ← e2]
  exact hs

theorem aux_le_lem_8459 (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * aux_decl_302 sc 2 + √(sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 +
      4 * aux_decl_302 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2) + 4 * aux_decl_302 sc 2 ^ 2) ≤
      aux_decl_302 sc 3 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have e2 : aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold aux_decl_302; norm_num
  have aux_sym_7858 : aux_decl_302 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold aux_decl_302; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := aux_decl_302 sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have aux_sym_6142 : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have h_step_19203 : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h_step_40268 : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [h_step_19203]
    nlinarith
  have aux_sym_7472 : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have aux_sym_5102 : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact aux_sym_7472
  have aux_sym_10106 : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h3 : 6 * r ≤ aux_decl_302 sc 3 := by
    have : aux_decl_302 sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [aux_sym_7858, hr, ← Real.rpow_add aux_sym_4786]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ aux_decl_302 sc 3 := h3

theorem zmod_dist_le_of_log_lem_18 {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (h_step_37396 : θ ≤ 1) (hT : auxDef_12108 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_5531 : w.AuxNs3805 sc Q (fun m μ => min (a m μ) θ)) (h_step_14245 : w.AuxNs3805 sc Q (fun m μ => a m μ - θ))
    (h_step_45576 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • a)) (h_step_3779 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_step_44451 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_37345 : w.AuxNs3805 sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : ZmodDistLogStruct2 w sc q a} {h_step_49150 : ZmodDistLogStruct2 w sc q (fun m μ => min (a m μ) θ)}
    {h_step_44586 : ZmodDistLogStruct2 w sc q' (fun m μ => a m μ - θ)} {h_step_33576 : ZmodDistLogStruct2 w sc q (fun m μ => a m μ - θ)}
    {h_step_39718 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • a)} {h_step_14729 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_step_43552 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : ZmodNnrealStruct ζ) (h_step_6966 : ZmodNnrealStruct h_step_49150) (h_step_25168 : ZmodNnrealStruct h_step_44586) (h_step_38405 : ZmodNnrealStruct h_step_33576) (h_step_22581 : ZmodNnrealStruct h_step_39718) (h_step_43173 : ZmodNnrealStruct h_step_14729)
    (h_step_45621 : ZmodNnrealStruct h_step_43552) {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_23 w.A.toAuxStruct53 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') ⊞₂
        θ • aux_sym_9505 w.A.toAuxStruct53 Z))
      (h_step_49150.Y Z ⊞₂ h_step_44586.Y X') ≤ aux_decl_302 sc 3 := by
  have hm := zmod_lem_135 q q'
  let y₀ : AuxStruct302 w (ZMod q × ZMod q') :=
    nnreal_aux θ Prod.snd (aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toAuxStruct302)
  let y₁ : AuxStruct302 w (ZMod q × ZMod q') :=
    nnreal_aux θ Prod.snd (aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_step_49150.toAuxStruct302)
  let y₂ : AuxStruct302 w (ZMod q × ZMod q') :=
    aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_step_33576.toAuxStruct302
  let h_step_11537 : AuxStruct302 w (ZMod q × ZMod q') := nnreal_aux θ Prod.snd (aux_sym_254 Prod.fst aux_lem_22755 h_step_49150.toAuxStruct302)
  let y₂' : AuxStruct302 w (ZMod q × ZMod q') := aux_sym_254 Prod.snd aux_lem_22134 h_step_44586.toAuxStruct302
  have hA : aux_sym_7087 y₀ (add y₁ y₂) (2 * aux_decl_302 sc 2) := fun V hV =>
    AuxNs3855.zmod_dist_le_of_log_lem hT hQ h_step_49029 hq aux_sym_2264 aux_sym_5531 h_step_14245 h_step_45576 h_step_3779 h_step_44451 hζ h_step_6966 h_step_38405 h_step_22581 h_step_43173 h_step_45621
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₁) h_step_11537 (aux_decl_302 sc 2) := fun V hV =>
    AuxNs3855.zmod_dist_le_of_log_lem_3 h_step_37396 hT hQ h_step_49029 hq aux_sym_5531 hQ₂ h_step_24580 h_step_37345 h_step_6966 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₂) y₂' (aux_decl_302 sc 2) := fun V hV =>
    AuxNs3855.zmod_dist_le_of_log_lem_4 hT hQ h_step_49029 hq h_step_14245 h_step_38405 h_step_25168 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg aux_sym_4786 _
  have aux_sym_6142 : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  set E : ℝ := 2 * aux_decl_302 sc 2 + √(sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 +
      4 * aux_decl_302 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2) + 4 * aux_decl_302 sc 2 ^ 2) with hE
  have hC : aux_sym_7087 (aux_sym_314 2 Prod.fst Prod.snd y₀) (add h_step_11537 y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (h_step_11537.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 :=
      AuxNs3855.zmod_dist_le_of_log_lem_5 hθ h_step_37396 hT hQ h_step_49029 hq aux_sym_2264 aux_sym_5531 h_step_14245 h_step_45576 hQ₂ h_step_24580 h_step_37345 h_step_6966 h_step_38405 h_step_25168 h_step_22581
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := AuxNs2771.dist_le_lem_379 hε (mul_nonneg aux_sym_6142 hε) h₁ h₂ hV hd
    have hdl : dist (h_step_11537.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      AuxNs3855.dist_le_of_zmod_log_lem_13 h_step_37396 hT hQ h_step_49029 hq aux_sym_5531 h_step_14245 h_step_6966 h_step_25168 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have h_step_49111 : dist (h_step_11537.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := aux_sym_7087.aux_sym_314 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((aux_sym_314 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_step_11537 y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2 +
          4 * aux_decl_302 sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_decl_302 sc 2) + 4 * aux_decl_302 sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) ((add h_step_11537 y₂').Y V)
        ≤ dist ((aux_sym_314 2 Prod.fst Prod.snd y₀).Y V) ((aux_sym_314 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((aux_sym_314 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_step_11537 y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := aux_sym_7087.aux_sym_1960 θ (aux_sym_7087.nnreal_aux θ Prod.fst hC) (fun o => (Z o, X' o)) h_step_24688
  have key : dist (aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_23 w.A.toAuxStruct53 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') ⊞₂
        θ • aux_sym_9505 w.A.toAuxStruct53 Z))
      ((aux_sym_1960 θ (nnreal_aux θ Prod.fst (add h_step_11537 y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (aux_sym_1960 θ (nnreal_aux θ Prod.fst (add h_step_11537 y₂'))).Y (fun o => (Z o, X' o)) = h_step_49150.Y Z ⊞₂ h_step_44586.Y X' :=
    of_nnreal_lem_301 θ h_step_49150.toAuxStruct302 h_step_44586.toAuxStruct302 h_step_24688
  rw [hreg] at key
  exact key.trans (aux_le_lem_8459 hT.1)

end aux_sym_10207.AuxNs3428
