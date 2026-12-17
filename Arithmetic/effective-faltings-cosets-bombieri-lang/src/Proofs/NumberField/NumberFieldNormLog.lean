module
public import Proofs.NumberField.NumberFieldNormEq
public import Proofs.NumberField.NumberFieldAlgHomNormLe

@[expose] public section
namespace aux_sym_5167.AuxNs416
open AuxNs4790 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416.AuxNs2018

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem aux_sym_5872 {D : V.AuxNs84} {U : V.X.affineOpens} {f : V.K} (hf : D.auxDef_9563 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.aux_decl_382) : AuxNs5534 x f := by
  have hD' : AuxNs5534 x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.aux_ne_zero_lem_859 x)] at h

private theorem aux_lem_33093 {D : V.AuxNs84} {y : V.X} {f g : V.K} (hf : AuxNs5534 y (f / D.eqn y))
    (hg : AuxNs5534 y (g / D.eqn y)) : AuxNs5534 y (f / g) := by
  have h := hf.mul hg.aux_decl_130
  rwa [inv_div, div_mul_div_cancel₀ (D.aux_ne_zero_lem_859 y)] at h

private theorem aux_eq_lem_15499 {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F) {u v : V.K} (hu : AuxNs5534 P.pt u)
    (aux_sym_6589 : AuxNs5534 P.pt v) : P.aux_sym_42 (u / v) = P.aux_sym_42 u * (P.aux_sym_42 v)⁻¹ := by
  rw [div_eq_mul_inv, P.aux_lem_10141 hu.2.1 aux_sym_6589.2.2, P.aux_eq_lem_3603 aux_sym_6589]

private theorem norm_log_le_of_number_field_lem_3 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero aux_sym_6589))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero aux_sym_6589 (inv_ne_zero hu))) hC
  rw [hquot u v hu aux_sym_6589] at hB'
  rw [hquot v u aux_sym_6589 hu] at hC'
  have h_step_15414 := Real.log_nonneg (hbound B)
  have h_step_30890 := Real.log_nonneg (hbound C)
  have aux_sym_8036 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (aux_sym_8036 A) (aux_sym_8036 B)) (aux_sym_8036 C),
    Real.log_mul (aux_sym_8036 A) (aux_sym_8036 B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem aux_lem_10340 : AuxNs2018 := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases aux_sym_8036 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ aux_sym_8036⟩
  choose matrixDef_45 fx aux_sym_10903 aux_sym_4382 hxU hfx htx h_step_21100 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, aux_sym_5406⟩ := hC k V U (fun x => (matrixDef_45 x).1) aux_sym_8036 hxU
  obtain ⟨M, hM⟩ := number_field_norm_le_of_sum_lem hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have h_step_29658 : ∀ x (j : Fin (aux_sym_10903 x)), ∀ y ∈ (matrixDef_45 x).1, AuxNs1037 y (aux_sym_4382 x j) := fun x j =>
    (htx x (aux_sym_4382 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (matrixDef_45 x).1 → AuxNs5534 y (f / fx x) := fun x y hy hyx =>
    aux_lem_33093 (hf y hy) (hfx x y hyx)
  have h_step_2082 : ∀ x, ∀ y ∈ U.1, y ∈ (matrixDef_45 x).1 → AuxNs5534 y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).aux_decl_130
  have aux_sym_2433 : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (matrixDef_45 (xa a)).1 → AuxNs1037 y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 →
        AuxNs1037 P.pt h → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.aux_sym_42 (g a)) →
          w.norm (P.aux_sym_42 h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := aux_sym_5406 a h hh
    exact number_field_norm_le_lem hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT h_step_38920 using fun a (j : Fin (aux_sym_10903 (xa a))) => aux_sym_2433 a (aux_sym_4382 (xa a) j) fun y _ hy => h_step_29658 _ j y hy
  choose aux_sym_9257 h_step_3798 using fun a => aux_sym_2433 a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose aux_sym_1491 h_step_42370 using fun a => aux_sym_2433 a (fx (xa a) / f) fun y hy hyx => (h_step_2082 _ y hy hyx).2.1
  choose aux_sym_2739 h_step_27826 using fun a => h_step_21100 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, aux_sym_2739 a * aux_sym_9257 a * aux_sym_1491 a, fun F _ _ _ P w h_step_36880 h_step_49761 h_step_26073 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_step_36880 h_step_26073
  have hga : AuxNs5534 P.pt (g a) := by
    refine P.aux_sym_6882.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (matrixDef_45 (xa a)).1 := (hreg a P.pt h_step_36880).2.2 hga
  have hfP : AuxNs5534 P.pt f := aux_sym_5872 hf h_step_36880 h_step_49761
  have h_step_36938 : AuxNs5534 P.pt (fx (xa a)) := aux_sym_5872 (hfx _) hPx h_step_49761
  have h_step_42474 := h_step_27826 a F P w hPx h_step_49761 fun j =>
    (h_step_38920 a j F P w h_step_36880 (h_step_29658 _ j _ hPx) h_step_26073 ha).trans (prod_le_lem_17 hL w (NT a) j)
  have hQa := h_step_3798 a F P w h_step_36880 (hquot _ _ h_step_36880 hPx).2.1 h_step_26073 ha
  have h_step_30107 := h_step_42370 a F P w h_step_36880 (h_step_2082 _ _ h_step_36880 hPx).2.1 h_step_26073 ha
  rw [aux_eq_lem_15499 P hfP h_step_36938] at hQa
  rw [aux_eq_lem_15499 P h_step_36938 hfP] at h_step_30107
  have aux_sym_3753 : 1 ≤ w.bound (aux_sym_2739 a * aux_sym_9257 a * aux_sym_1491 a) := ((hL F).2.1 w _ 1).1
  exact (norm_log_le_of_number_field_lem_3 hL w (P.aux_sym_6882.2 hfP) (P.aux_sym_6882.2 h_step_36938) h_step_42474 hQa h_step_30107).trans
    (Real.log_le_log (one_pos.trans_le aux_sym_3753) (prod_le_lem_17 hL w (fun a => aux_sym_2739 a * aux_sym_9257 a * aux_sym_1491 a) a))

end aux_sym_5167.AuxNs416
