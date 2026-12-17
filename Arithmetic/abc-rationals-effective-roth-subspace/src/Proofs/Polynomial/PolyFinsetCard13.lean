import Proofs.NumberField.NumberFieldMvpolyPoly119

section

noncomputable section

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609

namespace AuxNs6643

open Polynomial

variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

def AuxNs5239 (p : F[X]) : Prop := ∀ n, w (p.coeff n) ≤ 1

variable {w}

theorem aux_lem_504 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ s, w (f i) ≤ x) : w (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans (sup_le (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sum_lt_lem_25 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

theorem aux_lem_490 (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

theorem prod_le_of_finset_lem_2 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) h

theorem prod_le_of_finset_lem_21 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) : w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
              (fun i hi => hxy i (hs i hi))) (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul]
      calc w (x c - y c) * w (∏ i ∈ s, y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') (prod_le_of_finset_lem_2 s y fun i hi => hy i (hs i hi)) (w.nonneg _) he
        _ = e := mul_one e

theorem AuxNs5239.mul (hw : IsNonarchimedean w) {p r : F[X]} (hp : AuxNs5239 w p)
    (hr : AuxNs5239 w r) : AuxNs5239 w (p * r) := by
  intro n
  rw [coeff_mul]
  refine aux_lem_504 hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem AuxNs5239.aux_sym_60 (hw : IsNonarchimedean w) {p r : F[X]} (hp : AuxNs5239 w p)
    (hr : AuxNs5239 w r) : AuxNs5239 w (p - r) := fun n => by
  rw [coeff_sub]
  exact (aux_lem_490 hw _ _).trans (sup_le (hp n) (hr n))

theorem aux_lem_15293 {c : F} (hc : w c ≤ 1) : AuxNs5239 w (C c) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem poly_lem_72 : AuxNs5239 w (X : F[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem prod_mem_of_finset_lem_18 (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (z : ι → F)
    (hz : ∀ a, w (z a) ≤ 1) : AuxNs5239 w (∏ a ∈ s, (X - C (z a))) := by
  refine Finset.prod_induction _ (AuxNs5239 w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => poly_lem_72.aux_sym_60 hw (aux_lem_15293 (hz a))
  rw [← C_1]
  exact aux_lem_15293 (by simp)

variable {d : ℕ}

def polyFinsetSumDef_16 (z γ : Fin d → F) : F[X] := ∑ b, C (γ b) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))

theorem coeff_eq_lem_164 (z γ : Fin d → F) (i : Fin d) : AuxNs609.aux_sym_1606 z γ i = -(polyFinsetSumDef_16 z γ).coeff i := by
  unfold AuxNs609.aux_sym_1606 polyFinsetSumDef_16
  rw [coeff_neg]

theorem poly_finset_eq_lem_13 (z : Fin d → F) (b : Fin d) :
    (∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree = d - 1 := by
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)]
  simp [Finset.card_erase_of_mem]

theorem coeff_sum_eq_lem_33 (z γ : Fin d → F) : (polyFinsetSumDef_16 z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [polyFinsetSumDef_16, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, ← poly_finset_eq_lem_13 z b,
    (monic_prod_of_monic _ _ fun a _ => monic_X_sub_C (z a)).coeff_natDegree, mul_one]

theorem coeff_eq_zero_lem_39 (z γ : Fin d → F) {n : ℕ} (hn : d ≤ n) :
    (polyFinsetSumDef_16 z γ).coeff n = 0 := by
  rw [polyFinsetSumDef_16, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := b.pos
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [poly_finset_eq_lem_13]; omega), mul_zero]

theorem aux_lem_20363 {z γ : Fin d → F} (h : ∀ i, w (AuxNs609.aux_sym_1606 z γ i) ≤ 1) :
    AuxNs5239 w (polyFinsetSumDef_16 z γ) := fun n => by
  by_cases hn : n < d
  · have := h ⟨n, hn⟩
    rwa [coeff_eq_lem_164, w.map_neg] at this
  · rw [coeff_eq_zero_lem_39 z γ (not_lt.1 hn)]
    simp

theorem sum_prod_lem_12 (z γ : Fin d → F) (c : F) :
    polyFinsetSumDef_16 z (fun b => γ b * (z b - c)) =
      (X - C c) * polyFinsetSumDef_16 z γ - C (∑ b, γ b) * ∏ a, (X - C (z a)) := by
  simp only [polyFinsetSumDef_16, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

def aux_decl_587 (z β : Fin d → F) (U : Finset (Fin d)) (b : Fin d) : F := β b * ∏ c ∈ U, (z b - z c)

theorem of_finset_lem_337 (hw : IsNonarchimedean w) {z β : Fin d → F} (hz : ∀ a, w (z a) ≤ 1)
    (hβ : AuxNs5239 w (polyFinsetSumDef_16 z β)) (U : Finset (Fin d)) :
    AuxNs5239 w (polyFinsetSumDef_16 z (aux_decl_587 z β U)) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : aux_decl_587 z β ∅ = β := funext fun b => by simp [aux_decl_587]
    rw [e]
    exact hβ
  | insert c U hc ih =>
    have e : aux_decl_587 z β (insert c U) = fun b => aux_decl_587 z β U b * (z b - z c) := by
      funext b
      simp only [aux_decl_587, Finset.prod_insert hc]
      ring
    rw [e, sum_prod_lem_12, ← coeff_sum_eq_lem_33]
    exact ((poly_lem_72.aux_sym_60 hw (aux_lem_15293 (hz c))).mul hw ih).aux_sym_60 hw
      ((aux_lem_15293 (ih _)).mul hw (prod_mem_of_finset_lem_18 hw _ z hz))

theorem aux_le_lem_4740 (hw : IsNonarchimedean w) {x y : F} {m : ℝ} (hx : w x = m) (hy : w y < m) :
    m ≤ w (x + y) := by
  have h := hw (x + y) (-y)
  rw [add_neg_cancel_right, w.map_neg, hx] at h
  rcases le_sup_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

end AuxNs6643

open AuxNs6643 in
theorem aux_lem_7300 : AuxNs609.AuxNs6643 := by
  intro F _ w d q z β hw hq hn hz hs hβ a
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have aux_sym_2439 : 0 < q := one_pos.trans hq
  have aux_sym_7333 : 0 < w (β a) := aux_sym_2439.trans_le hM
  set U := Finset.univ.filter (fun c => ¬ w (z c - z a) < 1) with hU
  set N := Finset.univ.filter (fun b => w (z b - z a) < 1) with hN
  have hint : w (∑ b, aux_decl_587 z β U b) ≤ 1 := by
    rw [← coeff_sum_eq_lem_33]
    exact of_finset_lem_337 hw hz (aux_lem_20363 hs) U _
  have hsupp : ∑ b, aux_decl_587 z β U b = ∑ b ∈ N, aux_decl_587 z β U b := by
    rw [hN, Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((aux_lem_490 hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]
    exact not_lt.1 hc'
  have h_step_1806 : ∀ b ∈ N, w (aux_decl_587 z β U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : aux_decl_587 z β U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [aux_decl_587]
      ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul]
      calc w (β b - β a) * w (∏ c ∈ U, (z b - z c)) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left (prod_le_of_finset_lem_2 _ _ fun c _ =>
              (aux_lem_490 hw _ _).trans (sup_le (hz b) (hz c))) (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right aux_sym_2439 hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        prod_le_of_finset_lem_21 hw U _ _ (w.nonneg _)
          (fun c _ => (aux_lem_490 hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (aux_lem_490 hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' aux_sym_7333
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [hN]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, aux_decl_587 z β U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (aux_decl_587 z β U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h_step_7688 : w (β a) ≤ w (∑ b, aux_decl_587 z β U b) := by
    rw [hsupp, hsplit]
    refine aux_le_lem_4740 hw ?_ (sum_lt_lem_25 hw _ _ aux_sym_7333 h_step_1806)
    rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
  linarith

end aux_sym_4781.aux_sym_2335.AuxNs609
