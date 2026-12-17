import Proofs.NumberField.NumberFieldPlaceMvpoly138
import Proofs.NumberField.NumberFieldPlaceMatrixLe59
import Proofs.NumberField.NumberFieldPlaceMvpoly144
import Proofs.MvPolynomial.MvpolyMatrixDetLe31
import Proofs.NumberField.NumberFieldMvpolyMatrix114
import Proofs.NumberField.NumberFieldPlaceMatrixMono4
import Proofs.NumberField.NumberFieldMvpolyMatrixLe47
import Proofs.NumberField.NumberFieldPlaceMatrixLe62
import Proofs.NumberField.NumberFieldPlaceMatrixLe60
import Proofs.NumberField.NumberFieldPlaceMatrixEq23
import Proofs.NumberField.NumberFieldMvpolyFinrankLe68
import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.AuxNs1036.AuxNs6737.AuxNs2209
open aux_sym_4157 (ht)

private theorem le_of_number_field_place_lem_13 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {aux_sym_6518 : InfinitePlace F → AuxNs38 ι}
    {κ₁ : FinitePlace F → AuxNs38 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (aux_sym_6518 v).e l → v (x l) ≤ 1) ∧ ((aux_sym_6518 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact aux_le_lem_6690 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem le_of_number_field_place_lem_10 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {aux_sym_6518 : InfinitePlace F → AuxNs38 ι}
    {κ₁ : FinitePlace F → AuxNs38 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : placeFinrankLogDef_5 K D W x J u aux_sym_6518 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact aux_le_lem_6690 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact aux_le_lem_6690 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem finrank_eq_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem aux_lem_14717 : numberFieldPlaceFinrankDef_2 := by
  intro F ι φ _ _ _ _ K D W x J u aux_sym_6518 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := eq_of_place_lem_60 (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using le_of_number_field_place_lem_13 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using le_of_number_field_place_lem_10 hx hK w l₁)
  rw [key, finrank_eq_of_number_field_lem_5]
  exact le_of_eq (by ring)

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_32256 : AuxNs6737 :=
  aux_lem_19204 aux_lem_19071 aux_lem_2395 aux_lem_24076 aux_lem_14770 aux_lem_13095
    (aux_lem_24064 aux_lem_1945 aux_lem_16124 aux_lem_3793 aux_lem_23121
        aux_lem_19944 aux_lem_14356
      aux_lem_3449 aux_lem_18260 aux_lem_16983 aux_lem_6280 aux_lem_8288
      (fun _ => aux_lem_6008) (fun _ => aux_lem_24994) aux_lem_7344 aux_lem_20673 aux_lem_28596
          aux_lem_14717)

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108 aux_sym_5167.One
open aux_sym_4157 (ht)

namespace AuxNs4864

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_2100 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => aux_sym_6339 (c i)]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_sym_7553 {σ : Type} {r : ℕ} {𝓛 : AuxNs455 σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.AuxNs32 g) :
    𝓛.AuxNs32 g' :=
  ⟨hL.1.trans h, fun i => aux_sym_6714 h (hL.2.1 i), fun i => aux_sym_6714 h (hL.2.2 i)⟩

theorem of_number_field_lem_37 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (aux_sym_9449 : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : mvpolyDef_257 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using aux_sym_9449⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem aux_sym_2026 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : matrixDetLogDef x V G) (hfin : ∀ w, auxDef_12480 w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with h_step_50861
  have h_step_34010 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have h_step_41006 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := h_step_34010.trans h_step_41006
  have h_step_42741 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_step_30417 : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have h_step_50490 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have aux_sym_6395 : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [aux_sym_6395]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [aux_sym_6395, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos h_step_30417
          · exact h_step_50490 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_27925 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have aux_sym_5417 : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem aux_le_lem_5495 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ aux_sym_471 d ∧ d + 1 ≤ aux_sym_471 d := by
  have h1 : (d + 3) ^ 6 ≤ aux_sym_471 d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem aux_le_lem_2426 (d L : ℕ) : aux_sym_471 d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have h_step_21241 : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc aux_sym_471 d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem aux_le_lem_5868 (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem aux_le_lem_8922 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : auxDef_4299 K k L s ≤
    auxDef_4299 K k L s' := by
  unfold auxDef_4299
  gcongr

theorem aux_le_lem_4073 (K k L s : ℕ) : k * (K + 1) ≤ auxDef_4299 (K ^ 3) k L s := by
  unfold auxDef_4299
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem aux_le_lem_7458 {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sum_le_of_card_lem {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (aux_sym_2784 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast aux_sym_2784
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have h_step_8519 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have aux_sym_4786 : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem aux_lem_15988 {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have h_step_6520 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end AuxNs4864

open AuxNs4864 in
theorem aux_lem_22236 : AuxNs4864 := by
  intro aux_sym_9614 h_step_26971 h_step_39657 h_step_10155 aux_sym_10652 h_step_34840 h_step_19722 h_step_52900 k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize h_step_37160 hs hL
      h_step_36500 M g h_step_34892
  have hM : M = auxDef_4299 (aux_sym_471 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = aux_sym_217 d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨aux_sym_2784, hSd⟩ := aux_le_lem_5495 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((h_step_26971 d).2.2 (aux_sym_6031 d) (h_step_26971 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have h_step_23650 : 1 ≤ aux_decl_136 c := aux_le_lem_2100 c
  by_cases hz : ∃ i, aux_sym_10132 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact of_number_field_lem_37 (aux_sym_10132 k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have aux_sym_2854 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_step_17377 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, aux_sym_6589⟩ := h_step_39657 k d 𝓛 c (aux_sym_10132 k d x₀) h_step_37160
  obtain ⟨N, ξ, hN, hξ, h_step_9445⟩ := h_step_19722 d
  have h_step_49971 := aux_le_lem_2426 d L
  generalize aux_sym_471 d = S at *
  rcases h_step_10155 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (aux_sym_10132 k d x₀) v ξ le_rfl
    (aux_sym_7553 (aux_sym_2854.trans h_step_17377) hsize) h_step_37160 aux_sym_6589
    (fun i => aux_sym_6714 (h_step_49971.trans h_step_17377) (hξ i)) with hrel | h_step_47011
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, h_step_9654, c', x, V, A, f, hr, hsr, -, hsize', hc', h_step_31185, -, hf, hP⟩ :=
    aux_sym_10652 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (aux_sym_10132 k d x₀) v ξ (by omega) h_step_49971
      (aux_sym_7553 aux_sym_2854 hsize) h_step_37160 aux_sym_6589 hξ hz
  have aux_sym_4289 : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_step_24407 : auxDef_4299 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ aux_le_lem_8922 _ _ _ aux_sym_4289
  have h_step_29876 : ((2 ^ 2 ^ auxDef_4299 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (aux_decl_136 c' + numberFieldFinrankLogDef_10 (2 ^ auxDef_4299 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ h_step_34892
    have h1 := ((aux_sym_9614 k).2 (2 ^ auxDef_4299 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have aux_sym_5406 : 2 ^ 2 ^ auxDef_4299 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_step_24407)
    have aux_sym_9897 := ((aux_sym_9614 k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h_step_24407)
    exact mul_le_mul (by exact_mod_cast aux_sym_5406) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have aux_sym_5952 : (M : ℝ) + 1 ≤ ht x₀ := by
    have h_step_35358 := ((aux_sym_9614 k).2 (2 ^ M)).1
    have h_step_12367 : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast h_step_12367
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (aux_decl_136 c + numberFieldFinrankLogDef_10 (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this h_step_34892
    linarith
  have h_step_10169 : 𝓛.s + r ≤ 2 * S := by omega
  have h_step_43677 : 𝓛.s + r ≤ S ^ 3 := h_step_10169.trans (aux_le_lem_7458 (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sum_le_of_card_lem _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) aux_sym_2784
        (by simpa using h_step_10169) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (h_step_34840 k F d x₀ hd).2 _ P hPb
  have aux_sym_969 : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, h_step_53087, h_step_32395⟩ := h_step_52900 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r h_step_9654 c' x V A
    (ht x₀) (by omega) aux_sym_969 hs hr h_step_43677 (aux_sym_7553 (aux_le_lem_5868 d L) hsize') h_step_31185 h_step_29876 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, aux_sym_1391⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, aux_sym_6589.1] at h1
    exact aux_sym_1391 h1
  have h_step_36436 : mvpolyPowerSeriesMatrixDef_3 ξ (aux_sym_10132 k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, h_step_41139⟩ := h_step_47011 (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, h_step_41139⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have aux_sym_10077 : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (aux_sym_10132 k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have h_step_28795 := aux_sym_2026 _ _ hX (h_step_9445 k F x₀ 1 v₁ hd hx0 hx1 hli h_step_36436) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := h_step_53087 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, aux_sym_10077 i] at h
    exact h) (fun w i => by
    have h := h_step_32395 w (f i)
    rw [(hf i).1, aux_sym_10077 i] at h
    exact h)
  have h_step_24474 : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ aux_le_lem_4073 S (2 * (n + 2)) _ d
  exact aux_lem_15988 h_step_36500 h_step_28795 h_step_24474 aux_sym_5952

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391

theorem aux_lem_13939 : auxDef_5962 := by
  intro aux_sym_8186 d b
  have h := ((aux_sym_8186 d).2.2 (aux_sym_6031 d) (aux_sym_8186 d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end aux_sym_5167.AuxNs1036

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391

theorem aux_lem_17987 : auxDef_3378 := by
  intro aux_sym_8186 d b b' h
  exact ((aux_sym_8186 d).1.1.iterate (9 ^ 3)) h

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

private theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem aux_lem_25356 : numberFieldFinrankLogDef_11 := by
  intro F _ _ n x₀ Y h_step_33655 aux_sym_6589
  have hS : 0 ≤ finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (le_of_number_field_lem_37 x₀) (div_nonneg (log_le_lem_384 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold aux_sym_5624 numberFieldFinrankLogDef_102
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end aux_sym_5167.AuxNs1036

end
