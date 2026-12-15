import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2264

section Place

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64) (P : Place k F)
include hC

theorem val_eq_zero_lem_10 {a : F} (ha : P.suppSumProdDef 0 a) (core_arithmetic_eq_lem_15176 : P.val a ≠ 0) : a ≠ 0 ∧ P.nat_deg_exists_lem a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_lem_15176 ((P.matrix_linear_iff_lem_4 hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.core_arithmetic_iff_lem_16 hC ha0 ha).mp core_arithmetic_eq_lem_15176⟩

theorem artin_galois_eq_lem_1070 {a a' : F} (ha : P.suppSumProdDef 0 a) (ha' : P.suppSumProdDef 0 a') : P.suppSumProdDef 0 (a * a') := by
  simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ha ha'

theorem artin_galois_eq_lem_9142 {x x' a1 a2 : F} (e : k) (hx : P.suppSumProdDef 0 x) (hx' : P.suppSumProdDef 0 x') (h1 : P.suppSumProdDef 0 a1)
    (h2 : P.suppSumProdDef 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.artinGaloisDef_482 k F P 0
  have g1 := artin_galois_eq_lem_1070 hC P hx h1
  have g2 := artin_galois_eq_lem_1070 hC P hx' h2
  have ge := P.artin_galois_eq_lem_1500 hC.val_fld_270 e
  rw [P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hA _ _ ge g1) g2,
    P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ge g1,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816,
    P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hx h1,
    P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hx' h2]

theorem artin_galois_eq_lem_8204 {x x' : F} {r : k} (hx : P.suppSumProdDef 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (core_arithmetic_eq_lem_15176 : P.val x ≠ 0) (hsub : P.nat_deg_exists_lem (x - algebraMap k F (P.val x)) = 1) :
    P.nat_deg_exists_lem (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  obtain ⟨hx0, hxo⟩ := val_eq_zero_lem_10 hC P hx core_arithmetic_eq_lem_15176
  have IsSumExistsPred28 : ∀ s : k, P.suppSumProdDef 0 (x - algebraMap k F s) := fun s =>
    P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hx (P.artin_galois_eq_lem_1500 hC.val_fld_270 s)
  have zmodDef_48 : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.artin_galois_mem_lem_14 hC hx (P.artin_galois_eq_lem_1500 hC.val_fld_270 s),
      P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
  have h_step_hyp_30152 : ∀ s : k, P.nat_deg_exists_lem (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (val_eq_zero_lem_10 hC P (IsSumExistsPred28 s) (by rw [zmodDef_48]; exact sub_ne_zero.mpr h)).2
  have coeff_ne_zero_of_val_lem : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := h_step_hyp_30152 s
      rw [ite_eq_left hs, h, P.artin_galois_eq_zero_lem_4] at h1
      exact absurd h1 (by norm_num)
    · exact (val_eq_zero_lem_10 hC P (IsSumExistsPred28 s) (by rw [zmodDef_48]; exact sub_ne_zero.mpr hs)).1 h
  have mvpoly_poly_tot_deg_le_lem_206 : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at mvpoly_poly_tot_deg_le_lem_206
    exact mul_ne_zero (coeff_ne_zero_of_val_lem r) (coeff_ne_zero_of_val_lem (-r)) mvpoly_poly_tot_deg_le_lem_206.symm
  have key := congrArg P.nat_deg_exists_lem mvpoly_poly_tot_deg_le_lem_206
  rw [hC.val_eq_lem_308 k F P _ _ hx0 hdiff, hC.val_eq_lem_308 k F P _ _ (coeff_ne_zero_of_val_lem r) (coeff_ne_zero_of_val_lem (-r)), hxo, h_step_hyp_30152, h_step_hyp_30152,
    zero_add] at key
  rw [key]
  have h_eq_hyp_2206 : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) h_eq_hyp_2206
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem artin_galois_eq_lem_202 (X : Frame k F) {x x' a : F} {s : k} (hx : P.suppSumProdDef 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.nat_deg_exists_lem (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.suppSumProdDef 0 a) :
    2 * s ^ 2 * X.tensor_liouville_le_lem_2 P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have h_step_hyp_21172 : z ≠ 0 := fun h => by
    rw [h, P.artin_galois_eq_zero_lem_4] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := val_eq_zero_lem_10 hC P hx (by rw [hxs]; exact hs)
  have hw : P.suppSumProdDef 0 (x + algebraMap k F s) := hC.artinGaloisDef_482 k F P 0 _ _ hx (P.artin_galois_eq_lem_1500 hC.val_fld_270 s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hx (P.artin_galois_eq_lem_1500 hC.val_fld_270 s),
      P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := val_eq_zero_lem_10 hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have mvpoly_poly_tot_deg_le_lem_206 : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, mvpoly_poly_tot_deg_le_lem_206]
    field_simp
  have h_step_hyp_59630 : P.suppSumProdDef (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.nat_deg_exists_lem a := (P.matrix_linear_iff_lem_570 ha0).mp ha
      rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 h_step_hyp_21172) hw0),
        hC.val_eq_lem_308 k F P _ _ ha0 hD0, hC.val_eq_lem_308 k F P _ _ (mul_ne_zero hx0 h_step_hyp_21172) hw0,
        hC.val_eq_lem_308 k F P _ _ hx0 h_step_hyp_21172, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.val_fld_2530 k F X P z _ hsub h_step_hyp_59630, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.nat_deg_exists_lem (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.val_eq_lem_308 k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.polynomial_rings_mem_lem_6 hC ha (mul_ne_zero hx0 hw0) h2,
    P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hx hw, hxs, hwv]
  field_simp

end Place

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : Place Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.suppSumProdDef 0 a ∧ y'.suppSumProdDef 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (h_eq_hyp_5250 : x ∈ O) (h_mem_hyp_2454 : x' ∈ O)
  (core_arithmetic_eq_lem_15176 : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176

theorem val_prod_le_lem {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, h_val_hyp_28⟩ := core_arithmetic_eq_lem_15176
  constructor
  · rw [artin_galois_eq_lem_9142 hC y e (hO x h_eq_hyp_5250).1 (hO x' h_mem_hyp_2454).1 (hO a1 h1).1 (hO a2 h2).1, hv1, h_log_le_hyp_782]
  · rw [artin_galois_eq_lem_9142 hC y' e (hO x h_eq_hyp_5250).2.1 (hO x' h_mem_hyp_2454).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, matrix_linear_eq_lem_4296, h_val_hyp_28]
    ring

theorem artin_galois_le_lem_1828 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := val_prod_le_lem hC b hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, mvpoly_poly_eq_lem_1986, h_le_hyp_13800⟩ := hO a1 h1
  obtain ⟨-, -, polynomial_rings_eq_lem_4406, h_eq_hyp_4788⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ mvpoly_poly_eq_lem_1986 h_le_hyp_13800) (Valuation.map_add_le _ polynomial_rings_eq_lem_4406 h_eq_hyp_4788)

theorem log_card_sum_le_lem_2 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := val_prod_le_lem hC b hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (artin_galois_le_lem_1828 hC b hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 hsplit ‹_›) (by simp)

theorem artin_galois_iff_lem_838 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (matrix_linear_le_lem_250 : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := log_card_sum_le_lem_2 hC b hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := log_card_sum_le_lem_2 hC b hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have norm_le_lem_480 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), matrix_linear_le_lem_250 _ h2 _ (hmul _ h_eq_hyp_5250 _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ norm_le_lem_480]
    linear_combination -hk

end Ring

end ArtinGaloisNs2264

open ArtinGaloisNs2264 in
theorem artin_galois_eq_lem_6752 : IsMatrixLinearEqPred1066 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.polynomial_rings_mem_of_has_deriv_deriv_lem
  have : CharZero Ω := MatrixLinearNs232.val_fld_5046 (F := F)
  have : CharZero L := hB.char
  have absDef_164 : IsModel X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨val_fld_1804, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, h_step_hyp_24366, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.matrix_linear_eq_lem_3368 β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.polynomial_rings_ne_zero_lem_2 c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have h_lt_hyp_1542 : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have h_lt_hyp_2210 : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have h_step_hyp_41694 : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right h_lt_hyp_1542 h_lt_hyp_2210
  have h_eq_hyp_5250 : M.par β ∈ M.CoreArithmeticNs16 β := (hpre.par β).1
  have h_mem_hyp_2454 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := M.artin_galois_iff_lem_772 β ▸ (hpre.par (S.matrix_linear_eq_lem_3368 β)).1
  have hvx : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.matrix_linear_eq_lem_3368 β).1) hc
    rw [Valuation.map_mul, h_step_hyp_24366, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.CoreArithmeticNs2922 b.1 β s := fun s hs =>
    ⟨hs ▸ h_lt_hyp_2210, fun _ => hvx ▸ hs ▸ h_step_hyp_41694⟩
  obtain ⟨y, ⟨hy, hyv⟩, h_step_hyp_306⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', h_step_hyp_30122⟩, h_step_hyp_4782⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have h_eq_hyp_2206 : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : Place Ω F, M.Over y'' β → ∀ a ∈ M.CoreArithmeticNs16 β, b.1 (y''.val a) ≤ 1 := by
    intro y'' h_step_hyp_26576 a ha
    have h := (absDef_164.value β a ha).2 y'' h_step_hyp_26576
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.artin_galois_exists_lem_4 _)
  have hO : ∀ a ∈ M.CoreArithmeticNs16 β, y.suppSumProdDef 0 a ∧ y'.suppSumProdDef 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have h_step_hyp_55732 : ∀ y'' : Place Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.matrix_linear_eq_lem_3368 β)) = r ^ 2 := by
    intro y'' h_step_hyp_26576
    rw [← y''.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h_eq_hyp_5250.1 y'' h_step_hyp_26576) (h_mem_hyp_2454.1 y'' h_step_hyp_26576), hc,
      y''.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
  have core_arithmetic_eq_lem_15176 : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.matrix_linear_eq_lem_3368 β)) = r ∧
      y'.val (M.par (S.matrix_linear_eq_lem_3368 β)) = -r := by
    refine ⟨hyv, h_step_hyp_30122, ?_, ?_⟩
    · have h := h_step_hyp_55732 y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := h_step_hyp_55732 y' hy'
      rw [h_step_hyp_30122] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => h_eq_hyp_2206 (hyv.symm.trans (h ▸ h_step_hyp_30122)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' h_step_hyp_26576
    obtain ⟨hm, hsub⟩ := val_fld_1804 y'' h_step_hyp_26576
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [artin_galois_eq_lem_8204 hC y'' (h_eq_hyp_5250.1 y'' h_step_hyp_26576) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (h_step_hyp_306 y'' ⟨h_step_hyp_26576, h⟩)
        · exact Or.inr (h_step_hyp_4782 y'' ⟨h_step_hyp_26576, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr h_step_hyp_30122
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.core_arithmetic_le_lem_50 (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact artin_galois_iff_lem_838 hC b.1 hO h_eq_hyp_5250 h_mem_hyp_2454 core_arithmetic_eq_lem_15176 hsplit (fun e he => M.core_arithmetic_mem_lem_1034 hC hpre.toCoreArithmeticNs1792 β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' h_step_hyp_26576 a ha
    rw [ComplexAnalyticNs64.gen, ite_eq_left hβ]
    rcases h_step_hyp_26576 with rfl | h_step_hyp_26576
    · have h := artin_galois_eq_lem_202 hC y'' X (h_eq_hyp_5250.1 y'' hy) hyv hr0 (by have := (val_fld_1804 y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at h_step_hyp_26576
      subst h_step_hyp_26576
      have h := artin_galois_eq_lem_202 hC y'' X (h_eq_hyp_5250.1 y'' hy') h_step_hyp_30122 (neg_ne_zero.mpr hr0)
        (by have := (val_fld_1804 y'' hy').2; rwa [h_step_hyp_30122] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end Arithmetic2.Parshin.ArtinGaloisNs2
