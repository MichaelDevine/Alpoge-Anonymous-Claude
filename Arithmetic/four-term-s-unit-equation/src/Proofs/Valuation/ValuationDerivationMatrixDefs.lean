import Proofs.Valuation.ValuationDerivationList

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 AuxNs1900

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : aux_sym_348 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure AuxNs4419 : Prop where
  pt : aux_sym_3628 E u θ η S.aux_sym_6643 1
  hz : S.aux_sym_6643 (1 ^ 7 * aux_sym_1100 E u θ) ≤ S.aux_sym_6643 8
  fr : ∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.aux_sym_6643.valuationSubring
  hH : ∀ d, S.aux_sym_6643 (aux_sym_198 E (S.δ d) (q d) (aux_sym_157 u 0) (aux_sym_157 u 1)) < 1 ∧ S.aux_sym_6643 (aux_sym_198 E (S.δ d) (q d) (aux_sym_157 u 1) (aux_sym_157 u 2)) < 1
  aux_sym_1771 : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.aux_sym_6643 (u j / u i - ι c) < 1
omit [CharZero F] in
theorem aux_eq_lem_12961 {x : F} (h : S.aux_sym_6643 x = 1) : aux_sym_4713 S x⁻¹ * aux_sym_4713 S x = 1 := by
  rw [← aux_eq_lem_8291 (aux_lem_26548 h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, aux_eq_lem_8509]
omit [CharZero F] in
theorem aux_lem_16686 (hu : ∀ i, u i ≠ 0) : ∀ m, aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 =
    aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_157 (aux_sym_130 m u) 1 * aux_sym_157 (aux_sym_130 m u) 2 * aux_sym_157 u (aux_sym_130 m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine aux_decl_324 ?_ ?_ ?_ ?_ <;> simp only [aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_157, id] <;> field_simp
namespace AuxNs4419
variable (h : AuxNs4419 E S u θ η q)
include h
omit [CharZero F] in
theorem aux_sym_2812 (i : Fin 4) (hi : i ≠ 3) : aux_sym_4713 S (θ i - θ 3) ∈ aux_sym_2745 S := by
  obtain ⟨c, e⟩ := h.aux_sym_1771 i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem aux_sym_8244 : aux_sym_4713 S (aux_sym_157 u 3) = 1 := by
  rw [aux_sym_157, neg_div, div_self (h.pt.ne 3), ← zero_sub, aux_eq_lem_567 (zero_mem _) (one_mem _), aux_sym_9309, aux_eq_lem_8509]
  c2 (aux_lem_13768 (S := S)), (aux_lem_13768 (S := S))
omit [CharZero F] in
theorem aux_sym_10798 {z : AuxNs3910 S} (aux_sym_3994 : ∀ i, i ≠ 3 → aux_sym_4713 S (θ i - θ 3) ≠ 0 ∧ aux_sym_4713 S (aux_sym_157 u i) = 1 + aux_sym_4713 S (θ i - θ 3) * z) :
    z ∉ aux_sym_2745 S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (aux_sym_112 h.pt).1
  have c : ∀ i, aux_sym_4713 S (aux_sym_157 u i) ∈ aux_sym_2745 S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.aux_sym_8244]; exact one_mem _
    · rw [(aux_sym_3994 i hi).2]; exact add_mem (one_mem _) (mul_mem (h.aux_sym_2812 i hi) hz)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (aux_eq_lem_12961 (u1 i)), ← aux_eq_lem_8291 (u1 j).le (aux_lem_26548 (u1 i))] at aux_sym_5555
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = aux_sym_157 u j * (aux_sym_157 u i)⁻¹ by simp only [aux_sym_157]; field_simp]
  exact (aux_iff_lem_1374 (aux_lem_563 (u1 j).le (aux_lem_26548 (u1 i))) aux_sym_5336).1 aux_sym_5555.symm
theorem aux_sym_1895 {Y : Γ} (d : S.Dir) (h2 : S.aux_sym_6643 2 ≤ Y) (hL : S.aux_sym_6643 (AuxStruct291 E u θ η (S.δ d)) ≤ Y) :
    S.aux_sym_6643 (aux_sym_7019 E u θ η (S.δ d) 1) ≤ Y ∧ S.aux_sym_6643 (aux_sym_5372 E u θ η (S.δ d) - AuxStruct291 E u θ η (S.δ d)) < Y := by
  have a : S.aux_sym_6643 (aux_sym_7019 E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : aux_sym_7019 E u θ η (S.δ d) 1 ≠ 0 := S.aux_sym_6643.ne_zero_iff.1 p.ne'
    have aux_sym_10448 : ∀ {x}, S.aux_sym_6643 x ≤ Y → S.aux_sym_6643 (x * (aux_sym_7019 E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, aux_sym_3994⟩ := aux_sym_215 h.pt
    have := aux_sym_9348 (k := fun i => ι (k i)) (aux_lem_32320 S d) (aux_lem_13824 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 aux_sym_3994 (aux_sym_10448 h2).le
      (aux_sym_10448 hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [aux_eq_zero_lem_1636 (aux_sym_10448 h2), aux_eq_zero_lem_1636 (aux_sym_10448 hL), mul_inv_cancel₀ n, aux_eq_lem_8509] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.aux_sym_10798 aux_sym_3994 (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (aux_sym_3994 0 (by decide)).1
      (aux_sym_3994 1 (by decide)).1) (aux_sym_3994 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := aux_eq_lem_12848 (η := η) (aux_lem_13824 S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.aux_sym_6643.map_add_le ((aux_sym_8340 hr e).trans h2) ((aux_sym_8340 ((aux_sym_112 h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.aux_decl_362, mul_one] at b
  obtain ⟨g, hg, eg⟩ := aux_lem_13051 h.pt.aux_sym_6909
  refine ⟨a, (aux_sym_8340 (y := 2 * aux_sym_7019 E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.aux_sym_1090 h.hz).le hg) h.pt.aux_sym_6329)
    (by rw [aux_sym_5372]; linear_combination aux_sym_10006 E u * aux_sym_7019 E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.aux_sym_6643.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem aux_sym_4775 (d : S.Dir) : S.w d (aux_sym_2033 E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (aux_sym_157 u i) / aux_sym_157 u i ^ 2) ≤ 1 ∧ aux_sym_2701 E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.aux_sym_1771 i
    refine ⟨?_, (aux_sym_3679 S d (((aux_sym_8753 i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.toAuxStruct54.aux_sym_6713 i))) 2)]
      exact (h.fr d).bound _
    · rw [e, alg_hom_eq_lem_27, ← e]; exact (h.pt.un i 3 hi).le
  have H := aux_lt_lem_1175 S d aux_lem_10182 (h.hH d).1
  rw [aux_sym_198, h.pt.toAuxStruct54.aux_sym_3928, h.pt.toAuxStruct54.aux_sym_3928] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, aux_sym_6438⟩ := a 1 (by decide)
  have := h.pt.toAuxStruct54.aux_sym_6713 0; have := h.pt.toAuxStruct54.aux_sym_6713 1
  refine aux_sym_8340 (r := aux_sym_6426.aux_sym_4775 E (S.δ d) (aux_sym_157 u 0) (aux_sym_157 u 1)) (aux_lem_23187 ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem aux_sym_6438 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 aux_sym_6438))))) ?_
  simp only [aux_sym_2033, aux_sym_6426.aux_sym_4775, symbol, h.pt.toAuxStruct54.aux_sym_4126]
  field_simp
theorem exit (cm : auxDef_7427 S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.aux_sym_6643.valuationSubring) (hL : L ∈ S.aux_sym_6643.valuationSubring)
    (h0 : S.aux_sym_6643 (2 * ι y) = 1 ∨ S.aux_sym_6643 L = 1) (hl : ∀ d, S.aux_sym_6643 (AuxStruct291 E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (aux_sym_157 u i) = 1) → S.w d L ≤ 1 ∧ S.w d (aux_sym_7019 E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4) ≤ S.w d (aux_sym_157 u j) ^ 4) :
    ∃ d i, S.w d (aux_sym_157 u i) < 1 ∧ (∀ j, S.w d (aux_sym_157 u j) ≤ 1) ∧ 1 ≤ S.w d (aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4) := by
  obtain ⟨u1, aux_sym_8753⟩ := aux_sym_112 h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, aux_sym_3994⟩ := aux_sym_215 h.pt
  have two := aux_lem_13768 (S := S)
  have aux_sym_6713 : aux_sym_157 u 0 ∈ S.aux_sym_6643.valuationSubring := (u1 0).le
  have g1 : aux_sym_157 u 1 ∈ S.aux_sym_6643.valuationSubring := (u1 1).le
  have g2 : aux_sym_157 u 2 ∈ S.aux_sym_6643.valuationSubring := (u1 2).le
  have h_step_21536 : aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4 ∈ S.aux_sym_6643.valuationSubring := by vr
  have aux_sym_9042 : ∀ d i, val d (aux_sym_4713 S (aux_sym_157 u i)) = S.w d (aux_sym_157 u i) := fun d i => aux_eq_lem_9742 d (u1 i)
  have c0 : aux_sym_4713 S (θ 0 - θ 3) ∈ (toAuxStruct114 cm).C := h.aux_sym_2812 0 (by decide)
  have c1 : aux_sym_4713 S (θ 1 - θ 3) ∈ (toAuxStruct114 cm).C := h.aux_sym_2812 1 (by decide)
  have aux_sym_10146 : aux_sym_4713 S (θ 2 - θ 3) ∈ (toAuxStruct114 cm).C := h.aux_sym_2812 2 (by decide)
  have aux_sym_1371 : aux_sym_4713 S (2 * ι y) ∈ (toAuxStruct114 cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have aux_sym_3549 : ∀ i, aux_sym_4713 S (ι (k i)) ∈ (toAuxStruct114 cm).C := fun i => by
    by_cases c : S.aux_sym_6643 (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [aux_sym_4713, dif_neg c]; exact zero_mem _]
  have aux_sym_8122 : ∀ d j, S.w d (aux_sym_157 u j) ≤ max 1 (val d z) := fun d j => by
    rw [← aux_sym_9042]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.aux_sym_8244, map_one]; exact le_max_left _ _
    · have c : aux_sym_4713 S (θ j - θ 3) ∈ (toAuxStruct114 cm).C := h.aux_sym_2812 j hj
      rw [(aux_sym_3994 j hj).2, ← pow_one (max _ _)]
      exact (show (toAuxStruct114 cm).H z 1 (1 + aux_sym_4713 S (θ j - θ 3) * z) by hh) d
  have aux_sym_8077 : aux_sym_4713 S (aux_sym_10006 E u)⁻¹ * (aux_sym_4713 S (θ 0 - θ 3) * aux_sym_4713 S (θ 1 - θ 3) * aux_sym_4713 S (θ 2 - θ 3)) = 1 := by
    have aux_sym_9003 : aux_sym_2701 E u 1 3 ∈ S.aux_sym_6643.valuationSubring := h.pt.aux_decl_362.le
    have aux_sym_6212 : aux_sym_2701 E u 2 3 ∈ S.aux_sym_6643.valuationSubring := h.pt.aux_sym_8407.le
    have aux_sym_1238 : aux_sym_10006 E u ∈ S.aux_sym_6643.valuationSubring := (h.pt.aux_sym_1090 h.hz).le
    have a := aux_eq_zero_lem_1636 ((h.pt.aux_sym_2850 h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [aux_sym_6940, aux_eq_lem_567, aux_eq_lem_16047, aux_decl_461, aux_eq_zero_lem_328, aux_sym_9309, aux_eq_lem_8509] at a
    rw [(aux_sym_8753 1 (by decide)).2.2, (aux_sym_8753 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, aux_eq_lem_12961 (h.pt.aux_sym_1090 h.hz) + aux_sym_4713 S (aux_sym_10006 E u)⁻¹ * a
  have aux_sym_1186 := right_ne_zero_of_mul (aux_sym_8077.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, aux_sym_8407, aux_sym_6691⟩ := aux_lt_lem_887 (G := toAuxStruct114 cm) (P := aux_sym_4713 S (aux_sym_157 u 0 * aux_sym_157 u 1 * aux_sym_157 u 2 * L ^ 4))
    (t := ![aux_sym_4713 S (θ 0 - θ 3), aux_sym_4713 S (θ 1 - θ 3), aux_sym_4713 S (θ 2 - θ 3)]) (h.aux_sym_10798 aux_sym_3994)
    (three ⟨c0, (aux_sym_3994 0 (by decide)).1⟩ ⟨c1, (aux_sym_3994 1 (by decide)).1⟩ ⟨aux_sym_10146, (aux_sym_3994 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem aux_sym_1371 (mul_mem (mul_mem c0 c1) aux_sym_10146)) (add_mem (add_mem (aux_sym_3549 0) (aux_sym_3549 1)) (aux_sym_3549 2))) 4)
    (mul_mem (pow_mem aux_sym_1371 2) (pow_mem (mul_mem (mul_mem c0 c1) aux_sym_10146) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((aux_le_lem_7040 d h_step_21536).trans hj).trans (pow_le_pow_left' (aux_sym_8122 d j) 4))
    (by
      by_cases c : aux_sym_4713 S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((aux_lem_12473 h_step_21536).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((aux_lem_12473 h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 aux_sym_1186)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have aux_sym_5336 : ∀ {x}, x ∈ (toAuxStruct114 cm).C → x ∈ (val d).valuationSubring := fun c => (toAuxStruct114 cm).const d _ c
      have un : ∀ i, S.w d (aux_sym_157 u i) = 1 := fun i => by
        rw [← aux_sym_9042]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.aux_sym_8244, map_one]
        · rw [(aux_sym_3994 i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (aux_sym_5336 (h.aux_sym_2812 i hi))
      have aux_sym_5555 : ∀ {x}, S.w d x ≤ 1 → aux_sym_4713 S x ∈ (val d).valuationSubring := fun c => (aux_le_lem_7040 d (aux_sym_7842 S d aux_lem_10182 c)).trans c
      have aux_sym_2277 := S.aux_sym_6643.map_add_le (hl d).le hL
      rw [sub_add_cancel] at aux_sym_2277
      have sc := aux_sym_9348 (k := fun i => ι (k i)) (aux_lem_32320 S d) (aux_lem_13824 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 aux_sym_3994 h2 aux_sym_2277
        (aux_sym_7842 S d aux_lem_10182 (hA d un).2)
      rw [(aux_iff_lem_1374 aux_sym_2277 hL).2 (hl d)] at sc
      have m1 := aux_sym_5555 (hA d un).1
      have aux_sym_1112 := aux_sym_5555 (hA d un).2
      have aux_sym_9946 := aux_sym_5555 (x := q d (aux_sym_157 u 1) * (aux_sym_157 u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (aux_lem_26548 (un 1)) 2))
      have aux_sym_3185 := aux_sym_5336 c1; have aux_sym_8362 := aux_sym_5336 aux_sym_10146; have aux_sym_4723 := aux_sym_5336 aux_sym_1371
      have aux_sym_6905 := aux_sym_5336 (aux_sym_3549 0); have aux_sym_9427 := aux_sym_5336 (aux_sym_3549 1); have aux_sym_5558 := aux_sym_5336 (aux_sym_3549 2)
      have aux_sym_7331 : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (aux_sym_3994 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, aux_eq_lem_16047 (by vr) (by vr), aux_eq_lem_16047 (by vr) g2, aux_eq_lem_16047 aux_sym_6713 g1, aux_decl_461 hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(aux_sym_3994 0 (by decide)).2, (aux_sym_3994 1 (by decide)).2, (aux_sym_3994 2 (by decide)).2] at sc ⊢
      rw [e0] at sc aux_sym_8077 ⊢
      generalize aux_sym_4713 S (θ 1 - θ 3) = t1, aux_sym_4713 S (θ 2 - θ 3) = t2, aux_sym_4713 S L = l, aux_sym_4713 S (2 * ι y) = e, aux_sym_4713 S (ι (k 0)) = aux_sym_5270,
        aux_sym_4713 S (ι (k 1)) = k1', aux_sym_4713 S (ι (k 2)) = aux_sym_1630, aux_sym_4713 S (aux_sym_7019 E u θ η (S.δ d) 1 * ι y) = x,
        aux_sym_4713 S (q d (aux_sym_157 u 1) * (aux_sym_157 u 1)⁻¹ ^ 2) = n, aux_sym_4713 S (aux_sym_10006 E u)⁻¹ = m at sc aux_sym_8077 m1 aux_sym_1112 aux_sym_9946 aux_sym_3185 aux_sym_8362 aux_sym_4723 aux_sym_6905 aux_sym_9427 aux_sym_5558 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (aux_sym_5270 * (t1 + t2) + k1' * t1 + aux_sym_1630 * t2) ^ 2)) := ⟨_, rfl⟩
      have h_step_16616 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (aux_sym_5270 + k1' + aux_sym_1630)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * aux_sym_8077)
      have aux_sym_7225 : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (aux_sym_5270 + k1' + aux_sym_1630) = a at s1 aux_sym_7225 ⊢
      exact aux_sym_8340 (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, aux_sym_5404⟩ : ∃ j, j ≠ 3 ∧ val d (1 + aux_sym_4713 S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, aux_sym_8407⟩, ⟨1, by decide, aux_sym_8407⟩, ⟨2, by decide, aux_sym_8407⟩]
  have aux_sym_7014 := (val d).map_sub_le aux_sym_5404.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (aux_sym_4713 S (θ j - θ 3)) = 1 from
    AuxStruct114.aux_sym_303 (G := toAuxStruct114 cm) (h.aux_sym_2812 j hj) (aux_sym_3994 j hj).1 d, one_mul] at aux_sym_7014
  rw [← (aux_sym_3994 j hj).2, aux_sym_9042] at aux_sym_5404
  exact ⟨d, j, aux_sym_5404, fun j => (aux_sym_8122 d j).trans (max_le le_rfl aux_sym_7014), aux_sym_6691.ge.trans (aux_le_lem_7040 d h_step_21536)⟩
end AuxNs4419

end aux_sym_5167.AuxNs1603
