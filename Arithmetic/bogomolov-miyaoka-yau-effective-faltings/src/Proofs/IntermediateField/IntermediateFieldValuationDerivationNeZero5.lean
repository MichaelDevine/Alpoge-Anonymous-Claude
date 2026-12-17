import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs4953

section aux_sym_9762

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638) (P : aux_sym_9762 k F)
include hC

theorem aux_lem_17876 {a : F} (ha : P.aux_decl_218 0 a) (aux_sym_6589 : P.val a ≠ 0) : a ≠ 0 ∧ P.aux_sym_61 a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact aux_sym_6589 ((P.aux_iff_lem_8 hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.aux_iff_lem_31 hC ha0 ha).mp aux_sym_6589⟩

theorem aux_lem_3547 {a a' : F} (ha : P.aux_decl_218 0 a) (ha' : P.aux_decl_218 0 a') : P.aux_decl_218 0 (a * a') := by
  simpa using P.aux_sym_1014 hC.aux_sym_7194 ha ha'

theorem aux_eq_lem_14399 {x x' a1 a2 : F} (e : k) (hx : P.aux_decl_218 0 x) (hx' : P.aux_decl_218 0 x') (h1 : P.aux_decl_218 0 a1)
    (h2 : P.aux_decl_218 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.aux_sym_3120 k F P 0
  have g1 := aux_lem_3547 hC P hx h1
  have g2 := aux_lem_3547 hC P hx' h2
  have ge := P.aux_sym_1816 hC.fld_124 e
  rw [P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hA _ _ ge g1) g2,
    P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ge g1,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926,
    P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hx h1,
    P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hx' h2]

theorem eq_of_alg_hom_lem_236 {x x' : F} {r : k} (hx : P.aux_decl_218 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (aux_sym_6589 : P.val x ≠ 0) (hsub : P.aux_sym_61 (x - algebraMap k F (P.val x)) = 1) :
    P.aux_sym_61 (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := AuxNs699.fld_2218 (F := F)
  obtain ⟨hx0, hxo⟩ := aux_lem_17876 hC P hx aux_sym_6589
  have aux_sym_1561 : ∀ s : k, P.aux_decl_218 0 (x - algebraMap k F s) := fun s =>
    P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hx (P.aux_sym_1816 hC.fld_124 s)
  have aux_sym_1515 : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.aux_lem_432 hC hx (P.aux_sym_1816 hC.fld_124 s),
      P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  have h_step_26621 : ∀ s : k, P.aux_sym_61 (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (aux_lem_17876 hC P (aux_sym_1561 s) (by rw [aux_sym_1515]; exact sub_ne_zero.mpr h)).2
  have aux_sym_8036 : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := h_step_26621 s
      rw [ite_eq_left hs, h, P.aux_sym_210] at h1
      exact absurd h1 (by norm_num)
    · exact (aux_lem_17876 hC P (aux_sym_1561 s) (by rw [aux_sym_1515]; exact sub_ne_zero.mpr hs)).1 h
  have aux_sym_8200 : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at aux_sym_8200
    exact mul_ne_zero (aux_sym_8036 r) (aux_sym_8036 (-r)) aux_sym_8200.symm
  have key := congrArg P.aux_sym_61 aux_sym_8200
  rw [hC.aux_sym_7194 k F P _ _ hx0 hdiff, hC.aux_sym_7194 k F P _ _ (aux_sym_8036 r) (aux_sym_8036 (-r)), hxo, h_step_26621, h_step_26621,
    zero_add] at key
  rw [key]
  have h_step_12771 : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) h_step_12771
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem aux_lem_823 (X : Frame k F) {x x' a : F} {s : k} (hx : P.aux_decl_218 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.aux_sym_61 (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.aux_decl_218 0 a) :
    2 * s ^ 2 * X.aux_sym_81 P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := AuxNs699.fld_2218 (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have h_step_18726 : z ≠ 0 := fun h => by
    rw [h, P.aux_sym_210] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := aux_lem_17876 hC P hx (by rw [hxs]; exact hs)
  have hw : P.aux_decl_218 0 (x + algebraMap k F s) := hC.aux_sym_3120 k F P 0 _ _ hx (P.aux_sym_1816 hC.fld_124 s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hx (P.aux_sym_1816 hC.fld_124 s),
      P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := aux_lem_17876 hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have aux_sym_8200 : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, aux_sym_8200]
    field_simp
  have h_step_52772 : P.aux_decl_218 (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.aux_sym_61 a := (P.aux_iff_lem_967 ha0).mp ha
      rw [P.aux_eq_lem_10546 hC.aux_sym_7194 (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 h_step_18726) hw0),
        hC.aux_sym_7194 k F P _ _ ha0 hD0, hC.aux_sym_7194 k F P _ _ (mul_ne_zero hx0 h_step_18726) hw0,
        hC.aux_sym_7194 k F P _ _ hx0 h_step_18726, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.fld_1124 k F X P z _ hsub h_step_52772, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.aux_sym_61 (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.aux_sym_7194 k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.aux_lem_517 hC ha (mul_ne_zero hx0 hw0) h2,
    P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hx hw, hxs, hwv]
  field_simp

end aux_sym_9762

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (hC : AuxNs2638)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : aux_sym_9762 Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.aux_decl_218 0 a ∧ y'.aux_decl_218 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (h_step_30374 : x ∈ O) (h_step_31649 : x' ∈ O)
  (aux_sym_6589 : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO h_step_30374 h_step_31649 aux_sym_6589

theorem aux_sym_5600 {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, aux_sym_3543, h_step_38136, h_step_4784⟩ := aux_sym_6589
  constructor
  · rw [aux_eq_lem_14399 hC y e (hO x h_step_30374).1 (hO x' h_step_31649).1 (hO a1 h1).1 (hO a2 h2).1, hv1, h_step_38136]
  · rw [aux_eq_lem_14399 hC y' e (hO x h_step_30374).2.1 (hO x' h_step_31649).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, aux_sym_3543, h_step_4784]
    ring

theorem le_of_alg_hom_lem_54 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := aux_sym_5600 hC b hO h_step_30374 h_step_31649 aux_sym_6589 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, aux_sym_8407, h_step_50005⟩ := hO a1 h1
  obtain ⟨-, -, aux_sym_6691, h_step_27774⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ aux_sym_8407 h_step_50005) (Valuation.map_add_le _ aux_sym_6691 h_step_27774)

theorem aux_lem_504 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := aux_sym_5600 hC b hO h_step_30374 h_step_31649 aux_sym_6589 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (le_of_alg_hom_lem_54 hC b hO h_step_30374 h_step_31649 aux_sym_6589 hsplit ‹_›) (by simp)

theorem iff_of_alg_hom_lem_40 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (aux_sym_1264 : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := aux_lem_504 hC b hO h_step_30374 h_step_31649 aux_sym_6589 hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := aux_lem_504 hC b hO h_step_30374 h_step_31649 aux_sym_6589 hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have aux_sym_4352 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), aux_sym_1264 _ h2 _ (hmul _ h_step_30374 _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ aux_sym_4352]
    linear_combination -hk

end Ring

end AuxNs4953

open AuxNs4953 in
theorem aux_sym_7199 : auxDef_7768 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.aux_sym_5632
  have : CharZero Ω := AuxNs699.fld_2218 (F := F)
  have : CharZero L := hB.char
  have aux_sym_3024 : AuxNs6188 X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨aux_sym_3171, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, h_step_21588, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.aux_sym_2786 β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.aux_lem_159 c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have h_step_37485 : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have h_step_54084 : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have h_step_36781 : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right h_step_37485 h_step_54084
  have h_step_30374 : M.par β ∈ M.AuxStruct4 β := (hpre.par β).1
  have h_step_31649 : M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := M.aux_lem_29337 β ▸ (hpre.par (S.aux_sym_2786 β)).1
  have hvx : M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.aux_sym_2786 β).1) hc
    rw [Valuation.map_mul, h_step_21588, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.aux_sym_7899 b.1 β s := fun s hs =>
    ⟨hs ▸ h_step_54084, fun _ => hvx ▸ hs ▸ h_step_36781⟩
  obtain ⟨y, ⟨hy, hyv⟩, h_step_241⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', h_step_26600⟩, h_step_4196⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have h_step_12771 : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : aux_sym_9762 Ω F, M.Over y'' β → ∀ a ∈ M.AuxStruct4 β, b.1 (y''.val a) ≤ 1 := by
    intro y'' h_step_23510 a ha
    have h := (aux_sym_3024.value β a ha).2 y'' h_step_23510
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.alg_hom_le_lem _)
  have hO : ∀ a ∈ M.AuxStruct4 β, y.aux_decl_218 0 a ∧ y'.aux_decl_218 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have h_step_49353 : ∀ y'' : aux_sym_9762 Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.aux_sym_2786 β)) = r ^ 2 := by
    intro y'' h_step_23510
    rw [← y''.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h_step_30374.1 y'' h_step_23510) (h_step_31649.1 y'' h_step_23510), hc,
      y''.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  have aux_sym_6589 : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.aux_sym_2786 β)) = r ∧
      y'.val (M.par (S.aux_sym_2786 β)) = -r := by
    refine ⟨hyv, h_step_26600, ?_, ?_⟩
    · have h := h_step_49353 y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := h_step_49353 y' hy'
      rw [h_step_26600] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => h_step_12771 (hyv.symm.trans (h ▸ h_step_26600)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' h_step_23510
    obtain ⟨hm, hsub⟩ := aux_sym_3171 y'' h_step_23510
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [eq_of_alg_hom_lem_236 hC y'' (h_step_30374.1 y'' h_step_23510) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (h_step_241 y'' ⟨h_step_23510, h⟩)
        · exact Or.inr (h_step_4196 y'' ⟨h_step_23510, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr h_step_26600
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.aux_eq_lem_84 (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact iff_of_alg_hom_lem_40 hC b.1 hO h_step_30374 h_step_31649 aux_sym_6589 hsplit (fun e he => M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hpre.toAuxStruct159 β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' h_step_23510 a ha
    rw [AuxStruct121.gen, ite_eq_left hβ]
    rcases h_step_23510 with rfl | h_step_23510
    · have h := aux_lem_823 hC y'' X (h_step_30374.1 y'' hy) hyv hr0 (by have := (aux_sym_3171 y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at h_step_23510
      subst h_step_23510
      have h := aux_lem_823 hC y'' X (h_step_30374.1 y'' hy') h_step_26600 (neg_ne_zero.mpr hr0)
        (by have := (aux_sym_3171 y'' hy').2; rwa [h_step_26600] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end aux_sym_5167.AuxNs6225.AuxNs18
