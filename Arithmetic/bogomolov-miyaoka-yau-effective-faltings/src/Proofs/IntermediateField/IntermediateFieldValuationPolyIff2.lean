import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291

namespace AuxNs849

open scoped NNReal

variable {L K Ω : Type} [Field L] [Field K] [Field Ω] [Algebra L K] [Algebra K Ω]

theorem aux_lem_25001 (P : aux_sym_9762 L K) :
    ∃ O : ValuationSubring Ω, ∀ a : K, algebraMap K Ω a ∈ O ↔ a ∈ P.R := by
  obtain ⟨O, hO, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K Ω).comp P.R.subtype)
  refine ⟨O, fun a => ⟨fun ha => ?_, fun ha => hO ⟨a, ha⟩⟩⟩
  by_contra hn
  have hinv : a⁻¹ ∈ P.R := (P.R.mem_or_inv_mem a).resolve_left hn
  have ha0 : a ≠ 0 := fun h => hn (h ▸ P.R.zero_mem)
  have hu : IsUnit (((algebraMap K Ω).comp P.R.subtype).codRestrict O.toSubring hO
      ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (⟨algebraMap K Ω a, ha⟩ : O.toSubring) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨u, hu'⟩ := hloc.map_nonunit _ hu
  have aux_sym_1515 : ((u : P.R) : K) = a⁻¹ := congrArg Subtype.val hu'
  have hinv' : (((u⁻¹ : P.Rˣ) : P.R) : K) = a := by
    have h1 : ((u : P.R) : K) * (((u⁻¹ : P.Rˣ) : P.R) : K) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [aux_sym_1515] at h1
    field_simp at h1
    exact h1
  exact hn (hinv' ▸ (u⁻¹ : P.Rˣ).1.2)

theorem aux_lem_5412 [Algebra.IsAlgebraic K Ω] (O : ValuationSubring Ω) {a : Ω} (ha : a ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧ O.valuation (a ^ n) = O.valuation (algebraMap K Ω c) := by
  classical
  obtain ⟨p, hp0, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) a
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpa
  set T : ℕ → Ω := fun i => algebraMap K Ω (p.coeff i) * a ^ i with h_step_53689
  have hT : ∀ i ∈ p.support, O.valuation (T i) ≠ 0 := fun i hi => by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hi)) (pow_ne_zero _ ha)
  have htwo : ∃ i ∈ p.support, ∃ j ∈ p.support, j < i ∧ O.valuation (T i) = O.valuation (T j) := by
    by_contra hno
    push Not at hno
    obtain ⟨i₀, hi₀, hmax⟩ := p.support.exists_max_image (fun i => O.valuation (T i))
      (Polynomial.support_nonempty.2 hp0)
    have hlt : ∀ i ∈ p.support \ {i₀}, O.valuation (T i) < O.valuation (T i₀) := fun i hi => by
      obtain ⟨his, aux_sym_8036⟩ := Finset.mem_sdiff.1 hi
      have hne' : i ≠ i₀ := fun h => aux_sym_8036 (Finset.mem_singleton.2 h)
      refine lt_of_le_of_ne (hmax i his) fun heq => ?_
      rcases lt_or_gt_of_ne hne' with h | h
      · exact hno i₀ hi₀ i his h heq.symm
      · exact hno i his i₀ hi₀ h heq
    have := Valuation.map_sum_eq_of_lt O.valuation hi₀ hlt
    rw [hpa, Valuation.map_zero] at this
    exact hT i₀ hi₀ this.symm
  obtain ⟨i, hi, j, hj, hji, hij⟩ := htwo
  refine ⟨i - j, Nat.sub_pos_of_lt hji, p.coeff j / p.coeff i,
    div_ne_zero (Polynomial.mem_support_iff.1 hj) (Polynomial.mem_support_iff.1 hi), ?_⟩
  have hci : O.valuation (algebraMap K Ω (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact Polynomial.mem_support_iff.1 hi
  have haj : O.valuation (a ^ j) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact pow_ne_zero _ ha
  rw [map_div₀, map_div₀, eq_div_iff hci]
  have hsplit : a ^ i = a ^ (i - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  simp only [h_step_53689, map_mul, hsplit] at hij
  apply mul_right_cancel₀ haj
  rw [← hij]
  ac_rfl


section Order

variable [AuxNs699 L K] (hC : AuxNs2638) (P : aux_sym_9762 L K) (O : ValuationSubring Ω)
  (hO : ∀ a : K, algebraMap K Ω a ∈ O ↔ a ∈ P.R)
include hC hO

theorem aux_lem_14609 {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : O.valuation (algebraMap K Ω c) ≤ O.valuation (algebraMap K Ω d)) :
    P.aux_sym_61 d ≤ P.aux_sym_61 c := by
  have hd' : O.valuation (algebraMap K Ω d) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact hd
  have h1 : O.valuation (algebraMap K Ω (c / d)) ≤ 1 := by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le
  have hR : c / d ∈ P.R := (hO _).1 ((O.valuation_le_one_iff _).1 h1)
  have aux_sym_1561 := (hC.aux_sym_1768 L K P _).1 hR
  rw [P.aux_iff_lem_967 (div_ne_zero hc hd), P.aux_eq_lem_10546 hC.aux_sym_7194 hc hd] at aux_sym_1561
  omega

omit hO in
open Classical in
def aux_sym_5291 (P : aux_sym_9762 L K) (O : ValuationSubring Ω) (a : Ω) : ℝ :=
  if h : ∃ q : ℕ × K, 0 < q.1 ∧ q.2 ≠ 0 ∧
      O.valuation (a ^ q.1) = O.valuation (algebraMap K Ω q.2) then
    (P.aux_sym_61 h.choose.2 : ℝ) / h.choose.1
  else 0

theorem eq_of_alg_hom_lem_200 {a : Ω} {n : ℕ} {c : K} (hn : 0 < n) (hc : c ≠ 0)
    (h : O.valuation (a ^ n) = O.valuation (algebraMap K Ω c)) :
    aux_sym_5291 P O a = P.aux_sym_61 c / n := by
  have hex : ∃ q : ℕ × K, 0 < q.1 ∧ q.2 ≠ 0 ∧
      O.valuation (a ^ q.1) = O.valuation (algebraMap K Ω q.2) := ⟨(n, c), hn, hc, h⟩
  rw [aux_sym_5291, dite_eq_left_of_eq_true (eq_true hex)]
  have hs := hex.choose_spec
  generalize hex.choose = q at hs ⊢
  obtain ⟨m, d⟩ := q
  obtain ⟨hm, hd, aux_sym_6589⟩ := hs
  dsimp only at hm hd aux_sym_6589 ⊢
  have key : O.valuation (algebraMap K Ω (d ^ n)) = O.valuation (algebraMap K Ω (c ^ m)) := by
    rw [map_pow, map_pow, map_pow, map_pow, ← aux_sym_6589, ← h, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_comm]
  have h1 := le_antisymm (aux_lem_14609 hC P O hO (pow_ne_zero n hd) (pow_ne_zero m hc) key.le)
    (aux_lem_14609 hC P O hO (pow_ne_zero m hc) (pow_ne_zero n hd) key.ge)
  rw [P.aux_lem_108 hC.aux_sym_7194 hc, P.aux_lem_108 hC.aux_sym_7194 hd] at h1
  have h2 : (m : ℝ) * P.aux_sym_61 c = n * P.aux_sym_61 d := by exact_mod_cast h1
  rw [div_eq_div_iff (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  linarith

theorem alg_hom_eq_lem_66 {c : K} (hc : c ≠ 0) : aux_sym_5291 P O (algebraMap K Ω c) = P.aux_sym_61 c := by
  rw [eq_of_alg_hom_lem_200 hC P O hO one_pos hc (by rw [pow_one])]
  simp

variable [Algebra.IsAlgebraic K Ω]

theorem aux_eq_lem_922 {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_5291 P O (a * b) = aux_sym_5291 P O a + aux_sym_5291 P O b := by
  obtain ⟨n, hn, c, hc, hac⟩ := aux_lem_5412 (K := K) O ha
  obtain ⟨m, hm, d, hd, aux_sym_7917⟩ := aux_lem_5412 (K := K) O hb
  have h : O.valuation ((a * b) ^ (n * m)) = O.valuation (algebraMap K Ω (c ^ m * d ^ n)) := by
    rw [mul_pow, map_mul, pow_mul, mul_comm n m, pow_mul b, map_pow _ (a ^ n), map_pow _ (b ^ m),
      hac, aux_sym_7917]
    simp only [map_mul, map_pow]
  have aux_sym_7610 : c ^ m ≠ 0 := pow_ne_zero _ hc
  have hdn : d ^ n ≠ 0 := pow_ne_zero _ hd
  rw [eq_of_alg_hom_lem_200 hC P O hO (Nat.mul_pos hn hm) (mul_ne_zero aux_sym_7610 hdn) h, eq_of_alg_hom_lem_200 hC P O hO hn hc hac,
    eq_of_alg_hom_lem_200 hC P O hO hm hd aux_sym_7917, hC.aux_sym_7194 L K P _ _ aux_sym_7610 hdn, P.aux_lem_108 hC.aux_sym_7194 hc,
    P.aux_lem_108 hC.aux_sym_7194 hd]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem aux_le_lem_9851 {a : Ω} (ha0 : a ≠ 0) (ha : a ∈ O) : 0 ≤ aux_sym_5291 P O a := by
  obtain ⟨n, hn, c, hc, hac⟩ := aux_lem_5412 (K := K) O ha0
  rw [eq_of_alg_hom_lem_200 hC P O hO hn hc hac]
  have h1 := aux_lem_14609 hC P O hO hc one_ne_zero (by
    rw [← hac, map_one, map_one, map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff a).2 ha) n)
  rw [P.aux_lem_603 hC.aux_sym_7194] at h1
  have : (0 : ℝ) ≤ P.aux_sym_61 c := by exact_mod_cast h1
  positivity

theorem aux_le_lem_6527 {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (aux_sym_5291 P O a) (aux_sym_5291 P O b) ≤ aux_sym_5291 P O (a + b) := by
  have key : ∀ {x y : Ω}, x ≠ 0 → x + y ≠ 0 → y / x ∈ O → aux_sym_5291 P O x ≤ aux_sym_5291 P O (x + y) := by
    intro x y hx hxy hyx
    have hq : (x + y) / x ∈ O := by
      rw [add_div, div_self hx]
      exact O.add_mem _ _ O.one_mem hyx
    have hsplit : x + y = x * ((x + y) / x) := by field_simp
    rw [hsplit, aux_eq_lem_922 hC P O hO hx (div_ne_zero hxy hx)]
    linarith [aux_le_lem_9851 hC P O hO (div_ne_zero hxy hx) hq]
  rcases O.mem_or_inv_mem (b / a) with h | h
  · exact (min_le_left _ _).trans (key ha hab h)
  · rw [inv_div] at h
    rw [add_comm] at hab ⊢
    exact (min_le_right _ _).trans (key hb hab h)

open Classical in
def alg_hom_aux_2 (κ : ℝ) (hκ : 0 ≤ κ) : Valuation Ω ℝ≥0 where
  toFun a := if a = 0 then 0 else Real.toNNReal (Real.exp (-(κ * aux_sym_5291 P O a)))
  map_zero' := by simp
  map_one' := by
    have h1 : aux_sym_5291 P O 1 = 0 := by
      rw [← map_one (algebraMap K Ω), alg_hom_eq_lem_66 hC P O hO one_ne_zero, P.aux_lem_603 hC.aux_sym_7194]
      simp
    simp [h1]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, ite_false, aux_eq_lem_922 hC P O hO hx hy]
    rw [← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy]
    simp only [hxy, hx, hy, ite_false]
    have h := aux_le_lem_6527 hC P O hO hx hy hxy
    rcases le_total (aux_sym_5291 P O x) (aux_sym_5291 P O y) with hle | hle
    · rw [min_eq_left hle] at h
      exact le_max_of_le_left (Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by nlinarith)))
    · rw [min_eq_right hle] at h
      exact le_max_of_le_right (Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by nlinarith)))

theorem aux_eq_lem_11866 (κ : ℝ) (hκ : 0 ≤ κ) {a : Ω} (ha : a ≠ 0) :
    aux_sym_6360 (alg_hom_aux_2 hC P O hO κ hκ a) = κ * aux_sym_5291 P O a := by
  simp only [alg_hom_aux_2, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ha, ite_false, aux_sym_6360,
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]

end Order


theorem intermediate_field_lem_7 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hb : AuxNs311 L t) :
    AuxNs699 L (IntermediateField.adjoin L {t}) := by
  set x : IntermediateField.adjoin L {t} := ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have htop : IntermediateField.adjoin L {x} = ⊤ := by
    have hle : IntermediateField.adjoin L {t} ≤
        (IntermediateField.adjoin L {x}).map (IntermediateField.adjoin L {t}).val :=
      IntermediateField.adjoin_simple_le_iff.2
        ⟨x, IntermediateField.mem_adjoin_simple_self L x, rfl⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, hz, hzy⟩ := hle y.2
    rwa [show z = y from Subtype.ext hzy] at hz
  refine ⟨hb.fld_2584, hb.char, x, fun h => hb.trans ?_, ?_⟩
  · exact h.algHom (IntermediateField.adjoin L {t}).val
  · rw [htop]
    exact FiniteDimensional.of_rank_eq_one IntermediateField.rank_top

end AuxNs849

open AuxNs849 IntermediateField

theorem aux_lem_8767 : auxDef_9046 := by
  intro hC _ L Ω _ _ _ t hb N P
  have := intermediate_field_lem_7 hb
  have := N.2
  have : AuxNs699 L N.1 := hC.fld_2813 L L⟮t⟯ N.1
  have : Algebra.IsAlgebraic L⟮t⟯ Ω := hb.alg
  have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  obtain ⟨O, hO⟩ := aux_lem_25001 (Ω := Ω) P
  have h_step_10498 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, mem_adjoin_simple_self L t⟩
  set aux_sym_10772 : N.1 := ⟨t, h_step_10498⟩ with aux_sym_9582
  have aux_sym_9449 : aux_sym_10772 ≠ 0 := fun h => hb.trans.ne_zero (congrArg Subtype.val h)
  have hsub : ∀ c : L, aux_sym_10772 - algebraMap L N.1 c ≠ 0 := fun c h => hb.trans (by
    have h' : t = algebraMap L Ω c := congrArg Subtype.val (sub_eq_zero.1 h)
    rw [h']
    exact isAlgebraic_algebraMap c)
  obtain ⟨κ, hκ, hnorm⟩ : ∃ κ : ℝ, 0 < κ ∧
      (κ * P.aux_sym_61 aux_sym_10772 = -1 ∨ ∃ c : L, κ * P.aux_sym_61 (aux_sym_10772 - algebraMap L N.1 c) = 1) := by
    by_cases h_step_41314 : aux_sym_10772 ∈ P.R
    · have h1 := hC.aux_sym_7926 L N.1 P aux_sym_10772 ((hC.aux_sym_1768 L N.1 P aux_sym_10772).1 h_step_41314)
      rw [P.aux_iff_lem_967 (hsub _)] at h1
      have h_step_48525 : (1 : ℝ) ≤ P.aux_sym_61 (aux_sym_10772 - algebraMap L N.1 (P.val aux_sym_10772)) := by exact_mod_cast h1
      exact ⟨1 / P.aux_sym_61 (aux_sym_10772 - algebraMap L N.1 (P.val aux_sym_10772)), by positivity,
        Or.inr ⟨P.val aux_sym_10772, by field_simp⟩⟩
    · have h1 : ¬P.aux_decl_218 0 aux_sym_10772 := fun h => h_step_41314 ((hC.aux_sym_1768 L N.1 P aux_sym_10772).2 h)
      rw [P.aux_iff_lem_967 aux_sym_9449, not_le] at h1
      have h_step_48525 : (P.aux_sym_61 aux_sym_10772 : ℝ) < 0 := by exact_mod_cast h1
      exact ⟨-1 / P.aux_sym_61 aux_sym_10772, div_pos_of_neg_of_neg (by norm_num) h_step_48525, Or.inl (div_mul_cancel₀ _ h_step_48525.ne)⟩
  let b := alg_hom_aux_2 hC P O hO κ hκ.le
  have hlg : ∀ a : N.1, a ≠ 0 → aux_sym_6360 (b (a : Ω)) = κ * P.aux_sym_61 a := fun a ha => by
    rw [show (a : Ω) = algebraMap N.1 Ω a from rfl, aux_eq_lem_11866 hC P O hO κ hκ.le
      ((map_ne_zero _).2 ha), alg_hom_eq_lem_66 hC P O hO ha]
  refine ⟨⟨b, fun c hc => ?_, ?_⟩, fun a => ?_⟩
  · have hc' : algebraMap L N.1 c ≠ 0 := (map_ne_zero _).2 hc
    have h := hlg _ hc'
    rw [hC.fld_124 L N.1 P c hc, Int.cast_zero, mul_zero] at h
    have hpos : 0 < b (algebraMap L Ω c) := by
      rw [Valuation.pos_iff]
      exact (map_ne_zero _).2 hc
    change -Real.log (b (algebraMap L Ω c) : ℝ) = 0 at h
    have := Real.eq_one_of_pos_of_log_eq_zero (by exact_mod_cast hpos) (neg_eq_zero.1 h)
    exact_mod_cast this
  · rcases hnorm with h | ⟨c, h⟩
    · exact Or.inl ((hlg aux_sym_10772 aux_sym_9449).trans h)
    · exact Or.inr ⟨c, (hlg _ (hsub c)).trans h⟩
  · by_cases ha : a = 0
    · subst ha
      simp only [IntermediateField.coe_zero, map_zero, zero_le, true_iff]
      exact P.R.zero_mem
    rw [hC.aux_sym_1768 L N.1 P a, P.aux_iff_lem_967 ha]
    have h := hlg a ha
    have hpos : 0 < b (a : Ω) := by
      rw [Valuation.pos_iff]
      exact fun h0 => ha (Subtype.ext h0)
    constructor
    · intro hle
      have : 0 ≤ aux_sym_6360 (b (a : Ω)) := by
        unfold aux_sym_6360
        exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast hle))
      rw [h] at this
      exact_mod_cast nonneg_of_mul_nonneg_right this hκ
    · intro aux_sym_1561
      have h0 : 0 ≤ κ * P.aux_sym_61 a := mul_nonneg hκ.le (by exact_mod_cast aux_sym_1561)
      rw [← h] at h0
      unfold aux_sym_6360 at h0
      have hl : Real.log (b (a : Ω) : ℝ) ≤ 0 := by linarith
      have := (Real.log_nonpos_iff (by positivity)).1 hl
      exact_mod_cast this

end aux_sym_5167.AuxNs6291
