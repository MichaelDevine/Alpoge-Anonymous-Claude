import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe10

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_9380

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 Val AuxStruct29
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem split {x y : K} (h : adjoin k {x, y} = ⊤) (hy : y ^ 2 ∈ k⟮x⟯) (u : K) :
    ∃ p ∈ k⟮x⟯, ∃ q ∈ k⟮x⟯, u = p + q * y := by
  have h1 : u ∈ (k⟮x⟯⟮y⟯).toSubalgebra := (adjoin_simple_adjoin_simple k x y).ge (h ▸ IntermediateField.mem_top)
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hy⟩ : k⟮x⟯)))).isAlgebraic] at h1
  induction h1 using Algebra.adjoin_induction with
  | mem z hz => exact ⟨0, zero_mem _, 1, one_mem _, by simpa using hz⟩
  | algebraMap r => exact ⟨r, r.2, 0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    obtain ⟨p', hp', q', hq', rfl⟩ := h'
    exact ⟨_, add_mem hp hp', _, add_mem hq hq', by ring⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    obtain ⟨p', hp', q', hq', rfl⟩ := h'
    exact ⟨_, add_mem (mul_mem hp hp') (mul_mem (mul_mem hq hq') hy), _, add_mem (mul_mem hp hq') (mul_mem hq hp'),
      by ring⟩

theorem aux_sym_939 (δ : Derivation k K K) (μ : Valuation K ℝ≥0) (M : IntermediateField k K) (h2 : μ 2 = 1)
    (H : ∀ a ∈ M, μ (δ a) ≤ μ a) {p z : K} (hp : p ∈ M) (hz : z ^ 2 ∈ M) : μ (δ (p + z)) ≤ μ (p + z) := by
  have aux_sym_7269 (z : K) (hz : z ^ 2 ∈ M) (h : μ (p - z) ≤ μ (p + z)) : μ (δ (p + z)) ≤ μ (p + z) := by
    have h3 := μ.map_add_le le_rfl h
    have h4 := μ.map_sub_le le_rfl h
    rw [show p + z + (p - z) = 2 * p by ring, map_mul, h2, one_mul] at h3
    rw [show p + z - (p - z) = 2 * z by ring, map_mul, h2, one_mul] at h4
    rw [map_add]
    refine μ.map_add_le ((H p hp).trans h3) (le_trans ?_ h4)
    by_cases h0 : z = 0
    · simp [h0]
    have h5 := H _ hz
    rw [sq, δ.leibniz, smul_eq_mul, ← two_mul, map_mul, map_mul, map_mul, h2, one_mul] at h5
    exact le_of_mul_le_mul_left h5 ((Valuation.pos_iff μ).mpr h0)
  rcases le_or_gt (μ (p - z)) (μ (p + z)) with h | h
  · exact aux_sym_7269 z hz h
  have h3 := aux_sym_7269 (-z) (by simpa using hz) (by simpa [← sub_eq_add_neg] using h.le)
  rw [← sub_eq_add_neg] at h3
  have h4 := H ((p - z) * (p + z)) (by convert sub_mem (pow_mem hp 2) hz using 1; ring)
  have h5 : μ ((p + z) * δ (p - z)) ≤ μ ((p - z) * (p + z)) := by
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul_left h3 _
  have aux_sym_10106 := μ.map_sub_le h4 h5
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, map_mul, map_mul] at aux_sym_10106
  exact le_of_mul_le_mul_left aux_sym_10106 (zero_le.trans_lt h)

theorem aux_decl_440 (V : ValuationSubring K) {c x a : K} (hx : x ≠ 0) (ha : a ≠ 0) (e : a = x ^ 8 - 5 * x ^ 6 - x ^ 2 + 5)
    (h0 : V.valuation 46128 = 1) (h1 : (1 / x) ^ 2 * (c * a) ∈ V)
    (h2 : ((8 * x ^ 7 - 30 * x ^ 5 - 2 * x) / a) ^ 2 * (c * a) ∈ V) : c ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * c ∈ V) : c ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : c * (8 * x ^ 6 - 30 * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    have h4 : (-1016 * x ^ 6 + 1210 * x ^ 4 + 9150 * x ^ 2) ∈ V ∧ 127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189 ∈ V := by
      constructor <;> apply_rules [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    refine aux h0 ?_
    convert add_mem (mul_mem h4.1 h1) (mul_mem h4.2 h3) using 1
    rw [e]
    field_simp
    ring
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : 5 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 5 * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem, ofNat_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (5 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 5 * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem aux_decl_81 (X : Frame k K) :
    X.D (X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) = 8 * X.x ^ 7 - 30 * X.x ^ 5 - 2 * X.x := by
  have h5 : X.D 5 = 0 := X.D.map_natCast 5
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, h5, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem aux_sym_198 [AuxNs699 k K] (cl : AuxNs2638) (aux_sym_3501 : AuxNs6813.algHomDef_105) (X : Frame k K) {y : K} (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) : (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  have := AuxNs699.fld_2218 (k := k) K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (aux_iff_lem_2001 cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := aux_sym_3501 k K X Q
  have hD := aux_decl_81 X
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.aux_decl_218 0 x
  · have hx := (cl.aux_sym_1768 k K Q x).mpr h
    have h1 : Q.aux_decl_218 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
      rw [cl.aux_sym_1768, Q.aux_iff_lem_967 (pow_ne_zero 2 hy), Q.aux_lem_108 cl.aux_sym_7194 hy] at this
      exact .inr (by omega)
    have h2 : 46128 - (x ^ 7 - 5 * x ^ 5 - x) * (-1016 * x ^ 5 + 1210 * x ^ 3 + 9150 * x) ∈ Q.R ∧
        (x ^ 7 - 5 * x ^ 5 - x) * (127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189) * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    rw [cl.aux_sym_1768, cl.aux_sym_1768] at h2
    have h3 := Q.aux_sym_1014 cl.aux_sym_7194 (Q.aux_sym_1816 cl.fld_124 230640⁻¹) (Q.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120
      (Q.aux_sym_1014 cl.aux_sym_7194 h2.1 (Q.aux_lem_27824 (neg_nonpos.mpr (d1 h)) h1)) (Q.aux_sym_1014 cl.aux_sym_7194 h2.2 (aux_lem_13935 cl X h1)))
    convert aux_lem_32906 cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀, map_ofNat]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    field_simp
    linear_combination (exp := 1) (-46128 + (x ^ 7 - 5 * x ^ 5 - x) * (-1016 * x ^ 5 + 1210 * x ^ 3 + 9150 * x)) * e +
      (x ^ 7 - 5 * x ^ 5 - x) * (127 * x ^ 6 - 310 * x ^ 4 - 1550 * x ^ 2 - 189) * hD
  · have t := AuxNs346.aux_sym_308 cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.aux_iff_lem_967 x0] at h
    have aux_sym_4544 := AuxNs346.const cl (y := Q) 5
    have h1 := (((((aux_sym_4544.mul cl (t.pow cl 8)).aux_sym_60 cl (t.pow cl 6)).aux_sym_60 cl (aux_sym_4544.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).aux_decl_130 cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.aux_sym_1014 cl.aux_sym_7194 (aux_lem_32906 cl (.inr (Q.aux_eq_lem_15486 cl.aux_sym_7194 x0).ge : Q.aux_decl_218 (-Q.aux_sym_61 x) x⁻¹) 8) h1
    refine Q.aux_lem_27824 (m := (8 : ℕ) * -Q.aux_sym_61 x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_ofNat, map_one]
    congr 1
    field_simp
    ring

theorem of_number_field_place_lem_3 (cl : AuxNs2638) (aux_sym_3501 : AuxNs6813.algHomDef_105) (va : Val.AuxNs263) (pl : AuxNs9.AuxNs1230) {F K : Type} [Field F]
    [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] {n g : ℕ} (P : AuxNs1909 F K n)
    (X : Frame aux_sym_7787 K) {y : K} (l : FinitePlace F) (top : adjoin aux_sym_7787 {X.x, y} = ⊤) (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 5 * X.x ^ 6 - X.x ^ 2 + 5) (rat : P.AuxNs243 F X.x) (hl : l 5 < 1) : ¬auxDef_2616 P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.aux_sym_5051]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.aux_sym_5051, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.aux_sym_8556 aux_sym_7787 _ nat
  generalize E.fin l = v at *
  have aux_sym_6589 (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast aux_sym_6589 n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast aux_sym_6589 5 ▸ hl
  have unit : β 2 * β 46128 = 1 := by
    rw [← map_mul, show (2 * 46128 : aux_sym_7787) = 1 + 5 * 18451 by norm_num]
    exact β.map_one_add_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_right' (nat 18451)).trans_lt hl)
  have aux_sym_8753 : β 2 = 1 := le_antisymm (nat 2) (unit.ge.trans (mul_le_of_le_one_right' (nat 46128)))
  rw [aux_sym_8753, one_mul] at unit
  have x0 : X.x ≠ 0 := by simpa using alg_hom_ne_lem_3 X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).mp ((h1 2 le_rfl).1.ge (aux_sym_198 cl aux_sym_3501 X hy e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, aux_sym_6589] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, aux_sym_9435, aux_sym_5670⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at aux_sym_5670
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at aux_sym_5670
    have h4 : V.valuation 46128 = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((aux_sym_9435 46128⁻¹).mpr (by simp [aux_sym_6589, unit]))
      rw [map_inv₀, map_ofNat, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (ofNat_mem V _)) (h5.resolve_left ?_)
      rw [← map_ofNat (algebraMap aux_sym_7787 K)]
      simp
    have := (hi j).trans ((aux_sym_9435 _).mp (aux_decl_440 V x0 y2 e h4 (X.hD ▸ aux_sym_5670 X.x (by simp))
      (by rw [← aux_decl_81 X, ← e]; exact aux_sym_5670 _ (by simp))))
    exact_mod_cast aux_sym_6589 _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (5 : aux_sym_7787) (n := m + 2) m.succ.succ_pos
  have aux_sym_7089 : 0 < β 5 := (Valuation.pos_iff β).mpr (by norm_num)
  have aux_sym_1726 (m) : β (r m) ^ (m + 2) = β 5 := by rw [← map_pow, hr]
  have aux_sym_6612 (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, aux_sym_7089.ne] using aux_sym_1726 m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (aux_sym_1726 m ▸ hl)
  have := (cl.aux_sym_5160 aux_sym_7787 K X.x (alg_hom_ne_lem_3 X)).1
  choose μ hμ using fun m => (va.aux_sym_8326 aux_sym_7787 K β X.x 0).1 (β (r m)) (aux_sym_6612 m)
    (fun h => (minpoly.mem_range_of_degree_eq_one aux_sym_7787 _ (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787
      (minpoly.irreducible h.isIntegral))).elim fun c hc => alg_hom_ne_lem_3 X c hc.symm) inferInstance
  have aux_sym_9701 (m c) : μ m (algebraMap aux_sym_7787 K c) = β c := by
    have := hμ m (.C c)
    rw [Polynomial.aeval_C, (va.poly aux_sym_7787 β 0 (β (r m)) (aux_sym_6612 m)).const] at this
    exact_mod_cast this
  have aux_sym_8362 (m) : μ m 5 = β (r m) ^ (m + 2) := by rw [aux_sym_1726, ← aux_sym_9701 m, map_ofNat (algebraMap aux_sym_7787 K)]
  have aux_sym_4537 (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly aux_sym_7787 β 0 (β (r m)) (aux_sym_6612 m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / 5 ∈ {φ ∈ (μ m').valuationSubring | P.AuxNs243 F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq, and_iff_left (show P.AuxNs243 F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_ofNat]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, aux_sym_4537, aux_sym_8362, div_le_one₀ (pow_pos (aux_sym_6612 _) _),
      pow_le_pow_iff_right_of_lt_one₀ (aux_sym_6612 _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.AuxNs243 F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, aux_sym_9701, aux_sym_6589]
    exact NNReal.coe_le_coe.symm
  have aux_sym_2748 : y ^ 2 ∈ aux_sym_7787⟮X.x⟯ := by
    have := mem_adjoin_simple_self aux_sym_7787 X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top aux_sym_2748 u
    refine aux_sym_939 (X.x • X.D) (μ m) _ (by rw [← aux_sym_8753, ← aux_sym_9701 m, map_ofNat (algebraMap aux_sym_7787 K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) aux_sym_2748)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, aux_sym_4537]
    exact_mod_cast IntermediateFieldValuationNs52.aux_lem_25380 va.poly X β 0 (ρ := β (r m)) (aux_sym_6612 m) _ (hμ m) a ha
  have aux_sym_10106 : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, aux_sym_9701, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, aux_sym_4537, e] at aux_sym_10106
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine aux_sym_10106.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, aux_sym_4537, aux_sym_8362, ← pow_add] <;> exact h7 _ (by omega)

end aux_sym_5167.AuxNs6225.aux_sym_9380
