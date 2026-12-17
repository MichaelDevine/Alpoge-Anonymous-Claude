module
public import Proofs.Matrix.MatrixDetTraceExists
public import Proofs.Galois.GaloisNumberFieldValuation5
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.NumberField.NumberFieldPlaceValuationEqZero

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Module NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups Classical

namespace AuxNs3512.H

theorem galois_number_field_mem_lem {T : Set ℂ} (f : T.Finite) (h : ∀ z ∈ T, IsIntegral ℚ z) : ∃ (L : Type) (_ : Field L)
    (_ : NumberField L) (_ : IsGalois ℚ L) (ι : L →+* ℂ), ∀ z ∈ T, z ∈ ι.fieldRange := by
  lift T to Finset ℂ using f
  have := IntermediateField.adjoin_rootSet_isSplittingField (K := ℚ) (L := ℂ) (p := ∏ z ∈ T, minpoly ℚ z)
    (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ)) (∏ z ∈ T, minpoly ℚ z)
  exact ⟨IntermediateField.adjoin ℚ (rootSet (∏ z ∈ T, minpoly ℚ z) ℂ), _, {}, {}, algebraMap _ ℂ, fun z hz =>
    ⟨⟨z, IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨Finset.prod_ne_zero_iff.2 fun y k => minpoly.ne_zero (h y k),
      by rw [map_prod]; exact Finset.prod_eq_zero hz (minpoly.aeval _ _)⟩)⟩, rfl⟩⟩

theorem aux_lem_20806 (S : AuxNs163) {P : aux_sym_2504} (h : IsIntegral ℚ P.c₄) {N : ℕ} (n : 1 < N) {a} (ha : a ≠ 0) : IsIntegral ℚ (P.x N a) := by
  have : P.x N a ∈ (integralClosure (Subring.closure ((integralClosure ℚ ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 fun V => (S V.1 N P n (V.2 (show IsIntegral ℚ _ by
      simpa using isIntegral_algebraMap (A := ℂ) (x := (6 * N : ℚ)⁻¹))) (V.2 h) a ha).1
  rw [Subring.closure_eq] at this
  exact isIntegral_trans (A := integralClosure ℚ ℂ) _ this

theorem aux_lem_14415 (N : ℕ) [NeZero N] : IsPrimitiveRoot (zmodComplexDef_20 N) N := by
  have := ZMod.stdAddChar_coe (N := N) 1
  rw [Int.cast_one, Int.cast_one, mul_one] at this
  rw [zmodComplexDef_20, this]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem eq_of_zmod_complex_lem_3 {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) {k : ZMod N}
    (h : zmodComplexDef_20 N ^ k.val - zmodComplexDef_20 N ∈ O.nonunits) : k = 1 := by
  have r := aux_lem_14415 N
  have z := r.ne_zero (NeZero.ne N)
  have := Fact.mk n
  have := aux_eq_lem_4209 (z := zmodComplexDef_20 N ^ k.val / zmodComplexDef_20 N) (n := N) (O := O) (by
    convert mul_mem o (natCast_mem O 6) using 1
    field_simp; simp) (NeZero.ne N) (by rw [div_pow, pow_right_comm, r.pow_eq_one]; simp) (by
    convert aux_lem_7907 (a := (zmodComplexDef_20 N)⁻¹) ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
      (NeZero.ne N)).1 (by rw [← map_pow, r.inv.pow_eq_one, map_one])).le) h using 1
    field_simp)
  exact ZMod.val_injective N ((r.pow_inj (ZMod.val_lt k) n (by rwa [pow_one, ← div_eq_one_iff_eq z])).trans
    (ZMod.val_one N).symm)

theorem aux_sym_271 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (h2 : v 2 = 1) (h3 : v 3 = 1)
    {a b : L} (ha : v a ≤ 1) (e : a ^ 3 - 1728 = b ^ 2) : v b ≤ 1 ∧ ∃ c : Prop, ∀ a' b', a' ^ 3 - 1728 = b' ^ 2 →
      v (a' - a) < 1 → v (b' - b) < 1 → v (a' - a) ≤ v (if c then a' - a else b' - b) ∧
        v (b' - b) ≤ v (if c then a' - a else b' - b) := by
  have n : v 1728 = 1 := by rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num]; simp [h2, h3]
  have hb : v b ≤ 1 := (pow_le_one_iff two_ne_zero).1 (by
    rw [← map_pow, ← e]; exact v.map_sub_le (by rw [map_pow]; exact pow_le_one' ha _) n.le)
  refine ⟨hb, v b = 1, fun a' b' e' x y => ?_⟩
  have k := congrArg v (show (a' - a) * (3 * a ^ 2 + (a' - a) * (a' - a + 3 * a)) = (b' - b) * (2 * b + (b' - b)) by
    linear_combination e' - e)
  have s : v ((a' - a) * (a' - a + 3 * a)) < 1 := by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le x (v.map_add_le x.le (by simp [h3, ha]))
  rw [map_mul, map_mul] at k
  split_ifs with c
  · rw [v.map_add_eq_of_lt_left (x := 2 * b) (by simpa [h2, c]), map_mul, h2, c, mul_one, mul_one] at k
    exact ⟨le_rfl, k ▸ mul_le_of_le_one_right' (v.map_add_le (by simpa [h3] using pow_le_one' ha 2) s.le)⟩
  · have : v a = 1 := ha.antisymm (not_lt.1 fun l => n.not_lt (by
      rw [show (1728 : L) = a ^ 3 - b ^ 2 by linear_combination -e]
      exact v.map_sub_lt (by simpa using pow_lt_one' l three_ne_zero) (by simpa using pow_lt_one' (hb.lt_of_ne c) two_ne_zero)))
    rw [v.map_add_eq_of_lt_left (x := 3 * a ^ 2) (by simpa [h3, this] using s), map_mul, map_pow, h3, this,
      one_pow, mul_one, mul_one] at k
    exact ⟨k ▸ mul_le_of_le_one_right' (v.map_add_le (by simp [h2, hb]) y.le), le_rfl⟩

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x : L}

theorem aux_lem_611 (h : x ≠ 0) : w.valuation L x = WithZero.exp (-aux_sym_7900 w x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log (by simpa)]
theorem aux_lem_29087 : 0 ≤ aux_sym_7900 w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, aux_sym_7900]
  rw [aux_lem_611 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
theorem aux_lem_281 (h : x ≠ 0) (k : w.valuation L x < 1) : 1 ≤ aux_sym_7900 w x := by
  rwa [aux_lem_611 h, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at k
theorem aux_lem_26944 (n : ℕ) : w.valuation L n ≤ 1 := by simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem sum_eq_of_finset_lem_138 {α : Type} (s : Finset α) {b : α → HeightOneSpectrum (𝓞 L) → ℝ} (h : ∀ a ∈ s, (b a).support.Finite) :
    aux_decl_264 (fun w => ∑ a ∈ s, b a w) = ∑ a ∈ s, aux_decl_264 (b a) := by
  simp only [aux_decl_264, Finset.sum_mul, ← Finset.sum_div]
  rw [finsum_sum_comm _ _ fun a k => (h a k).subset (Function.support_mul_subset_left _ _)]
theorem aux_eq_lem_12217 (c : ℝ) (b : HeightOneSpectrum (𝓞 L) → ℝ) : aux_decl_264 (fun w => c * b w) = c * aux_decl_264 b := by
  simp only [aux_decl_264, mul_assoc, ← mul_finsum, mul_div_assoc]
theorem aux_eq_lem_7474 {a b : HeightOneSpectrum (𝓞 L) → ℝ} (h : a.support.Finite) (k : b.support.Finite) :
    aux_decl_264 (fun w => a w + b w) = aux_decl_264 a + aux_decl_264 b := by
  simpa using sum_eq_of_finset_lem_138 Finset.univ (b := ![a, b]) (by simp [h, k])

def AuxStruct21 {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (σ ρ : ℂ ≃+* ℂ) (P Q : aux_sym_2504) (φ B : matrixZmodDef_42 p)
    (X : aux_sym_10380) : Prop :=
  (Q = P → AuxNs5938 σ P.τ φ) ∧ (AuxNs5938 (σ.trans ρ.symm) P.τ φ → (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆) → ∃ (g : SL(2, ℤ)) (R : aux_sym_2504),
    R.τ = g • P.τ ∧ R.c₄ = P.c₄ ∧ R.c₆ = P.c₆ ∧ (∀ a, a ≠ 0 → AuxNs1940 ι w 1 (R.x p a) (Q.x p a)) ∧
      aux_sym_27 p g.1 ∈ aux_sym_7570 φ B X P.τ Q.τ)

theorem aux_sym_302 (S : AuxNs163) (C : AuxNs39) (I : detRingHomComplexDef_2) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {P Q : aux_sym_2504} {φ B : matrixZmodDef_42 p} {X : aux_sym_10380}
    (c : auxDef_1821 p P.τ) (cm : auxDef_3070 P.τ) (pr : aux_sym_9908 X P.τ Q.τ → AuxNs369 X) {ι : L →+* ℂ} {O : ValuationSubring ℂ}
    (o : ∀ x, (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1))
    (g : w.valuation L (6 * p) = 1) (co : P.c₄ ∈ O) {q : ℕ} [Fact q.Prime] (aux_sym_1492 : 2 < q) (aux_sym_1323 : w.valuation L q = 1)
    (hq : aux_sym_9908 X P.τ Q.τ → ¬(p : ℤ) ∣ X.det → X.det = 1 ∨ ¬IsSquare (X.det : ZMod q))
    (m : ∀ N ∈ ({p, p * q} : Set ℕ), ∀ [NeZero N], zmodComplexDef_20 N ∈ ι.fieldRange ∧ ∀ a, a ≠ 0 → P.x N a ∈ ι.fieldRange)
    {s : L ≃ₐ[ℚ] L} (i : auxDef_11916 w s) {σ ρ : ℂ ≃+* ℂ} (e : ∀ x, σ (ι x) = ι (s x)) (h : AuxNs297 ρ P Q p B)
    (h4 : σ P.c₄ = Q.c₄) (aux_sym_10106 : σ P.c₆ = Q.c₆) :
    AuxStruct21 ι w σ ρ P Q φ B X := by
  have p1 : 1 < p := by omega
  have n1 : 1 < p * q := one_lt_mul'' p1 (by omega)
  have aux_sym_9003 : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p)⁻¹).1.2 (by rw [map_inv₀, g, inv_one])
  have aux_sym_6212 : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O := by
    simpa [map_ofNat, mul_assoc] using (o (6 * p * q)⁻¹).1.2 (by rw [map_inv₀, map_mul, g, aux_sym_1323, mul_one, inv_one])
  have k : ∀ z ∈ ι.fieldRange, z ∈ O → σ z - z ∈ O.nonunits ∧ σ (σ z) - z ∈ O.nonunits := by
    rintro _ ⟨y, rfl⟩ a
    have a1 := i y ((o y).1.1 a)
    have a2 := i (s y) (by simpa using Valuation.map_add_le _ a1.le ((o y).1.1 a))
    simp only [e, ← map_sub, (o _).2]
    exact ⟨a1, by simpa using Valuation.map_add_lt _ a2 a1⟩
  have r : ∀ N ∈ ({p, p * q} : Set ℕ), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → ringHomDef_52 O σ P N ∧ ringHomDef_52 O (σ.trans σ) P N ∧
      ∃ M, AuxNs297 σ P Q N M ∧ M.det = 1 := fun N a n o => by
    have : NeZero N := ⟨by omega⟩
    have t := fun v aux_sym_6589 => k _ ((m N a).2 v aux_sym_6589) (S O N P n o co v aux_sym_6589).1
    obtain ⟨M, b⟩ := ((C σ P).2 Q cm h4 aux_sym_10106).2 N n
    exact ⟨fun v aux_sym_6589 => (t v aux_sym_6589).1, fun v aux_sym_6589 => (t v aux_sym_6589).2, M,
      ⟨b.1, eq_of_zmod_complex_lem_3 n o (b.2 ▸ (k _ (m N a).1 ((O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le
        (NeZero.ne N)).1 (by rw [← map_pow, (aux_lem_14415 N).pow_eq_one, map_one])).le)).1)⟩⟩
  obtain ⟨aux_sym_7635, aux_sym_4725, M, a1, a2⟩ := r p (by simp) p1 aux_sym_9003
  obtain ⟨-, aux_sym_5959, M', aux_sym_8407, aux_sym_6691⟩ := r _ (by simp) n1 aux_sym_6212
  refine ⟨?_, fun fx ne => ?_⟩
  · rintro rfl
    exact ⟨Q, Q, M, 1, rfl, rfl, a1, by rcases (aux_sym_1626 S p1 aux_sym_9003 co rfl a1 aux_sym_7635).2.1 rfl with t | t <;> simp [t]⟩
  obtain ⟨g, rfl⟩ := AuxNs345.zmod_eq_of_det_lem (by omega) a2
  obtain ⟨R, r1, r2⟩ := aux_lem_11091 g P
  have two : ∀ n : ℕ, 2 < n → (2 : ZMod n) ≠ 0 := fun n t z => absurd (Nat.le_of_dvd two_pos
    ((ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast z))) (by omega)
  refine ⟨g, R, r1, (r2 p p1).1.symm, (r2 p p1).2.1.symm, fun a ha => ?_, a2 ▸ one_ne_zero,
    of_prime_lem_13 S cm fx (aux_lem_2665 a1 (aux_lem_9454 h)), fun hX d => aux_decl_181 S C I Fact.out c cm (pr hX) hX d (two q aux_sym_1492)
      (two p (by omega)) (hq hX d) aux_sym_6212 aux_sym_9003 co a1 aux_sym_8407 aux_sym_6691 aux_sym_7635 aux_sym_4725 aux_sym_5959 ne⟩
  have u := ne_zero_of_det_lem_2 (isUnit_nonsing_inv_det _ a1.2.2.1) ha
  have t1 := a1.2.2.2 _ u
  have t2 := (r2 p p1).2.2.2 _ u
  rw [mulVec_mulVec, mul_nonsing_inv _ a1.2.2.1, one_mulVec] at t1 t2
  obtain ⟨y, hy⟩ := (m p (by simp)).2 _ u
  refine ⟨y - s y, by rw [map_sub, ← e, hy, t1, ← t2]; rfl, ?_⟩
  have := i y ((o y).1.1 (hy ▸ (S O p P p1 aux_sym_9003 co _ u).1))
  rw [Valuation.map_sub_swap]
  by_cases z : s y - y = 0
  · simp [z]
  · rw [aux_lem_611 z, WithZero.exp_le_exp, neg_le_neg_iff]; exact aux_lem_281 z this

end AuxNs3512.H
