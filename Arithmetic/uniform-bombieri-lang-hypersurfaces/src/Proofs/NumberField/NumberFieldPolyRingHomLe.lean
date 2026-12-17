import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

namespace AuxNs3570

lemma aux_le_lem_5457 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma aux_le_lem_4886 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using aux_le_lem_5457 w hw (n : ℤ)

lemma aux_le_lem_96 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (aux_le_lem_5457 w hw k)

lemma aux_sym_4198 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := aux_le_lem_5457 w hw a
  have hb := aux_le_lem_5457 w hw b
  have hm1 := aux_le_lem_5457 w hw m
  have hn1 := aux_le_lem_5457 w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma aux_lem_476 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have aux_sym_8200 : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have aux_sym_3753 : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [aux_sym_8200, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (aux_le_lem_4886 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end AuxNs3570

namespace AuxNs3570

def aux_decl_365 (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma aux_lt_lem_496 (a b : ℤ) : 0 < aux_decl_365 a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma aux_lem_24479 (a b : ℤ) : (aux_decl_365 a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma aux_sym_3287 {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (aux_decl_365 a b : ℤ) a := by
  have hcop : Nat.Coprime (aux_decl_365 a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma aux_eq_lem_9183 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6549 (a * b) = aux_sym_6549 a * aux_decl_365 a b := by
  unfold aux_sym_6549 aux_decl_365
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma aux_sym_760 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (aux_decl_365 a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold aux_decl_365
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases aux_sym_4198 w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end AuxNs3570

namespace AuxNs3570

lemma aux_le_lem_6513 {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma aux_le_lem_7361 {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma le_of_poly_lem_27 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : polyPrimeDef_9) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : polyProdDef_14 f α) :
    w ((((f.discr : ℚ) / (aux_decl_365 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      aux_decl_97 w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ aux_decl_97 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (aux_decl_365 f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (aux_lt_lem_496 _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (aux_decl_365 f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases aux_sym_4198 w hw (aux_sym_3287 hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (aux_decl_365 f.discr f.leadingCoeff : K) := by
      have := aux_le_lem_96 w hw (aux_lem_24479 f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have h_step_25723 : 1 ≤ w (f.leadingCoeff : K) * aux_decl_97 w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have h_step_42658 : 1 ≤ aux_decl_97 w α * w (aux_decl_365 f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ h_step_42658

lemma le_of_poly_lem_23 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : polyPrimeDef_9) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : polyProdDef_14 f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ aux_decl_97 w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have h_step_37854 : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos h_step_37854 _)]
  nlinarith

end AuxNs3570

namespace AuxNs3570

lemma le_of_poly_lem_76 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : polyPrimeDef_9) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : polyProdDef_14 f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (aux_decl_365 f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ aux_decl_97 w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ aux_decl_97 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have h_step_37854 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h_step_3140 : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast h_step_37854)
  have h_step_37703 : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (aux_decl_365 f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (aux_lt_lem_496 _ _).ne')
  have aux_sym_1538 := aux_le_lem_4886 w hw d
  have hD1 := aux_le_lem_5457 w hw f.discr
  have hA1 := aux_le_lem_5457 w hw f.leadingCoeff
  have h_step_45511 := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos h_step_3140 hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (aux_decl_365 f.leadingCoeff f.discr : K) = 1 := by
      rcases aux_sym_4198 w hw (aux_sym_3287 h_step_37854 f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := aux_le_lem_6513 hD1 (mul_nonneg h_step_3140.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have h_step_39703 : w (f.discr : K) ≤ w (aux_decl_365 f.leadingCoeff f.discr : K) := by
      have := aux_le_lem_96 w hw (aux_lem_24479 f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases aux_sym_6200 : 1 ≤ aux_decl_97 w α
    · nlinarith
    · push Not at aux_sym_6200
      have h_step_17099 : aux_decl_97 w α ^ 2 ≤ aux_decl_97 w α := by nlinarith
      have h_step_48656 : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, h_step_54600, hwl⟩ := aux_lem_476 w hw hD h_step_48656
      have h_step_22731 : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := aux_le_lem_96 w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [aux_sym_760 w hw hD hl h_step_54600 h_step_22731 hwl]
      have h_step_53748 : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have h_step_42921 : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases aux_sym_4198 w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have h_step_27260 : w (d : K) ≤ w (l : K) := by
          have := aux_le_lem_96 w hw h_step_42921
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm aux_sym_1538 (not_lt.mp hdl)
        have h_step_54981 := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) aux_sym_6200
        have aux_sym_5406 : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one h_step_53748.le hwl.le (by omega)
        have := aux_le_lem_7361 h_step_37703.le h_step_53748.le hW (by linarith) h2
        rw [hd']
        nlinarith

end AuxNs3570

namespace AuxNs3570

lemma aux_lem_437 {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma aux_le_lem_1871 {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (aux_sym_8036 : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [aux_sym_8036])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma aux_eq_lem_11947 {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra aux_sym_8036
  have h := Multiset.card_le_card (aux_le_lem_1871 (aux_lem_437 ha) (aux_lem_437 hb) aux_sym_8036)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma aux_sym_2699 (h_step_42762 : polyAlgHomFinsetDef) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (aux_sym_8036 : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (aux_le_lem_1871 (aux_lem_437 ha) (aux_lem_437 hb) aux_sym_8036)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : polyProdDef_14 f ![α, β] := by
    unfold polyProdDef_14
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := h_step_42762 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end AuxNs3570

namespace AuxNs3570

lemma aux_le_lem_3013 {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma aux_lem_27859 {x aux_sym_7990 R h_step_46167 aux_sym_4307 P Y aux_sym_4684 : ℝ} (hBc : 0 ≤ aux_sym_7990) (h_step_22698 : 0 ≤ h_step_46167) (h_step_16192 : 0 ≤ aux_sym_4307)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ aux_sym_4684) (hR : R = aux_sym_4307 * P)
    (h : x ≤ aux_sym_7990 * (R * h_step_46167) * (Y / P)) : x ≤ aux_sym_7990 * aux_sym_4684 * (aux_sym_4307 * Y) * h_step_46167 := by
  have e : aux_sym_7990 * (aux_sym_4307 * P * h_step_46167) * (Y / P) = aux_sym_7990 * (aux_sym_4307 * Y) * h_step_46167 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ aux_sym_7990 * (aux_sym_4307 * Y) * h_step_46167 := by positivity
  nlinarith

lemma aux_le_lem_462 {x aux_sym_7990 R h_step_46167 aux_sym_4330 aux_sym_4307 Y a aux_sym_4684 : ℝ} (hBc : 0 ≤ aux_sym_7990) (h_step_22698 : 0 ≤ h_step_46167) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ aux_sym_4684) (hR : R ≤ aux_sym_4330 * aux_sym_4307) (h_step_12408 : 0 ≤ R)
    (h : x ≤ aux_sym_7990 * (R * h_step_46167) * (Y / a)) : a * x ≤ aux_sym_7990 * aux_sym_4684 * aux_sym_4330 * (aux_sym_4307 * Y) * h_step_46167 := by
  have e : a * (aux_sym_7990 * (R * h_step_46167) * (Y / a)) = aux_sym_7990 * R * Y * h_step_46167 := by
    field_simp
  have h1 : a * x ≤ aux_sym_7990 * R * Y * h_step_46167 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : aux_sym_7990 * R * Y * h_step_46167 ≤ aux_sym_7990 * (aux_sym_4330 * aux_sym_4307) * Y * h_step_46167 := by
    gcongr
  have : 0 ≤ aux_sym_7990 * (aux_sym_4330 * aux_sym_4307) * Y * h_step_46167 := by
    have : 0 ≤ aux_sym_4330 * aux_sym_4307 := le_trans h_step_12408 hR
    positivity
  nlinarith

lemma aux_le_lem_5249 {x aux_sym_7990 R h_step_46167 aux_sym_4330 P Y a aux_sym_4684 : ℝ} (hBc : 0 ≤ aux_sym_7990) (h_step_22698 : 0 ≤ h_step_46167) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ aux_sym_4684) (h_step_11615 : aux_sym_4330 ≤ a) (hR : R = aux_sym_4330 * P)
    (h : x ≤ aux_sym_7990 * (R * h_step_46167) * (aux_sym_4684 * Y / (a * P))) :
    a * x ≤ aux_sym_7990 * aux_sym_4684 * aux_sym_4330 * Y * h_step_46167 ∧ x ≤ aux_sym_7990 * aux_sym_4684 * Y * h_step_46167 := by
  have e : a * (aux_sym_7990 * (aux_sym_4330 * P * h_step_46167) * (aux_sym_4684 * Y / (a * P))) = aux_sym_7990 * aux_sym_4684 * aux_sym_4330 * Y * h_step_46167 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ aux_sym_7990 * aux_sym_4684 * aux_sym_4330 * Y * h_step_46167 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : aux_sym_7990 * aux_sym_4684 * aux_sym_4330 * Y * h_step_46167 ≤ a * (aux_sym_7990 * aux_sym_4684 * Y * h_step_46167) := by
    have : 0 ≤ aux_sym_7990 * aux_sym_4684 * Y * h_step_46167 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (aux_sym_7990 * aux_sym_4684 * Y * h_step_46167) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end AuxNs3570

namespace AuxNs3570

lemma aux_sym_105 (h_step_42762 : polyAlgHomFinsetDef) (hS : aux_decl_493) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * aux_sym_8815 f * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * aux_sym_6549 f.leadingCoeff *
        min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) *
          aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have h_step_37854 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs h_step_37854
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have aux_sym_4074 : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have h_step_33768 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases aux_sym_8036 : α = β
    · rw [aux_sym_8036, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (aux_sym_2699 h_step_42762 hfd ha hb aux_sym_8036)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, aux_sym_4074]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have h_step_11615 : 1 ≤ aux_sym_6549 f.leadingCoeff := (hS.1 _).1
  have h_step_16192 : 1 ≤ aux_sym_6549 f.discr := (hS.1 _).1
  have hdb : aux_sym_8815 f = min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) := by
    unfold aux_sym_8815
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (aux_sym_6549 f.discr * √|(f.discr : ℝ)|) :=
    le_min h_step_33768 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have h_step_33797 : 1 ≤ aux_sym_6549 f.leadingCoeff * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end AuxNs3570

theorem AuxNs3570 : auxDef_2069 := by
  intro h_step_42762 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases aux_sym_5488 : d = 2
    · subst aux_sym_5488
      exact ⟨1, fun f hfd hD α hα β hβ => AuxNs3570.aux_sym_105 h_step_42762 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [AuxNs3570.aux_eq_lem_11947 (by omega) hα hβ]
      simp
  · obtain ⟨aux_sym_7990, h_step_45533, hBc⟩ := hC d ε hε
    refine ⟨aux_sym_7990 * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have h_step_37854 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (AuxNs3570.aux_decl_365 f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast AuxNs3570.aux_lt_lem_496 _ _
    have h_step_9506 : (0 : ℝ) < (AuxNs3570.aux_decl_365 f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast AuxNs3570.aux_lt_lem_496 _ _
    have h_step_4046 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_step_37854)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (AuxNs3570.aux_decl_365 f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (AuxNs3570.aux_lt_lem_496 _ _).ne')))
      (fun K _ _ γ w hγ =>
        AuxNs3570.le_of_poly_lem_27 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_step_37854)))
      (fun K _ _ γ w hγ =>
        AuxNs3570.le_of_poly_lem_23 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have aux_sym_1252 := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (AuxNs3570.aux_decl_365 f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast h_step_37854)
          (by exact_mod_cast (AuxNs3570.aux_lt_lem_496 _ _).ne')))
      (fun K _ _ γ w hγ =>
        AuxNs3570.le_of_poly_lem_76 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) := (hS1 _).1
    have h_step_52087 : aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε) =
        aux_sym_6549 (f.leadingCoeff * f.discr) * aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have h_step_22698 : 0 ≤ aux_sym_6549 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := AuxNs3570.aux_eq_lem_9183 h_step_37854 hD
    have h_step_30612 : aux_sym_6549 (f.leadingCoeff * f.discr) =
        aux_sym_6549 f.discr * AuxNs3570.aux_decl_365 f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact AuxNs3570.aux_eq_lem_9183 hD h_step_37854
    have h_step_31068 : aux_sym_6549 (f.leadingCoeff * f.discr) ≤ aux_sym_6549 f.leadingCoeff * aux_sym_6549 f.discr :=
      (hS1 _).2.2 _
    have h_step_34570 : 1 ≤ aux_sym_6549 f.discr := (hS1 _).1
    have h_step_21974 : aux_sym_6549 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_step_37854
    have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [h_step_52087] at r1 r2 aux_sym_1252
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 aux_sym_1252
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at aux_sym_1252
    have aux_sym_4200 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [aux_sym_4200] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have aux_sym_8407 := AuxNs3570.aux_lem_27859 h_step_45533 h_step_22698 (by linarith) (by positivity) hP1 aux_sym_1538 h_step_30612 r1
    have aux_sym_6691 := AuxNs3570.aux_le_lem_462 h_step_45533 h_step_22698 (Real.sqrt_nonneg _) h_step_4046 aux_sym_1538 h_step_31068
      (by linarith) r2
    obtain ⟨aux_sym_5404, aux_sym_9087⟩ := AuxNs3570.aux_le_lem_5249 h_step_45533 h_step_22698 (abs_nonneg _) h_step_4046 h_step_9506
      (by linarith) h_step_21974 hRA aux_sym_1252
    unfold aux_sym_8815
    rw [hfd]
    exact ⟨AuxNs3570.aux_le_lem_3013 aux_sym_9087 aux_sym_8407, AuxNs3570.aux_le_lem_3013 aux_sym_5404 aux_sym_6691⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
