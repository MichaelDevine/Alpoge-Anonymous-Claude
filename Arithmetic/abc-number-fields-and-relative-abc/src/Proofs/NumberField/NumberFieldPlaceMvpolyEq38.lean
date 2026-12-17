import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceFinrankLe91

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

section AuxNs1114
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeff_eq_of_mvpoly_lem_54 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma mvpoly_coeff_eq_zero_lem_7 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma aeval_of_mvpoly_lem_8 {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : AuxNs6423 m p 0) :
    AuxNs6423 m (aeval f p) 0 := by
  intro ν hν
  simp only [mvpoly_coeff_eq_zero_lem_7]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have aux_sym_8921 : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [mvpoly_coeff_eq_zero_lem_7] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma mvpoly_lem_20 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma mvpoly_lem_151 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aeval_eq_of_mvpoly_lem_21 (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def mvpolyCoeffSumDef_29 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma coeff_lt_of_mvpoly_lem_3 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (mvpolyCoeffSumDef_29 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [mvpolyCoeffSumDef_29, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma mvpoly_lt_lem_10 (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (mvpolyCoeffSumDef_29 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end AuxNs1114

section AuxNs2209
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma aux_lt_lem_762 : 0 < finrankExpDef F := by
  unfold finrankExpDef
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma le_of_place_lem_37 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma aux_lem_14106 (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ finrankExpDef F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, aux_sym_6589, h_step_18966⟩ :=
    aux_lem_26868 F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp aux_sym_6589
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := h_step_18966 w
  rwa [he] at h

private lemma aux_lem_1573 {γ : 𝓞 F} {β : ℝ} (hβ : finrankExpDef F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : finrankExpDef F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (le_of_place_lem_115 w _) aux_lt_lem_762.le).trans hβ

private lemma aux_lem_11190 (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : finrankExpDef F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := aux_lem_14106 γ hγ c 0
  refine ⟨t, le_of_place_lem_37 _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (aux_lem_1573 hβ w)

private lemma aux_lem_28653 (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : finrankExpDef F * house (γ : F) ≤ Real.exp β) (h_step_22145 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := aux_lem_14106 γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have h_step_18966 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((aux_lem_1573 hβ w).trans (Real.exp_le_exp.mpr h_step_22145))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end AuxNs2209

theorem aux_lem_12456 : numberFieldMvpolyExpDef_5 := by
  intro F _ _ r m s i₁ i₂ γ β A hm aux_sym_8036 hγ h_step_31635 aux_sym_8385 hβ h_step_22145
  choose a₀ P₀ hP₀ using aux_sym_8385
  choose τ hτ using aux_lem_11190 γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := aux_lem_28653 γ hγ hβ h_step_22145 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    aux_sym_6628 s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else mvpolyCoeffSumDef_29 (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => mvpolyCoeffSumDef_29 (g i) m (fun c => -τ c)
  have aux_sym_5010 : ∀ i, AuxNs6423 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, mvpoly_coeff_eq_zero_lem_7]
  have hg2 : ∀ i, AuxNs6423 2 (g i) 0 := fun i => aeval_of_mvpoly_lem_8 L' (mvpoly_lem_151 i₁ a) (aux_sym_5010 i)
  have h_step_48459 : ∀ i, aeval L (g i) = q i := fun i => aeval_eq_of_mvpoly_lem_21 i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → AuxNs6423 m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, coeff_lt_of_mvpoly_lem_3,
      mvpoly_coeff_eq_zero_lem_7]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have h_step_35130 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := h_step_35130
            aux_sym_3161 := ?_
            place_exp_fld := ?_
            aux_sym_5991 := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i aux_sym_3241
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, aux_sym_3241, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ aux_sym_8036.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, mvpoly_lt_lem_10 _ (by omega) _⟩
      rw [coeff_lt_of_mvpoly_lem_3]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, coeff_lt_of_mvpoly_lem_3]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := h_step_31635 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aeval_of_mvpoly_lem_8 L (mvpoly_lem_20 i₁ a) (hD i hi)
    have h_step_2030 : mvpolyAevalDef_49 i₁ a h i = aux_sym_6628 s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : mvpolyAevalDef_49 i₁ a h i = L i + aeval L (h i) := by
        simp [mvpolyAevalDef_49, L]
      rw [e1, map_sub, map_sub, h_step_48459, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : aux_sym_6628 s (P₀ i + P') = aux_sym_6628 s (P₀ i) + aux_sym_6628 s P' := by
      simp [aux_sym_6628, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [mvpoly_coeff_eq_zero_lem_7] at h0
    rw [e2, h_step_2030, coeff_sub, coeff_eq_of_mvpoly_lem_54, coeff_eq_of_mvpoly_lem_54, hP' ν hν, h0, sub_zero]

theorem aux_lem_12592 : numberFieldMvpolyExpDef_5 := aux_lem_12456

end aux_sym_5167.aux_sym_10058

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def aux_decl_313 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma coeff_iff_of_mvpoly_lem_7 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ aux_decl_313 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma iff_of_mvpoly_lem_38 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    AuxNs6423 m p q ↔ p - q ∈ aux_decl_313 R r m := by
  simp only [AuxNs6423, coeff_iff_of_mvpoly_lem_7, coeff_sub, sub_eq_zero]

private lemma aux_le_lem_7706 {k l : ℕ} (aux_sym_8910 : k ≤ l) : aux_decl_313 R r l ≤ aux_decl_313 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ aux_sym_8910)

private lemma mem_of_mvpoly_lem_19 (p : MvPolynomial (Fin r) R) : p ∈ aux_decl_313 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mem_of_mvpoly_lem_47 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ aux_decl_313 R r k) (hq : q ∈ aux_decl_313 R r l) : p * q ∈ aux_decl_313 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mvpoly_mem_lem_23 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ aux_decl_313 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma eq_zero_of_mvpoly_lem_39 {p : MvPolynomial (Fin r) R} (hp : p ∈ aux_decl_313 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma mem_of_mvpoly_lem_105 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ aux_decl_313 R r k)
    (n : ℕ) : p ^ n ∈ aux_decl_313 R r (n * k) := by
  induction n with
  | zero => simpa using mem_of_mvpoly_lem_19 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mem_of_mvpoly_lem_47 ih hp

private lemma sum_prod_mem_of_mvpoly_lem_14 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ aux_decl_313 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_of_mvpoly_lem_19 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := mem_of_mvpoly_lem_105 (hA j) (d j)
    rw [mul_one] at h
    exact mem_of_mvpoly_lem_47 h ih

private lemma mem_of_mvpoly_lem_67 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ aux_decl_313 R r k) : bind₁ A p ∈ aux_decl_313 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (aux_le_lem_7706 ?_ (sum_prod_mem_of_mvpoly_lem_14 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma mem_of_mvpoly_lem_72 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ aux_decl_313 R r 1) (hx : x ∈ aux_decl_313 R r 1) (hax : a - x ∈ aux_decl_313 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ aux_decl_313 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (aux_le_lem_7706 ?_ (mem_of_mvpoly_lem_47 hax (mem_of_mvpoly_lem_105 ha n)))
      (aux_le_lem_7706 ?_ (mem_of_mvpoly_lem_47 hx ih)) <;> omega

private lemma sum_prod_mem_of_mvpoly_lem_10 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ aux_decl_313 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := mem_of_mvpoly_lem_72 (hA j) (mvpoly_mem_lem_23 j) (h_step_34477 j) (d j)
    have h2 := mem_of_mvpoly_lem_105 (mvpoly_mem_lem_23 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (aux_le_lem_7706 ?_ (mem_of_mvpoly_lem_47 h1 (sum_prod_mem_of_mvpoly_lem_14 hA s d)))
      (aux_le_lem_7706 ?_ (mem_of_mvpoly_lem_47 h2 ih)) <;> omega

private lemma mem_of_mvpoly_lem_104 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ aux_decl_313 R r k) :
    bind₁ A p - p ∈ aux_decl_313 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (aux_le_lem_7706 ?_ (sum_prod_mem_of_mvpoly_lem_10 hA h_step_34477 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma mem_of_mvpoly_ideal_lem_9 {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def aux_sym_3781 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma eq_of_mvpoly_lem_94 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    aux_sym_3781 A p = p - bind₁ A p := rfl

private lemma mem_of_mvpoly_lem_46 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ aux_decl_313 R r k) (n : ℕ) :
    (aux_sym_3781 A ^ n) p ∈ aux_decl_313 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, eq_of_mvpoly_lem_94, ← neg_sub, ← add_assoc]
    exact neg_mem (mem_of_mvpoly_lem_104 hA h_step_34477 ih)

private def finsetSumDef_139 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, aux_sym_3781 A ^ n) (X i)

private lemma mem_of_mvpoly_lem_13 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) (m : ℕ)
    (i : Fin r) : finsetSumDef_139 A m i ∈ aux_decl_313 R r 1 := by
  rw [finsetSumDef_139, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    aux_le_lem_7706 (by omega) (mem_of_mvpoly_lem_46 hA h_step_34477 (mvpoly_mem_lem_23 i) n)

private lemma mem_of_mvpoly_lem_26 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (finsetSumDef_139 A m i) - X i ∈ aux_decl_313 R r m := by
  have key := mul_neg_geom_sum (aux_sym_3781 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - aux_sym_3781 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [finsetSumDef_139, h, sub_sub_cancel_left]
  simpa using neg_mem (mem_of_mvpoly_lem_46 hA h_step_34477 (mem_of_mvpoly_lem_19 (X i)) m)

private lemma mem_of_mvpoly_lem_60 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (finsetSumDef_139 A m) y) - y ∈ aux_decl_313 R r m := by
  have h := mem_of_mvpoly_ideal_lem_9 (A := fun i => bind₁ A (finsetSumDef_139 A m i)) (B := X)
    (mem_of_mvpoly_lem_26 hA h_step_34477 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_of_mvpoly_lem_34 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ aux_decl_313 R r m) : x ∈ aux_decl_313 R r m := by
  suffices ∀ k ≤ m, x ∈ aux_decl_313 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_of_mvpoly_lem_19 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (aux_le_lem_7706 hk hx)
      (mem_of_mvpoly_lem_104 hA h_step_34477 (ih (by omega)))

private lemma mem_of_mvpoly_lem_93 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ aux_decl_313 R r 1) (h_step_34477 : ∀ j, A j - X j ∈ aux_decl_313 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (finsetSumDef_139 A m) (bind₁ A y) - y ∈ aux_decl_313 R r m := by
  refine mem_of_mvpoly_lem_34 hA h_step_34477 ?_
  rw [map_sub]
  exact mem_of_mvpoly_lem_60 hA h_step_34477 m (bind₁ A y)

private def aux_sym_4519 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma eq_of_mvpoly_lem_101 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (aux_sym_4519 i₁ a) (bind₁ (aux_sym_4519 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (aux_sym_4519 i₁ a) (aux_sym_4519 i₁ (-a) i)) = X := by
    funext i
    simp only [aux_sym_4519, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma aux_mem_lem_2233 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    aux_sym_4519 i₁ a j ∈ aux_decl_313 R r 1 :=
  Ideal.sub_mem _ (mvpoly_mem_lem_23 j) (Ideal.mul_mem_left _ _ (mvpoly_mem_lem_23 i₁))

private lemma aeval_eq_of_mvpoly_lem_214 (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvpolyAevalDef_49 i₁ a h) η = bind₁ (aux_sym_4519 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem aux_lem_6314 : mvpolyDef_266 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ aux_decl_313 R r 2 := fun i => by simpa using iff_of_mvpoly_lem_38.1 (hh i)
  have h_step_44191 : ∀ i, F i - X i ∈ aux_decl_313 R r 2 := fun i => by simpa [hF] using h2 i
  have aux_sym_2568 : ∀ i, F i ∈ aux_decl_313 R r 1 := fun i =>
    Ideal.add_mem _ (mvpoly_mem_lem_23 i) (aux_le_lem_7706 (by omega) (h2 i))
  have hΨ := mem_of_mvpoly_lem_13 aux_sym_2568 h_step_44191 m
  refine ⟨fun i => bind₁ (finsetSumDef_139 F m) (aux_sym_4519 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact eq_zero_of_mvpoly_lem_39 (mem_of_mvpoly_lem_67 hΨ (aux_mem_lem_2233 i₁ (-a) i))
  · exact eq_zero_of_mvpoly_lem_39 (mem_of_mvpoly_lem_67 (aux_mem_lem_2233 i₁ a) (aux_sym_2568 i))
  · have e := eq_of_mvpoly_lem_101 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [iff_of_mvpoly_lem_38, aeval_eq_of_mvpoly_lem_214, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact mem_of_mvpoly_lem_93 aux_sym_2568 h_step_44191 m η
  · have key := mem_of_mvpoly_lem_67 (aux_mem_lem_2233 i₁ a)
      (mem_of_mvpoly_lem_60 aux_sym_2568 h_step_44191 m (bind₁ (aux_sym_4519 i₁ (-a)) η))
    rw [map_sub, eq_of_mvpoly_lem_101 ha] at key
    rw [iff_of_mvpoly_lem_38, aeval_eq_of_mvpoly_lem_214, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end aux_sym_5167.aux_sym_10058

end
