import Proofs.NumberField.NumberFieldPlaceMvpoly17
import Proofs.NumberField.NumberFieldPlaceFinrank5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs6645
open NumberField Module MvPolynomial Finset aux_sym_5167.aux_sym_10058

section AuxNs1114
variable {R : Type} [CommRing R] {r : ℕ}

theorem aux_sym_8018 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem aux_sym_5254 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem of_mvpoly_lem_88 (m : ℕ) (f : MvPolynomial (Fin r) R) : AuxNs6423 m f f := fun _ _ => rfl

theorem of_mvpoly_lem_432 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : AuxNs6423 m f g) : AuxNs6423 m g f :=
  fun κ hκ => (h κ hκ).symm

theorem of_mvpoly_lem_174 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : AuxNs6423 m f g)
    (h' : AuxNs6423 m g k) : AuxNs6423 m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem of_mvpoly_lem_468 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : AuxNs6423 m f f')
    (hg : AuxNs6423 m g g') : AuxNs6423 m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem of_mvpoly_lem_185 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : AuxNs6423 m f f')
    (hg : AuxNs6423 m g g') : AuxNs6423 m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem of_mvpoly_lem_423 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : AuxNs6423 m f f') (k : ℕ) :
    AuxNs6423 m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact of_mvpoly_lem_88 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact of_mvpoly_lem_185 ih hf

theorem prod_mem_of_mvpoly_finset_lem_4 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, AuxNs6423 m (f i) (f' i)) : AuxNs6423 m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_mvpoly_lem_88 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact of_mvpoly_lem_185 (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem aeval_of_mvpoly_lem_97 {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, AuxNs6423 m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    AuxNs6423 m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact of_mvpoly_lem_88 m _
  | add p q hp hq => rw [map_add, map_add]; exact of_mvpoly_lem_468 hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact of_mvpoly_lem_185 hp (h n)

theorem of_mvpoly_lem_276 {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : AuxNs6423 a f 0)
    (hg : AuxNs6423 b g 0) : AuxNs6423 (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, aux_sym_8018]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have aux_sym_8921 : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, aux_sym_8018, zero_mul]
  · rw [hg _ (by omega), aux_sym_8018, mul_zero]

theorem of_mvpoly_lem_234 {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : AuxNs6423 a f 0)
    (hab : b ≤ a) : AuxNs6423 b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem iff_of_mvpoly_lem_19 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    AuxNs6423 m f g ↔ AuxNs6423 m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [aux_sym_5254, h κ hκ, sub_self, aux_sym_8018]
  · intro h κ hκ; have := h κ hκ; rw [aux_sym_5254, aux_sym_8018, sub_eq_zero] at this; exact this

theorem aeval_of_mvpoly_lem_90 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : AuxNs6423 m f 0) :
    AuxNs6423 m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, AuxNs6423 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, aux_sym_8018]
  have aux_sym_5406 : ∀ i k, AuxNs6423 k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact of_mvpoly_lem_276 ih (h1 i)
  have aux_sym_8200 : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      AuxNs6423 (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact of_mvpoly_lem_276 (aux_sym_5406 a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, AuxNs6423 m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      AuxNs6423 m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := of_mvpoly_lem_468 (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have aux_sym_8921 : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), aux_sym_8018])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, aux_sym_8200 κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem aeval_of_mvpoly_lem_100 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : AuxNs6423 m f g) :
    AuxNs6423 m (aeval Φ f) (aeval Φ g) := by
  rw [iff_of_mvpoly_lem_19, ← map_sub]; exact aeval_of_mvpoly_lem_90 hΦ (iff_of_mvpoly_lem_19.1 h)

theorem of_mvpoly_ring_hom_lem_28 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : AuxNs6423 m f g) : AuxNs6423 m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem aux_sym_4266 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem of_mvpoly_ring_hom_lem_20 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : mvpolyAevalDef_61 m Φ G) :
    mvpolyAevalDef_61 m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, AuxNs6423 m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := of_mvpoly_ring_hom_lem_28 φ (h.2 (X i)).1
      rwa [aeval_X, aux_sym_4266, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact of_mvpoly_lem_88 m _
    | add p q hp hq => rw [map_add, map_add]; exact of_mvpoly_lem_468 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact of_mvpoly_lem_185 hp (hX n)
  · have hX : ∀ i, AuxNs6423 m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := of_mvpoly_ring_hom_lem_28 φ (h.2 (X i)).2
      rwa [aeval_X, aux_sym_4266, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact of_mvpoly_lem_88 m _
    | add p q hp hq => rw [map_add, map_add]; exact of_mvpoly_lem_468 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact of_mvpoly_lem_185 hp (hX n)

end AuxNs1114

section AuxNs6858
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem le_of_ring_hom_complex_lem (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem le_of_place_lem_12 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine le_of_ring_hom_complex_lem x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem aux_eq_zero_lem_1931 : house (0 : F) = 0 := by simp [house]

theorem aux_sym_7766 (x : F) : house (-x) = house x := by simp [house]

theorem aux_le_lem_3662 : house (1 : F) ≤ 1 :=
  le_of_ring_hom_complex_lem 1 zero_le_one fun φ => by simp

theorem aux_le_lem_4833 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  le_of_ring_hom_complex_lem _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem aux_le_lem_9696 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ finrankExpDef F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, aux_sym_6589, h_step_18966⟩ :=
    aux_lem_26868 F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp aux_sym_6589
  have hμ : 0 ≤ finrankExpDef F := by unfold finrankExpDef; positivity
  refine ⟨c, le_of_place_lem_12 _ fun w => ?_⟩
  have h := h_step_18966 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ finrankExpDef F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (le_of_place_lem_115 w _) hμ)

def finsetFinsuppDef_9 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem aux_mem_lem_2707 {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ finsetFinsuppDef_9 r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem card_le_lem_182 (m : ℕ) : ((finsetFinsuppDef_9 r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem card_le_of_finset_lem_38 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => aux_mem_lem_2707 (hs κ hκ)) (card_le_lem_182 m)

theorem exp_coeff_eq_of_mvpoly_lem_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    numberFieldMvpolyExpDef_6 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold numberFieldMvpolyExpDef_6
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, aux_eq_zero_lem_1931, zero_mul]

theorem le_of_mvpoly_lem_58 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ numberFieldMvpolyExpDef_6 ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem exp_coeff_le_of_mvpoly_lem_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ numberFieldMvpolyExpDef_6 ℓ η := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem_4 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem le_of_mvpoly_lem_89 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (f + g) ≤ numberFieldMvpolyExpDef_6 ℓ f + numberFieldMvpolyExpDef_6 ℓ g := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem_4 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    exp_coeff_eq_of_mvpoly_lem_4 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    exp_coeff_eq_of_mvpoly_lem_4 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem eq_of_mvpoly_lem_236 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : numberFieldMvpolyExpDef_6 ℓ (-f) = numberFieldMvpolyExpDef_6 ℓ f := by
  unfold numberFieldMvpolyExpDef_6
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, aux_sym_7766]

theorem le_of_mvpoly_lem_59 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (f - g) ≤ numberFieldMvpolyExpDef_6 ℓ f + numberFieldMvpolyExpDef_6 ℓ g := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_236 ℓ g]; exact le_of_mvpoly_lem_89 ℓ f (-g)

theorem sum_le_of_mvpoly_finset_lem_20 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, numberFieldMvpolyExpDef_6 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numberFieldMvpolyExpDef_6]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (le_of_mvpoly_lem_89 ℓ _ _).trans (add_le_add le_rfl ih)

theorem exp_le_lem_213 (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    numberFieldMvpolyExpDef_6 ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem_4 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem mvpoly_le_lem_278 (ℓ : ℝ) (c : F) : numberFieldMvpolyExpDef_6 ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := exp_le_lem_213 (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem le_of_mvpoly_lem_13 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (f * g) ≤ numberFieldMvpolyExpDef_6 ℓ f * numberFieldMvpolyExpDef_6 ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, numberFieldMvpolyExpDef_6 ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (exp_le_lem_213 _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (sum_le_of_mvpoly_finset_lem_20 _ _ _).trans (sum_le_sum fun p _ =>
          (sum_le_of_mvpoly_finset_lem_20 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = numberFieldMvpolyExpDef_6 ℓ f * numberFieldMvpolyExpDef_6 ℓ g := by rw [numberFieldMvpolyExpDef_6, numberFieldMvpolyExpDef_6, sum_mul_sum]

theorem mvpoly_le_lem_75 (ℓ : ℝ) : numberFieldMvpolyExpDef_6 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (mvpoly_le_lem_278 ℓ 1).trans aux_le_lem_3662

theorem le_of_mvpoly_lem_176 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    numberFieldMvpolyExpDef_6 ℓ (f ^ k) ≤ numberFieldMvpolyExpDef_6 ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mvpoly_le_lem_75 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_13 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (le_of_mvpoly_lem_58 _ _))

theorem prod_le_of_mvpoly_finset_lem (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, numberFieldMvpolyExpDef_6 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact mvpoly_le_lem_75 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (le_of_mvpoly_lem_13 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (le_of_mvpoly_lem_58 _ _))

theorem aeval_le_of_mvpoly_lem_16 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (aux_sym_8921 : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, numberFieldMvpolyExpDef_6 ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    numberFieldMvpolyExpDef_6 ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have h_step_12338 : ∀ κ ∈ p.support, numberFieldMvpolyExpDef_6 ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (le_of_mvpoly_lem_13 _ _ _).trans ?_
    refine mul_le_mul ((mvpoly_le_lem_278 _ _).trans (hc κ)) ?_ (le_of_mvpoly_lem_58 _ _) hc0
    refine (prod_le_of_mvpoly_finset_lem _ _ _).trans ?_
    calc ∏ i ∈ κ.support, numberFieldMvpolyExpDef_6 ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => le_of_mvpoly_lem_58 _ _) fun i _ =>
            (le_of_mvpoly_lem_176 _ _ _).trans (pow_le_pow_left₀ (le_of_mvpoly_lem_58 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (aux_sym_8921 κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc numberFieldMvpolyExpDef_6 ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, numberFieldMvpolyExpDef_6 ℓ (aeval y (monomial κ (p.coeff κ))) := sum_le_of_mvpoly_finset_lem_20 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum h_step_12338
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (card_le_of_finset_lem_38 _ aux_sym_8921) (by positivity)
    _ = _ := by ring

end AuxNs6858

end aux_sym_5167.aux_sym_10058.AuxNs6645
