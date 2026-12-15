import Proofs.WittSubspace.AllDegreesFormDataMvpolyPolyIdeal
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs1162
open NumberField Module MvPolynomial Finset Arithmetic2.AllDegreesForm

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

theorem mvpoly_poly_coeff_eq_zero_lem_64 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem coeff_eq_of_mvpoly_poly_lem_198 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem mvpoly_poly_eq_lem_570 (m : ℕ) (f : MvPolynomial (Fin r) R) : MatrixLinearTaylorNs6 m f f := fun _ _ => rfl

theorem mvpoly_poly_eq_lem_2478 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m f g) : MatrixLinearTaylorNs6 m g f :=
  fun κ hκ => (h κ hκ).symm

theorem witt_subspace_prop_of_mvpoly_poly_lem_132 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m f g)
    (h' : MatrixLinearTaylorNs6 m g k) : MatrixLinearTaylorNs6 m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem witt_subspace_prop_of_mvpoly_poly_lem_374 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 m f f')
    (hg : MatrixLinearTaylorNs6 m g g') : MatrixLinearTaylorNs6 m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem witt_subspace_prop_of_mvpoly_poly_lem_142 {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 m f f')
    (hg : MatrixLinearTaylorNs6 m g g') : MatrixLinearTaylorNs6 m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem witt_subspace_prop_of_mvpoly_poly_lem_332 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 m f f') (k : ℕ) :
    MatrixLinearTaylorNs6 m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact mvpoly_poly_eq_lem_570 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact witt_subspace_prop_of_mvpoly_poly_lem_142 ih hf

theorem prod_mem_of_mvpoly_poly_lem_10 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, MatrixLinearTaylorNs6 m (f i) (f' i)) : MatrixLinearTaylorNs6 m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mvpoly_poly_eq_lem_570 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact witt_subspace_prop_of_mvpoly_poly_lem_142 (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem witt_subspace_prop_of_mvpoly_poly_lem_322 {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, MatrixLinearTaylorNs6 m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    MatrixLinearTaylorNs6 m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact mvpoly_poly_eq_lem_570 m _
  | add p q hp hq => rw [map_add, map_add]; exact witt_subspace_prop_of_mvpoly_poly_lem_374 hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact witt_subspace_prop_of_mvpoly_poly_lem_142 hp (h n)

theorem witt_subspace_prop_of_mvpoly_poly_lem_218 {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 a f 0)
    (hg : MatrixLinearTaylorNs6 b g 0) : MatrixLinearTaylorNs6 (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, mvpoly_poly_coeff_eq_zero_lem_64]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have IsPolyCoeffNatDegLePred6 : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, mvpoly_poly_coeff_eq_zero_lem_64, zero_mul]
  · rw [hg _ (by omega), mvpoly_poly_coeff_eq_zero_lem_64, mul_zero]

theorem witt_subspace_prop_of_mvpoly_poly_lem_178 {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : MatrixLinearTaylorNs6 a f 0)
    (hab : b ≤ a) : MatrixLinearTaylorNs6 b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem witt_subspace_iff_of_mvpoly_poly_lem_2 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    MatrixLinearTaylorNs6 m f g ↔ MatrixLinearTaylorNs6 m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeff_eq_of_mvpoly_poly_lem_198, h κ hκ, sub_self, mvpoly_poly_coeff_eq_zero_lem_64]
  · intro h κ hκ; have := h κ hκ; rw [coeff_eq_of_mvpoly_poly_lem_198, mvpoly_poly_coeff_eq_zero_lem_64, sub_eq_zero] at this; exact this

theorem witt_subspace_prop_of_mvpoly_poly_lem_308 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : MatrixLinearTaylorNs6 m f 0) :
    MatrixLinearTaylorNs6 m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, MatrixLinearTaylorNs6 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, mvpoly_poly_coeff_eq_zero_lem_64]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i k, MatrixLinearTaylorNs6 k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact witt_subspace_prop_of_mvpoly_poly_lem_218 ih (h1 i)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      MatrixLinearTaylorNs6 (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact witt_subspace_prop_of_mvpoly_poly_lem_218 (deriv_coeff_nat_deg_le_lem_6 a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, MatrixLinearTaylorNs6 m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      MatrixLinearTaylorNs6 m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := witt_subspace_prop_of_mvpoly_poly_lem_374 (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have IsPolyCoeffNatDegLePred6 : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), mvpoly_poly_coeff_eq_zero_lem_64])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, mvpoly_poly_tot_deg_le_lem_206 κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1074 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : MatrixLinearTaylorNs6 m f g) :
    MatrixLinearTaylorNs6 m (aeval Φ f) (aeval Φ g) := by
  rw [witt_subspace_iff_of_mvpoly_poly_lem_2, ← map_sub]; exact witt_subspace_prop_of_mvpoly_poly_lem_308 hΦ (witt_subspace_iff_of_mvpoly_poly_lem_2.1 h)

theorem witt_subspace_prop_of_mvpoly_poly_lem_316 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 m f g) : MatrixLinearTaylorNs6 m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem witt_subspace_eq_of_mvpoly_poly_lem_162 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem witt_subspace_eq_of_mvpoly_poly_lem_284 {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : IsMvpolyPolyMvpolyEqZeroPred2 m Φ G) :
    IsMvpolyPolyMvpolyEqZeroPred2 m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, MatrixLinearTaylorNs6 m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := witt_subspace_prop_of_mvpoly_poly_lem_316 φ (h.2 (X i)).1
      rwa [aeval_X, witt_subspace_eq_of_mvpoly_poly_lem_162, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact mvpoly_poly_eq_lem_570 m _
    | add p q hp hq => rw [map_add, map_add]; exact witt_subspace_prop_of_mvpoly_poly_lem_374 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact witt_subspace_prop_of_mvpoly_poly_lem_142 hp (hX n)
  · have hX : ∀ i, MatrixLinearTaylorNs6 m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := witt_subspace_prop_of_mvpoly_poly_lem_316 φ (h.2 (X i)).2
      rwa [aeval_X, witt_subspace_eq_of_mvpoly_poly_lem_162, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact mvpoly_poly_eq_lem_570 m _
    | add p q hp hq => rw [map_add, map_add]; exact witt_subspace_prop_of_mvpoly_poly_lem_374 hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact witt_subspace_prop_of_mvpoly_poly_lem_142 hp (hX n)

end ConvexMeasureNs280

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem witt_subspace_le_of_norm_lem (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem witt_subspace_le_of_inf_place_lem_6 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine witt_subspace_le_of_norm_lem x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem combinatorics_graph_eq_zero_lem_558 : house (0 : F) = 0 := by simp [house]

theorem prod_le_lem_174 (x : F) : house (-x) = house x := by simp [house]

theorem abs_le_lem_818 : house (1 : F) ≤ 1 :=
  witt_subspace_le_of_norm_lem 1 zero_le_one fun φ => by simp

theorem abs_exists_lem_260 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  witt_subspace_le_of_norm_lem _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem witt_subspace_le_lem_1224 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ finrankExpDef_4 F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_3334⟩ :=
    matrix_linear_eq_lem_11342 F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp core_arithmetic_eq_lem_15176
  have hμ : 0 ≤ finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  refine ⟨c, witt_subspace_le_of_inf_place_lem_6 _ fun w => ?_⟩
  have h := h_eq_hyp_3334 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ finrankExpDef_4 F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (inf_place_le_lem_24 w _) hμ)

def IsDegLtPred (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem card_deg_le_lem_10 {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ IsDegLtPred r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem card_le_lem_498 (m : ℕ) : ((IsDegLtPred r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem card_le_of_deg_lem_2 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => card_deg_le_lem_10 (hs κ hκ)) (card_le_lem_498 m)

theorem exp_coeff_mem_of_mvpoly_poly_lem_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    expSuppCoeffDef ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold expSuppCoeffDef
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, combinatorics_graph_eq_zero_lem_558, zero_mul]

theorem mvpoly_poly_exp_le_lem_16 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ expSuppCoeffDef ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem exp_coeff_le_of_mvpoly_poly_lem_4 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ expSuppCoeffDef ℓ η := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem witt_subspace_le_of_mvpoly_poly_lem_36 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (f + g) ≤ expSuppCoeffDef ℓ f + expSuppCoeffDef ℓ g := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem mvpoly_poly_supp_le_lem_138 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : expSuppCoeffDef ℓ (-f) = expSuppCoeffDef ℓ f := by
  unfold expSuppCoeffDef
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, prod_le_lem_174]

theorem witt_subspace_le_of_mvpoly_poly_lem_28 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (f - g) ≤ expSuppCoeffDef ℓ f + expSuppCoeffDef ℓ g := by
  rw [sub_eq_add_neg, ← mvpoly_poly_supp_le_lem_138 ℓ g]; exact witt_subspace_le_of_mvpoly_poly_lem_36 ℓ f (-g)

theorem sum_le_of_mvpoly_poly_lem_66 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expSuppCoeffDef ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expSuppCoeffDef]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (witt_subspace_le_of_mvpoly_poly_lem_36 ℓ _ _).trans (add_le_add le_rfl ih)

theorem exp_deg_le_lem_2 (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    expSuppCoeffDef ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem_6 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem mvpoly_poly_le_lem_274 (ℓ : ℝ) (c : F) : expSuppCoeffDef ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := exp_deg_le_lem_2 (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem witt_subspace_le_of_mvpoly_poly_lem_4 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (f * g) ≤ expSuppCoeffDef ℓ f * expSuppCoeffDef ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, expSuppCoeffDef ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (exp_deg_le_lem_2 _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (sum_le_of_mvpoly_poly_lem_66 _ _ _).trans (sum_le_sum fun p _ =>
          (sum_le_of_mvpoly_poly_lem_66 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = expSuppCoeffDef ℓ f * expSuppCoeffDef ℓ g := by rw [expSuppCoeffDef, expSuppCoeffDef, sum_mul_sum]

theorem mvpoly_poly_le_lem_68 (ℓ : ℝ) : expSuppCoeffDef ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (mvpoly_poly_le_lem_274 ℓ 1).trans abs_le_lem_818

theorem witt_subspace_le_of_mvpoly_poly_lem_76 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    expSuppCoeffDef ℓ (f ^ k) ≤ expSuppCoeffDef ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mvpoly_poly_le_lem_68 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_exp_le_lem_16 _ _))

theorem prod_le_of_mvpoly_poly_lem (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    expSuppCoeffDef ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, expSuppCoeffDef ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact mvpoly_poly_le_lem_68 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_exp_le_lem_16 _ _))

theorem witt_subspace_le_of_mvpoly_poly_lem_60 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (IsPolyCoeffNatDegLePred6 : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, expSuppCoeffDef ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    expSuppCoeffDef ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have h_abs_hyp_36 : ∀ κ ∈ p.support, expSuppCoeffDef ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (witt_subspace_le_of_mvpoly_poly_lem_4 _ _ _).trans ?_
    refine mul_le_mul ((mvpoly_poly_le_lem_274 _ _).trans (hc κ)) ?_ (mvpoly_poly_exp_le_lem_16 _ _) hc0
    refine (prod_le_of_mvpoly_poly_lem _ _ _).trans ?_
    calc ∏ i ∈ κ.support, expSuppCoeffDef ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => mvpoly_poly_exp_le_lem_16 _ _) fun i _ =>
            (witt_subspace_le_of_mvpoly_poly_lem_76 _ _ _).trans (pow_le_pow_left₀ (mvpoly_poly_exp_le_lem_16 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (IsPolyCoeffNatDegLePred6 κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc expSuppCoeffDef ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, expSuppCoeffDef ℓ (aeval y (monomial κ (p.coeff κ))) := sum_le_of_mvpoly_poly_lem_66 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum h_abs_hyp_36
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (card_le_of_deg_lem_2 _ IsPolyCoeffNatDegLePred6) (by positivity)
    _ = _ := by ring

end ConvexMeasureNs2232

end Arithmetic2.AllDegreesForm.WittSubspaceNs1162
