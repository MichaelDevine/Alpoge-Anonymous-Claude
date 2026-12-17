module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq35
import Proofs.IntermediateField.IntermediateFieldPolyMatrix17

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

namespace AuxNs3548

theorem aux_le_lem_986 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem aux_le_lem_3398 {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : 1 ≤ c) : x ≤ c * (1 + x) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

theorem aux_le_lem_1970 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_22 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have := aux_le_lem_1970 hG b
  omega

theorem aux_le_lem_5785 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 1 ≤ G b := by
  have := aux_le_lem_1970 hG b
  omega

theorem of_poly_lem_206 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : auxDef_682 P g) (hg : g ≤ g') :
    auxDef_682 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem eq_zero_of_number_field_lem_20 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem eq_zero_of_number_field_lem_17 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

theorem le_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

section Rep
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K}

theorem aux_lem_21971 {g g' : ℕ} {H H' : ℝ} {f : K} (h : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, heq⟩ := h
  exact ⟨A, B, hB, of_poly_lem_206 hA hg, h_step_14542.trans hg, fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH,
    heq⟩

theorem poly_coeff_eq_zero_lem_10 (n j : ℕ) : ht ((X ^ n : F[X]).coeff j) = 0 := by
  rw [coeff_X_pow]
  split_ifs
  · exact eq_zero_of_number_field_lem_17
  · exact eq_zero_of_number_field_lem_20

theorem aux_lem_16561 {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : aux_sym_96 F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs
    · simpa using hg
    · simp
  · rw [coeff_C]
    split_ifs
    · rw [← pow_one (X : F[X]), poly_coeff_eq_zero_lem_10]
      exact hH
    · rw [coeff_zero, eq_zero_of_number_field_lem_20]
      exact hH
  · rw [coeff_one]
    split_ifs
    · rw [eq_zero_of_number_field_lem_17]
      exact hH
    · rw [eq_zero_of_number_field_lem_20]
      exact hH

theorem aux_lem_4748 {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : aux_sym_96 F t y g H y := by
  refine ⟨X, 1, one_ne_zero, ⟨by simpa using hg, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs
    · rw [← pow_zero (X : F[X]), poly_coeff_eq_zero_lem_10]
      exact hH
    · rw [coeff_zero, eq_zero_of_number_field_lem_20]
      exact hH
  · rw [coeff_one]
    split_ifs
    · rw [eq_zero_of_number_field_lem_17]
      exact hH
    · rw [eq_zero_of_number_field_lem_20]
      exact hH

theorem aux_lem_21866 {g : ℕ} {H : ℝ} {f : K} (hH : 0 ≤ H) (h : aux_sym_96 F t y g H f) (j : ℕ) :
    aux_sym_96 F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, heq⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨(natDegree_C_mul_le _ _).trans (hA.1.trans (by omega)), fun i => ?_⟩,
    h_step_14542.trans (by omega), fun i k => ?_, h_step_4549, ?_⟩
  · rw [coeff_C_mul]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact h_step_17840 i _
    · rw [eq_zero_of_number_field_lem_20]
      exact hH
  · rw [eval₂_mul, eval₂_C, ← heq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

end Rep

section Power
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem intermediate_field_lin_indep_lem_2 {ι : Type} {f : ι → K} (hf : LinearIndependent k f) :
    LinearIndependent (⊥ : IntermediateField k K) f := by
  classical
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hg i hi
  choose c hc using fun i => IntermediateField.mem_bot.1 (g i).2
  have hc0 : ∀ i ∈ s, c i = 0 := hf s c (by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hc]
    rfl)
  ext
  rw [← hc i, hc0 i hi, map_zero]
  rfl

theorem aux_eq_lem_11304 (i j : Empty ⊕ Unit) : i = j := by
  rcases i with i | i <;> rcases j with j | j
  exacts [i.elim, i.elim, j.elim, rfl]

def auxDef_2787 [CharZero K] (D : Derivation k K K) : AuxNs216 D (Empty ⊕ Unit) where
  L := K
  x _ := AlgHom.id k K
  independent i n f hf := by
    have h_step_10179 : (⋃ j ∈ ({i}ᶜ : Set (Empty ⊕ Unit)), Set.range (AlgHom.id k K)) = ∅ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_compl_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨j, hj, _⟩ => hj (aux_eq_lem_11304 j i)
    rw [h_step_10179, IntermediateField.adjoin_empty]
    exact intermediate_field_lin_indep_lem_2 hf
  adjoin_eq := eq_top_iff.2 fun y _ => subset_adjoin _ _ (Set.mem_iUnion.2 ⟨.inr (), y, rfl⟩)
  pd _ := D
  fld_2950 i j f := by
    obtain rfl := aux_eq_lem_11304 i j
    simp
end Power

theorem ne_zero_of_derivation_lem_21 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] (hK : AuxNs699 F K)
    (D : Derivation F K K) {t : K} (h_step_21322 : D t = 1) {r : K} (hr : Transcendental F r) :
    D r ≠ 0 := by
  intro h_step_21353
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let Z : IntermediateField F K :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq]
        exact D.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [D.leibniz_inv, ha, smul_zero] }
  have aux_sym_5944 : F⟮r⟯ ≤ Z := IntermediateField.adjoin_simple_le_iff.2 h_step_21353
  have h_step_17180 : ∀ e : F⟮r⟯, D (algebraMap F⟮r⟯ K e) = 0 := fun e => aux_sym_5944 e.2
  let D' : Derivation F⟮r⟯ K K :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun e k => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, D.leibniz, h_step_17180 e, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have halg := AuxNs3336.aux_lem_146 hK hr
  have hsep : Algebra.IsSeparable F⟮r⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h0 := D'.map_aeval (minpoly F⟮r⟯ t) t
  rw [minpoly.aeval, map_zero] at h0
  have h1 : D' t = 1 := h_step_21322
  rw [h1, smul_eq_mul, mul_one] at h0
  exact (Algebra.IsSeparable.isSeparable F⟮r⟯ t).aeval_derivative_ne_zero (minpoly.aeval _ _) h0.symm

theorem of_lin_indep_lem_5 {F K : Type} [Field F] [Field K] [Algebra F K] (hK : AuxNs699 F K) {ι : Type}
    {s : ι → K} (hli : LinearIndependent F s) {a₀ a₁ : ι} (ha : a₀ ≠ a₁) :
    Transcendental F (s a₁ * (s a₀)⁻¹) := by
  classical
  intro halg
  obtain ⟨c, hc⟩ := hK.2 _ halg
  have hs₀ : s a₀ ≠ 0 := hli.ne_zero a₀
  have hrel : s a₁ = c • s a₀ := by
    rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ hs₀, mul_one]
  have := linearIndependent_iff'.1 hli {a₀, a₁} (fun i => if i = a₁ then 1 else if i = a₀ then -c else 0)
    (by
      rw [Finset.sum_pair ha]
      simp only [ha, Ne.symm ha, ite_false, ite_true]
      rw [hrel, neg_smul, one_smul]
      abel) a₁ (by simp)
  simp at this

theorem aux_lem_3612 {g : ℕ} {τ K : Type} [CommRing K] [Nontrivial K] {w : τ → K} {i : τ} {u : K} (hg : 1 ≤ g)
    (hu : w i = u) : AuxNs6360 g w u := by
  classical
  refine ⟨MvPolynomial.X i, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp [hu]⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow
  · simp
  · rw [show (1 : MvPolynomial τ ℤ) = MvPolynomial.C 1 from rfl, MvPolynomial.support_C]
    simpa using Nat.one_le_two_pow

theorem of_number_field_place_lem_17 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := by
  intro a b
  have h : ∀ x : F, w.1 x = NumberField.HeightOneSpectrum.adicAbv F w.maximalIdeal x := fun x => by
    rw [← FinitePlace.coe_apply, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      FinitePlace.mk_maximalIdeal]
  rw [h, h, h]
  exact NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F _ a b

theorem exp_sum_le_lem_8 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (c : ι → F) {i : ι}
    (hi : i ∈ S) : w (c i) ≤ Real.exp (∑ j ∈ S, Real.posLog (w (c j))) := by
  have hx : w (c i) ≤ Real.exp (Real.posLog (w (c i))) := by
    rcases le_or_gt (w (c i)) 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc w (c i) = Real.exp (Real.log (w (c i))) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog (w (c i))) := Real.exp_le_exp.2 (by
          simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _)
  exact hx.trans (Real.exp_le_exp.2 (Finset.single_le_sum (f := fun j => Real.posLog (w (c j)))
    (fun _ _ => Real.posLog_nonneg) hi))

theorem log_sum_le_of_number_field_lem_12 {F : Type} [Field F] [NumberField F] {ι : Type} (Ξ : Finset ι) (u du : ι → F)
    {x₁ x₂ : F} (S : Finset F) (n : ℕ) (E : ℝ) (h₂ : x₂ ≠ 0) (hu : ∀ k ∈ Ξ, u k ≠ 0 ∧ du k ≠ 0)
    (h_step_35130 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ k ∈ Ξ,
      auxDef_4924 w n x₁ (ν ^ n * w (du k / u k)) ∧ auxDef_4924 w n x₂ (ν ^ n * w (du k / u k)))
    (h_step_29447 : ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ k ∈ Ξ,
      w (u k) = 1 ∧ w x₁ ≤ w (du k) ∧ w x₂ ≤ w (du k))
    (h_step_41736 : ∀ (a : InfinitePlace F → ι) (b : FinitePlace F → ι), (∀ v, a v ∈ Ξ) → (∀ w, b w ∈ Ξ) →
      (∀ w : FinitePlace F, (∀ c ∈ S, w c = 1) → w (u (b w)) = 1) →
        aux_decl_767 (fun v => du (a v) / u (a v)) (fun w => du (b w) / u (b w)) ≤ E) :
    ht (x₁ / x₂) ≤ Real.log (n + 1) + n * ∑ c ∈ S, ht c + E := by
  classical
  set Λ : AbsoluteValue F ℝ → ℝ := fun w => ∑ c ∈ S, Real.posLog (w (id c)) with hΛ
  have h_step_24673 : ∀ w, 0 ≤ Λ w := fun w => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have hν : ∀ w : AbsoluteValue F ℝ, 1 ≤ Real.exp (Λ w) := fun w => Real.one_le_exp (h_step_24673 w)
  have h_step_27843 : ∀ w : AbsoluteValue F ℝ, ∀ c ∈ S, w c ≤ Real.exp (Λ w) := fun w c hc =>
    exp_sum_le_lem_8 w S id hc
  have aux_sym_5406 : ∀ w : AbsoluteValue F ℝ, Real.exp (Λ w) ^ n = Real.exp (n * Λ w) := fun w => by
    rw [← Real.exp_nat_mul]
  have hn1 : (n : ℝ) ≤ Real.exp (Real.log (n + 1)) := by
    rw [Real.exp_log (by positivity)]
    linarith
  have hr0 : ∀ k ∈ Ξ, ∀ w : AbsoluteValue F ℝ, 0 ≤ w (du k / u k) := fun _ _ w => w.nonneg _
  have h_step_4221 : ∀ v : InfinitePlace F, ∃ k ∈ Ξ, v x₁ ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) ∧
      v x₂ ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) := by
    intro v
    obtain ⟨k, hk, h1, h2⟩ := h_step_35130 v.1 _ (hν v.1) (h_step_27843 v.1)
    have key : ∀ x, auxDef_4924 v.1 n x (Real.exp (Λ v.1) ^ n * v.1 (du k / u k)) →
        v x ≤ Real.exp (Real.log (n + 1) + n * Λ v.1) * v (du k / u k) := fun x hx => by
      rw [Real.exp_add, mul_assoc]
      calc v.1 x ≤ n * (Real.exp (Λ v.1) ^ n * v.1 (du k / u k)) := hx.1
        _ ≤ Real.exp (Real.log (n + 1)) * (Real.exp (n * Λ v.1) * v.1 (du k / u k)) := by
          rw [aux_sym_5406]
          exact mul_le_mul_of_nonneg_right hn1 (by positivity)
    exact ⟨k, hk, key _ h1, key _ h2⟩
  have hfin : ∀ w : FinitePlace F, ∃ k ∈ Ξ, ((∀ c ∈ S, w c = 1) → w (u k) = 1) ∧
      w x₁ ≤ Real.exp (n * Λ w.1) * w (du k / u k) ∧ w x₂ ≤ Real.exp (n * Λ w.1) * w (du k / u k) := by
    intro w
    by_cases hS1 : ∀ c ∈ S, w c = 1
    · obtain ⟨k, hk, hu1, h1, h2⟩ := h_step_29447 w.1 (of_number_field_place_lem_17 w) fun c hc => (hS1 c hc).le
      have hq : w.1 (du k / u k) = w.1 (du k) := by rw [map_div₀, hu1, div_one]
      have he1 := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) (h_step_24673 w.1))
      refine ⟨k, hk, fun _ => hu1, ?_, ?_⟩
      · change w.1 x₁ ≤ _
        rw [show w (du k / u k) = w.1 (du k / u k) from rfl, hq]
        exact h1.trans (le_mul_of_one_le_left (w.1.nonneg _) he1)
      · change w.1 x₂ ≤ _
        rw [show w (du k / u k) = w.1 (du k / u k) from rfl, hq]
        exact h2.trans (le_mul_of_one_le_left (w.1.nonneg _) he1)
    · obtain ⟨k, hk, h1, h2⟩ := h_step_35130 w.1 _ (hν w.1) (h_step_27843 w.1)
      refine ⟨k, hk, fun h => absurd h hS1, ?_, ?_⟩
      · rw [← aux_sym_5406]
        exact h1.2 (of_number_field_place_lem_17 w)
      · rw [← aux_sym_5406]
        exact h2.2 (of_number_field_place_lem_17 w)
  choose a ha h_step_49274 using h_step_4221
  choose b hb h_step_14622 h_step_30417 using hfin
  have hQ : (0 : F) ∉ Ξ.image (fun k => du k / u k) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro k hk h0
    exact div_ne_zero (hu k hk).2 (hu k hk).1 h0
  have h_step_7688 := AuxNs3336.aux_le_lem_9068 h₂ S id (Ξ.image fun k => du k / u k) hQ
    (fun v => du (a v) / u (a v)) (fun w => du (b w) / u (b w))
    (fun w => Finset.mem_image_of_mem _ (hb w)) (L := Real.log (n + 1)) (B := n)
    (fun v => h_step_49274 v) (fun w => h_step_30417 w)
  have aux_sym_4595 := h_step_41736 a b ha hb h_step_14622
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [aux_decl_767] at aux_sym_4595
  rw [div_le_iff₀ hd] at aux_sym_4595
  have hsum : ∑ c ∈ S, ht c = (∑ c ∈ S, Height.logHeight₁ (id c)) / finrank ℚ F := by
    rw [Finset.sum_div]
    rfl
  rw [ht, hsum, div_le_iff₀ hd]
  have : (Real.log (n + 1) + n * ((∑ c ∈ S, Height.logHeight₁ (id c)) / finrank ℚ F) + E) * finrank ℚ F =
      finrank ℚ F * Real.log (n + 1) + n * ∑ c ∈ S, Height.logHeight₁ (id c) + E * finrank ℚ F := by
    field_simp
  rw [this]
  linarith

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {O : aux_decl_252 F K}

omit [NumberField F] in
theorem aux_mem_lem_1080 {f : K} (h : aux_sym_42 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [aux_sym_42, hf])

omit [NumberField F] in
theorem aux_eq_lem_8021 {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = aux_sym_42 O f) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    aux_sym_42 O (f * g) = aux_sym_42 O f * aux_sym_42 O g := by
  rw [← hφ ⟨f * g, mul_mem hf hg⟩, ← hφ ⟨f, hf⟩, ← hφ ⟨g, hg⟩, ← map_mul]
  rfl

omit [NumberField F] in
theorem aux_eq_lem_4629 {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = aux_sym_42 O f) {f : K} (hf : f ∈ O.1) (hf' : f⁻¹ ∈ O.1)
    (h0 : f ≠ 0) : aux_sym_42 O f⁻¹ = (aux_sym_42 O f)⁻¹ := by
  have h1 : aux_sym_42 O (f * f⁻¹) = 1 := by
    rw [mul_inv_cancel₀ h0, ← hφ ⟨1, one_mem _⟩]
    exact map_one φ
  rw [aux_eq_lem_8021 hφ hf hf'] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

end Values

theorem aux_lem_13978 {c M X B P : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) (h_step_54353 : 0 ≤ X) (hX : X ≤ B) (hB : M ≤ B)
    (hP : 1 + M ≤ P) : c * (1 + X) ≤ P * B := by
  have hB0 : 0 ≤ B := le_trans (hc.trans hcM) hB
  nlinarith

theorem of_log_lem_13 {M H e c₁ c₂ c₃ c₄ aux_sym_2985 aux_sym_10787 D aux_sym_8567 ρ τ hy h₁ h₂ L : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ M) (hc₂ : 0 ≤ c₂ ∧ c₂ ≤ M) (hc₃ : 0 ≤ c₃ ∧ c₃ ≤ M) (hc₄ : 0 ≤ c₄ ∧ c₄ ≤ M)
    (h_step_53928 : 0 ≤ aux_sym_2985 ∧ aux_sym_2985 ≤ M) (h_step_41356 : 0 ≤ aux_sym_10787 ∧ aux_sym_10787 ≤ M) (hD : 64 * (1 + M) ^ 8 ≤ D) (hL : 64 * (1 + M) ^ 8 ≤ L)
    (hsS : aux_sym_8567 ≤ c₂ * (c₂ * (1 + c₁ * (1 + H)))) (hS0 : 0 ≤ aux_sym_8567) (h_step_22640 : 0 ≤ ρ) (h_step_31128 : 0 ≤ τ) (hy0 : 0 ≤ hy)
    (hρ : ρ ≤ Real.log (c₂ + 1) + c₂ * aux_sym_8567 +
      (aux_sym_10787 * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H))) + (τ + hy)) / D + e))
    (hτ : τ ≤ aux_sym_2985 * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + ρ))
    (hhy : hy ≤ aux_sym_2985 * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (hh₁ : h₁ ≤ aux_sym_2985 * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (hh₂ : h₂ ≤ aux_sym_2985 * (1 + c₄ * (1 + c₃ * (1 + c₂ * (1 + c₁ * (1 + H)))) + τ))
    (h_step_37040 : L * (1 + H + e) < h₁ + h₂) : False := by
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + M := ⟨_, rfl⟩
  rw [← hP] at hD hL
  have hP1 : 1 ≤ P := by linarith
  have h_step_24403 : M ≤ P := by linarith
  have h_step_31127 : 1 + M ≤ P := hP.ge
  obtain ⟨A, hA⟩ : ∃ A, A = P ^ 4 * (1 + H) := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X, X = c₁ * (1 + H) := ⟨_, rfl⟩
  rw [← hX₁] at hsS hρ hτ hhy hh₁ hh₂
  obtain ⟨X₂, hX₂⟩ : ∃ X, X = c₂ * (1 + X₁) := ⟨_, rfl⟩
  rw [← hX₂] at hsS hρ hτ hhy hh₁ hh₂
  obtain ⟨X₃, hX₃⟩ : ∃ X, X = c₃ * (1 + X₂) := ⟨_, rfl⟩
  rw [← hX₃] at hρ hτ hhy hh₁ hh₂
  obtain ⟨X₄, h_step_16705⟩ : ∃ X, X = c₄ * (1 + X₃) := ⟨_, rfl⟩
  rw [← h_step_16705] at hτ hhy hh₁ hh₂
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have h_step_9506 : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h_step_44122 : 0 ≤ X₁ := hX₁ ▸ mul_nonneg hc₁.1 (by linarith)
  have h_step_44256 : 0 ≤ X₂ := hX₂ ▸ mul_nonneg hc₂.1 (by linarith)
  have h_step_24553 : 0 ≤ X₃ := hX₃ ▸ mul_nonneg hc₃.1 (by linarith)
  have hle : ∀ y : ℝ, 0 ≤ y → y ≤ P * y := fun y hy => le_mul_of_one_le_left hy hP1
  have h_step_8353 : X₁ ≤ P * (1 + H) := by
    rw [hX₁]
    exact mul_le_mul_of_nonneg_right (hc₁.2.trans h_step_24403) (by linarith)
  have h_step_29848 : M ≤ P * (1 + H) := h_step_24403.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  have h_step_16532 : X₂ ≤ P * (P * (1 + H)) := hX₂ ▸ aux_lem_13978 hc₂.1 hc₂.2 h_step_44122 h_step_8353 h_step_29848 h_step_31127
  have h_step_33494 : M ≤ P * (P * (1 + H)) := h_step_29848.trans (hle _ (by positivity))
  have h_step_46047 : X₃ ≤ P * (P * (P * (1 + H))) := hX₃ ▸ aux_lem_13978 hc₃.1 hc₃.2 h_step_44256 h_step_16532 h_step_33494 h_step_31127
  have h_step_43988 : M ≤ P * (P * (P * (1 + H))) := h_step_33494.trans (hle _ (by positivity))
  have h_step_13869 : X₄ ≤ P * (P * (P * (P * (1 + H)))) := h_step_16705 ▸ aux_lem_13978 hc₄.1 hc₄.2 h_step_24553 h_step_46047 h_step_43988 h_step_31127
  have h_step_10671 : P * (P * (P * (P * (1 + H)))) = A := by rw [hA]; ring
  have hA1 : 1 + H ≤ A := hA ▸ le_mul_of_one_le_left (by linarith) (one_le_pow₀ hP1)
  have h_step_36510 : X₃ ≤ A := h_step_46047.trans (h_step_10671 ▸ hle _ (by positivity))
  have h_step_15569 : X₂ ≤ A := h_step_16532.trans ((hle _ (by positivity)).trans (h_step_10671 ▸ hle _ (by positivity)))
  have h_step_33265 : X₄ ≤ A := h_step_13869.trans h_step_10671.le
  have h_step_5088 : M ≤ A := h_step_43988.trans (h_step_10671 ▸ hle _ (by positivity))
  have aux_sym_5417 : Real.log (c₂ + 1) ≤ M := by
    have := Real.log_le_sub_one_of_pos (show 0 < c₂ + 1 by linarith)
    linarith [hc₂.2]
  have h_step_3932 : c₂ * aux_sym_8567 ≤ M * (M * A) := by
    have h1 : aux_sym_8567 ≤ M * A := hsS.trans (mul_le_mul hc₂.2 h_step_15569 h_step_44256 hM)
    exact mul_le_mul hc₂.2 h1 hS0 hM
  have h_step_37854 : 0 ≤ A := le_trans (by linarith) hA1
  have hP0 : 0 ≤ P := by linarith
  have h_step_28938 : 0 ≤ X₄ := h_step_16705 ▸ mul_nonneg hc₄.1 (by linarith)
  obtain ⟨E', h_step_42058⟩ : ∃ E', E' = aux_sym_10787 * (1 + X₃ + (τ + hy)) / D := ⟨_, rfl⟩
  rw [← h_step_42058] at hρ
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h_step_54490 : hy ≤ M * (1 + A + τ) :=
    hhy.trans (mul_le_mul h_step_53928.2 (by linarith) (by linarith) hM)
  have hnum : aux_sym_10787 * (1 + X₃ + (τ + hy)) ≤ M * (P * (1 + A + τ)) := by
    refine mul_le_mul h_step_41356.2 ?_ (by linarith) hM
    have h1 : P * (1 + A + τ) = (1 + A + τ) + M * (1 + A + τ) := by rw [hP]; ring
    linarith
  have h_step_9506 : 4 * (M * (M * P)) ≤ D := by
    have h1 : M * (M * P) ≤ P ^ 8 := by
      have : M * (M * P) ≤ P * (P * P) := mul_le_mul h_step_24403 (mul_le_mul_of_nonneg_right h_step_24403 hP0) (by positivity) hP0
      refine this.trans ?_
      calc P * (P * P) = P ^ 3 := by ring
        _ ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  have h_step_33883 : M * E' ≤ (1 + A + τ) / 4 := by
    rw [h_step_42058, ← mul_div_assoc, div_le_iff₀ hD0]
    have h1 : M * (aux_sym_10787 * (1 + X₃ + (τ + hy))) ≤ M * (M * (P * (1 + A + τ))) := mul_le_mul_of_nonneg_left hnum hM
    have h2 : M * (M * (P * (1 + A + τ))) = (M * (M * P)) * (1 + A + τ) := by ring
    have h3 : (M * (M * P)) * (1 + A + τ) ≤ D / 4 * (1 + A + τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : D / 4 * (1 + A + τ) = (1 + A + τ) / 4 * D := by ring
    linarith
  have h_step_814 : 0 ≤ E' := h_step_42058 ▸ div_nonneg (mul_nonneg h_step_41356.1 (by linarith)) hD0.le
  have h_step_39170 : ρ ≤ M + M * (M * A) + E' + e := by linarith
  have hτ' : τ ≤ M * (1 + A) + M * (M + M * (M * A) + e) + (1 + A + τ) / 4 := by
    have h1 : τ ≤ M * (1 + A + ρ) := hτ.trans (mul_le_mul h_step_53928.2 (by linarith) (by linarith) hM)
    have h2 : M * ρ ≤ M * (M + M * (M * A) + e) + M * E' := by
      have := mul_le_mul_of_nonneg_left h_step_39170 hM
      have h5 : M * (M + M * (M * A) + E' + e) = M * (M + M * (M * A) + e) + M * E' := by ring
      linarith
    have h3 : M * (1 + A + ρ) = M * (1 + A) + M * ρ := by ring
    linarith
  have hsum : h₁ + h₂ ≤ 2 * (M * (1 + A + τ)) := by
    have h1 : aux_sym_2985 * (1 + X₄ + τ) ≤ M * (1 + A + τ) := mul_le_mul h_step_53928.2 (by linarith) (by linarith) hM
    linarith
  have h_step_34892 : 2 * (M * (1 + A + τ)) ≤ L * (1 + H + e) := by
    have h_step_45830 : τ ≤ 4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3 := by linarith
    have h_step_4673 : M * τ ≤ M * (4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3) :=
      mul_le_mul_of_nonneg_left h_step_45830 hM
    have aux_sym_4200 : M * (4 / 3 * (M * (1 + A) + M * (M + M * (M * A) + e)) + (1 + A) / 3) =
        4 / 3 * (M * (M * (1 + A))) + 4 / 3 * (M * (M * M)) + 4 / 3 * (M * (M * (M * (M * A)))) +
          4 / 3 * (M * (M * e)) + M * (1 + A) / 3 := by ring
    have h_step_30863 : 2 * (M * (1 + A + τ)) = 2 * (M * (1 + A)) + 2 * (M * τ) := by ring
    have aux_sym_6640 : M * (1 + A) ≤ P * (2 * A) := mul_le_mul h_step_24403 (by linarith) (by linarith) hP0
    have aux_sym_969 : M * (M * (1 + A)) ≤ P * (P * (2 * A)) := mul_le_mul h_step_24403 aux_sym_6640 (by positivity) hP0
    have aux_sym_9068 : M * (M * M) ≤ P * (P * A) := mul_le_mul h_step_24403 (mul_le_mul h_step_24403 h_step_5088 hM hP0) (by positivity) hP0
    have h_step_54209 : M * (M * (M * (M * A))) ≤ P * (P * (P * (P * A))) :=
      mul_le_mul h_step_24403 (mul_le_mul h_step_24403 (mul_le_mul h_step_24403 (mul_le_mul_of_nonneg_right h_step_24403 h_step_37854) (by positivity) hP0)
        (by positivity) hP0) (by positivity) hP0
    have h_step_45680 : M * (M * e) ≤ P * (P * e) := mul_le_mul h_step_24403 (mul_le_mul_of_nonneg_right h_step_24403 he) (by positivity) hP0
    have aux_sym_1386 : P * (2 * A) ≤ 2 * (P ^ 4 * A) := by
      have : P * A ≤ P ^ 4 * A := mul_le_mul_of_nonneg_right (by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)) h_step_37854
      linarith
    have aux_sym_5010 : P * (P * A) ≤ P ^ 4 * A := by
      have : P * (P * A) = P ^ 2 * A := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) h_step_37854
    have hq3 : P * (P * (2 * A)) = 2 * (P * (P * A)) := by ring
    have hq4 : P * (P * (P * (P * A))) = P ^ 4 * A := by ring
    have h_step_3077 : P * (P * e) ≤ P ^ 8 * e := by
      have : P * (P * e) = P ^ 2 * e := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) he
    have h_step_18568 : P ^ 8 * (1 + H) = P ^ 4 * A := by rw [hA]; ring
    have h_step_36575 : 64 * P ^ 8 * (1 + H + e) ≤ L * (1 + H + e) := mul_le_mul_of_nonneg_right hL (by linarith)
    have h_step_25799 : 64 * P ^ 8 * (1 + H + e) = 64 * (P ^ 8 * (1 + H)) + 64 * (P ^ 8 * e) := by ring
    have h_step_55469 : 0 ≤ P ^ 4 * A := by positivity
    have h_step_3163 : 0 ≤ P ^ 8 * e := by positivity
    linarith
  linarith

section h_step_47625
variable {G : ℕ → ℕ}

theorem aux_le_lem_7746 (hG : aux_sym_8606 G) (n b : ℕ) : G^[n] b ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_22 hG _

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {m n : ℕ} (b : ℕ) (hmn : m ≤ n) : G^[m] b ≤ G^[n] b := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (aux_le_lem_7746 hG n b)

theorem aux_le_lem_5981 (hG : aux_sym_8606 G) {b : ℕ} (hb : 1 ≤ b) : 27 ≤ G b := by
  have h1 : 3 ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (b + 2) ^ 3 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  norm_num at h1
  omega

theorem aux_le_lem_8521 (M : ℕ) (hM : 9 ≤ M) : 64 * (1 + M) ^ 8 ≤ (M + 2) ^ (M + 2) := by
  have h1 : 64 ≤ (M + 2) ^ 3 := by
    have : 4 ^ 3 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at this
    exact this
  have h2 : (1 + M) ^ 8 ≤ (M + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  calc 64 * (1 + M) ^ 8 ≤ (M + 2) ^ 3 * (M + 2) ^ 8 := Nat.mul_le_mul h1 h2
    _ = (M + 2) ^ 11 := by ring
    _ ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_1064 (x : ℕ) (hx : 3 ≤ x) : 12 * x ^ 3 ≤ (x + 2) ^ (x + 2) := by
  have h1 : 12 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : x ^ 3 ≤ (x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc 12 * x ^ 3 ≤ (x + 2) ^ 2 * (x + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (x + 2) ^ 5 := by ring
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end h_step_47625

theorem matrix_det_ne_zero_lem_34 {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  apply aux_sym_5167.aux_sym_9420.AuxNs3900.aux_ne_zero_lem_837 𝓑
  have he : aux_sym_5167.aux_sym_9420.AuxNs3900.polyMatrixDef_12 𝓑 =
      ((𝓑.m + 1 : ℕ) : k[X]) • Matrix.of fun l l' => 𝓑.table l l' 0 := by
    ext l l'
    simp [aux_sym_5167.aux_sym_9420.AuxNs3900.polyMatrixDef_12]
  rw [aux_sym_5167.aux_sym_9420.AuxNs3900.polyDetDef, he, Matrix.det_smul, h, mul_zero]

end AuxNs3548

end AuxNs3019.AuxNs6255
