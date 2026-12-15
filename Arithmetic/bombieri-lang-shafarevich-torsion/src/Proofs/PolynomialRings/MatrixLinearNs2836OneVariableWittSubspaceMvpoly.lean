module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.PolynomialRingsNs70DerivExistsMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm

section ConvexMeasureNs2232
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem deriv_prop_of_mvpoly_poly_lem_30 (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem card_sum_mem_of_mvpoly_poly_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_26 (hP : Bounded2 g P) (ℓ : List σ) :
    Bounded2 (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := deriv_prop_of_mvpoly_poly_lem_30 ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end ConvexMeasureNs2232

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem deriv_eq_zero_of_mvpoly_poly_lem_2 (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem poly_deriv_eq_of_mvpoly_lem_78 (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [deriv_eq_zero_of_mvpoly_poly_lem_2]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_zero_of_mvpoly_poly_lem_2,
        pderiv_X]
      ring

private theorem deriv_eq_zero_of_mvpoly_poly_lem_16 {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_zero_of_mvpoly_poly_lem_2, pderiv_X, Pi.single_apply, h]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1182 {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem mvpoly_poly_prop_lem_376 {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : PolynomialRingsNs1488 s p) :
    Bounded2 (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun i hi => witt_subspace_prop_of_mvpoly_poly_lem_190 (g := s + i * 1) (g' := 2 * s) ?_
    (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inl (hp.2 i)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem poly_deriv_nat_deg_exists_lem {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have IsPolyCoeffNatDegLePred6 : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have coeff_ne_zero_of_val_lem : Polynomial.derivative p ≠ 0 :=
        fun h => IsPolyCoeffNatDegLePred6 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt IsPolyCoeffNatDegLePred6
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl coeff_ne_zero_of_val_lem h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero IsPolyCoeffNatDegLePred6, hz, h0⟩

private theorem mvpoly_poly_eq_lem_964 {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ PolynomialRingsNs1488 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, Bounded2 (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      IsMvpolyPolyPropPred238 (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q h_step_hyp_18768 hq h_step_hyp_25696 using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1182]; exact hx _ (h_step_hyp_25696 y)
    obtain ⟨k, hk, h0, h1⟩ := poly_deriv_nat_deg_exists_lem (x (Sum.inr y)) _ ((h_step_hyp_18768 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1182, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_1182, ← Polynomial.iterate_derivative_map]; exact h1
  choose k matrix_linear_exists_of_surj_lem core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272 using root
  have h_step_hyp_28920 : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, poly_deriv_eq_of_mvpoly_lem_78]
  have hbound : ∀ y j, Bounded2 (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using mvpoly_poly_prop_lem_376 y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact deriv_prop_of_mvpoly_poly_lem_30 ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (combinatorics_graph_eq_lem_6106 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [h_step_hyp_28920]
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (matrix_linear_exists_of_surj_lem y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact core_arithmetic_exists_lem_758 y
  · intro v core_arithmetic_eq_lem_15176 hsum
    funext i
    rcases i with a | y
    · exact core_arithmetic_eq_lem_15176 _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [core_arithmetic_eq_lem_15176 (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [deriv_eq_zero_of_mvpoly_poly_lem_16 hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [poly_deriv_eq_of_mvpoly_lem_78, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (schemes_curves_mem_lem_272 y)

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_74 {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem core_arithmetic_prop_lem_28 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : CoreArithmeticNs3170 G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, Bounded2 s' (ρ i)) → IsMvpolyPolyPropPred238 T ρ x → Exceptional (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, Bounded2 b (ρ i)) → IsMvpolyPolyPropPred238 T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_ne_zero_hyp_280, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (polynomial_rings_ne_zero_of_mvpoly_poly_lem_74 _ h_ne_zero_hyp_280)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ | hQb
    · have mvpoly_poly_coeff_eq_lem_106 : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        h_ne_zero_hyp_280 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := Arithmetic2.V.EffectiveForm.PolynomialRingsNs70.core_arithmetic_prop_lem_2 ι ℤ F T ρ x H hx mvpoly_poly_coeff_eq_lem_106 hH
      have hb' : b ≤ G^[99] b := hG.core_arithmetic_le_lem_262 99 b
      have hnew : Bounded2 (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (deriv_tot_deg_le_of_mvpoly_poly_lem_26 h_step_hyp_60686 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans h_step_hyp_60686.1)).trans (hG.core_arithmetic_le_lem_770 h1)
        exact (hG.tensor_liouville_le_lem_8 h2 (hG.up h1 (by norm_num))).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact witt_subspace_prop_of_mvpoly_poly_lem_190 hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.core_arithmetic_le_lem_262 _ b

public theorem polynomial_rings_eq_lem_946 : IsWittSubspaceEqPred478 := by
  intro G G' matrix_eq_zero_lem_168 core_arithmetic_exists_lem_630 s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ log_height_finrank_log_le_lem_8 h_eq_hyp_9320 core_arithmetic_prop_lem_3428 hcol h_step_hyp_58940
  classical
  have hG := matrix_eq_zero_lem_168.1
  have st := core_arithmetic_exists_lem_630 s g n b 𝒞 𝓗 L L' y x a₀ E₀ log_height_finrank_log_le_lem_8 h_eq_hyp_9320 core_arithmetic_prop_lem_3428 hcol h_step_hyp_58940
  obtain ⟨ρ, hρ, hx⟩ := mvpoly_poly_eq_lem_964 𝒞.I s log_height_finrank_log_le_lem_8.integral x h_step_hyp_58940.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := log_height_finrank_log_le_lem_8.matrix_linear_le_lem_2140; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → Below g n C y → Below g n C' y := fun C C' h hC => by
    unfold Below at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := core_arithmetic_prop_lem_28 hG x (fun t => t.isLeft = true) (fun C => Below g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.artin_galois_le_lem_3310 3 s
    have matrix_linear_le_lem_2088 : 3 ≤ G^[3] s := by omega
    have val_fld_1812 : 3 * (s + 3) ≤ G^[4] s := hG.tensor_liouville_le_lem_8 matrix_linear_le_lem_2088 a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.core_arithmetic_le_lem_770 (i := 0) le_rfl
    have core_arithmetic_iff_lem_736 : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.tensor_liouville_le_lem_8 (hG.up p1 (by norm_num)) val_fld_1812)
    exact hG.up (hG.log_le_lem_14 core_arithmetic_iff_lem_736 (hG.core_arithmetic_le_lem_262 5 s)) (by norm_num)
  have hrec := hG.core_arithmetic_le_lem_1724 (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.core_arithmetic_le_lem_262 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (matrix_eq_zero_lem_168.2 s))

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
