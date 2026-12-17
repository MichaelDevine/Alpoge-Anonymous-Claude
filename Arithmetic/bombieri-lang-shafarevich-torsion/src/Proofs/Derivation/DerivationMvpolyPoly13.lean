module
public import Proofs.NumberField.NumberFieldDerivationMvpoly18
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomNeZero
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section AuxNs6858
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_sym_6714 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P 0).1 h hP

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_9332 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem mvpoly_lem_307 (hP : aux_sym_388 g P) (i : σ) : aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem aux_sym_10023 (f : σ → τ) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem mvpoly_of_list_lem_3 (hP : aux_sym_388 g P) (ℓ : List σ) :
    aux_sym_388 (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := mvpoly_lem_307 ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end AuxNs6858

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem mvpoly_eq_zero_lem_7 (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem mvpoly_poly_lem_65 (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [mvpoly_eq_zero_lem_7]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, mvpoly_eq_zero_lem_7,
        pderiv_X]
      ring

private theorem mvpoly_eval_eq_zero_of_poly_lem {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, mvpoly_eq_zero_lem_7, pderiv_X, Pi.single_apply, h]

private theorem aeval_eval_of_mvpoly_lem_16 {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem eval_of_mvpoly_poly_lem_4 {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : AuxNs4315 s p) :
    aux_sym_388 (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine aux_sym_6714 ?_ (sum_of_mvpoly_lem_2 _ _ fun i hi => aux_sym_6714 (g := s + i * 1) (g' := 2 * s) ?_
    (aux_lem_8754 (aux_sym_10023 Sum.inl (hp.2 i)) (aux_lem_9332 (mvpoly_lem_226 _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem poly_eval_ne_zero_lem_3 {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have aux_sym_8921 : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have aux_sym_8036 : Polynomial.derivative p ≠ 0 :=
        fun h => aux_sym_8921 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt aux_sym_8921
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl aux_sym_8036 h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero aux_sym_8921, hz, h0⟩

private theorem mvpoly_finset_exists_of_poly_lem {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ AuxNs4315 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, aux_sym_388 (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      mvpolyFinsetAevalDef_14 (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q h_step_16576 hq h_step_22709 using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← aeval_eval_of_mvpoly_lem_16]; exact hx _ (h_step_22709 y)
    obtain ⟨k, hk, h0, h1⟩ := poly_eval_ne_zero_lem_3 (x (Sum.inr y)) _ ((h_step_16576 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [aeval_eval_of_mvpoly_lem_16, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [aeval_eval_of_mvpoly_lem_16, ← Polynomial.iterate_derivative_map]; exact h1
  choose k aux_sym_1427 aux_sym_6142 aux_sym_6640 using root
  have h_step_25556 : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, mvpoly_poly_lem_65]
  have hbound : ∀ y j, aux_sym_388 (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using eval_of_mvpoly_poly_lem_4 y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact mvpoly_lem_307 ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (aux_lem_31905 (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [h_step_25556]
      exact aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (aux_sym_1427 y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact aux_sym_6142 y
  · intro v aux_sym_6589 hsum
    funext i
    rcases i with a | y
    · exact aux_sym_6589 _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [aux_sym_6589 (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [mvpoly_eval_eq_zero_of_poly_lem hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [mvpoly_poly_lem_65, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (aux_sym_6640 y)

private theorem aeval_ne_zero_of_mvpoly_lem_18 {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem aux_sym_188 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : aux_sym_8606 G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, aux_sym_388 s' (ρ i)) → mvpolyFinsetAevalDef_14 T ρ x → aux_sym_6190 (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, aux_sym_388 b (ρ i)) → mvpolyFinsetAevalDef_14 T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_step_8519, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (aeval_ne_zero_of_mvpoly_lem_18 _ h_step_8519)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_step_8519, h_step_53716, hH⟩ | hQb
    · have aux_sym_5060 : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := aux_sym_5167.V.aux_sym_7037.AuxNs279.aux_sym_23 ι ℤ F T ρ x H hx aux_sym_5060 hH
      have hb' : b ≤ G^[99] b := hG.aux_sym_582 99 b
      have hnew : aux_sym_388 (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine aux_sym_10023 _ (aux_sym_6714 ?_ (mvpoly_of_list_lem_3 h_step_53716 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans h_step_53716.1)).trans (hG.aux_sym_1341 h1)
        exact (hG.aux_sym_351 h2 (hG.up h1 (by norm_num))).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact aux_sym_6714 hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.aux_sym_582 _ b

public theorem aux_lem_4592 : auxDef_4110 := by
  intro G G' aux_sym_5952 aux_sym_5024 s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ aux_sym_2965 h_step_53332 aux_sym_9715 hcol h_step_52168
  classical
  have hG := aux_sym_5952.1
  have st := aux_sym_5024 s g n b 𝒞 𝓗 L L' y x a₀ E₀ aux_sym_2965 h_step_53332 aux_sym_9715 hcol h_step_52168
  obtain ⟨ρ, hρ, hx⟩ := mvpoly_finset_exists_of_poly_lem 𝒞.I s aux_sym_2965.integral x h_step_52168.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := aux_sym_2965.aux_sym_9480; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → AuxNs1162 g n C y → AuxNs1162 g n C' y := fun C C' h hC => by
    unfold AuxNs1162 at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := aux_sym_188 hG x (fun t => t.isLeft = true) (fun C => AuxNs1162 g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => aux_sym_6714 (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.aux_le_lem_9459 3 s
    have aux_sym_9222 : 3 ≤ G^[3] s := by omega
    have aux_sym_3185 : 3 * (s + 3) ≤ G^[4] s := hG.aux_sym_351 aux_sym_9222 a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.aux_sym_1341 (i := 0) le_rfl
    have aux_sym_7726 : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.aux_sym_351 (hG.up p1 (by norm_num)) aux_sym_3185)
    exact hG.up (hG.aux_sym_266 aux_sym_7726 (hG.aux_sym_582 5 s)) (by norm_num)
  have hrec := hG.aux_sym_2861 (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.aux_sym_582 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (aux_sym_5952.2 s))

end aux_sym_5167.aux_sym_6953.AuxNs6656
