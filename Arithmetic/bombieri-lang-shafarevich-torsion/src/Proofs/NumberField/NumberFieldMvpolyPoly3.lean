import Proofs.NumberField.NumberFieldMvpolyPoly4
import Proofs.MvPolynomial.MvpolyPolyMatrix9
import Proofs.MvPolynomial.MvpolyRingHomFinsetLe

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.AuxNs4620.AuxNs3439.AuxNs6469 (split coeff_of_mvpoly_lem_5 mvpoly_le_lem_147 mvpoly_le_of_ring_hom_lem_4)
open Fintype (card)

namespace AuxNs4881

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_83 {σ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem aux_lem_33424 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_of_mvpoly_lem_2 {σ ι : Type} {g : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, aux_sym_388 g (f i)) : aux_sym_388 (g + t.card) (∑ i ∈ t, f i) :=
  ((aux_lem_31905 σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem aux_lem_17869 {σ : Type} {D : ℕ} (α : σ →₀ ℕ) (h : (α.sum fun _ e => e) ≤ D) :
    aux_sym_388 D (monomial α (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial α one_ne_zero).le.trans h, ?_⟩
  simp [support_monomial, Nat.one_le_two_pow]

private theorem sum_le_lem_198 {σ : Type} (α : σ →₀ ℕ) (i : σ) : α i ≤ α.sum fun _ e => e := by
  classical
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)

private theorem sum_eq_lem_530 {σ : Type} (n : ℕ) (μ : σ →₀ ℕ) :
    ((Finsupp.optionElim n μ).sum fun _ e => e) = n + μ.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.optionElim_apply_none,
    Finsupp.some_optionElim]

private theorem aux_le_lem_8643 {R : Type} [CommSemiring R] {s D : ℕ} (p : MvPolynomial (Fin s) R)
    (h : ∀ α ∈ p.support, (α.sum fun _ e => e) ≤ D) : p.support.card ≤ (D + 1) ^ s := by
  classical
  have hlt : ∀ α ∈ p.support, ∀ i, α i < D + 1 := fun α hα i =>
    Nat.lt_succ_of_le ((sum_le_lem_198 α i).trans (h α hα))
  calc p.support.card ≤ (Finset.univ : Finset (Fin s → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α i => (⟨α i % (D + 1), Nat.mod_lt _ (Nat.succ_pos D)⟩ : Fin (D + 1)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ hαβ => Finsupp.ext fun i => ?_
        have := congrArg (fun f : Fin s → Fin (D + 1) => (f i : ℕ)) hαβ
        simp only at this
        rwa [Nat.mod_eq_of_lt (hlt α hα i), Nat.mod_eq_of_lt (hlt β hβ i)] at this
    _ = (D + 1) ^ s := by simp

variable {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}

def spec {ε : Type} (e : ε → F) : MvPolynomial (ε ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  (map (aeval e).toRingHom).comp ((sumAlgEquiv ℤ (Fin s) ε).toRingHom.comp (rename Sum.swap).toRingHom)

theorem aeval_eq_of_mvpoly_lem_112 {ε : Type} (e : ε → F) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    spec e q = map (aeval e).toRingHom (split q) := rfl

theorem aux_eq_lem_13650 {ε : Type} (e : ε → F) (v : ε) : spec (s := s) e (X (.inl v)) = C (e v) := by
  simp [spec]

theorem aux_eq_lem_736 {ε : Type} (e : ε → F) (i : Fin s) : spec e (X (.inr i)) = X i := by
  simp [spec]

theorem aux_eq_lem_16572 {ε : Type} (e : ε → F) (T : Fin s → K) (q : MvPolynomial (ε ⊕ Fin s) ℤ) :
    aux_sym_636 (algebraMap F K ∘ e) T q = aeval T (spec e q) := by
  have h : aux_sym_636 (algebraMap F K ∘ e) T = (aeval T).toRingHom.comp (spec e) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun v => ?_
    cases v with
    | inl v => simp [aux_sym_636, aux_eq_lem_13650]
    | inr i => simp [aux_sym_636, aux_eq_lem_736]
  rw [h]
  rfl

theorem alg_hom_aeval_eq_of_mvpoly_lem_22 {ε : Type} (e : ε → F) (T : Fin s → K) (Θ : K)
    (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 (algebraMap F K ∘ e) T Θ w = (w.map (spec e)).eval₂ (aeval T).toRingHom Θ := by
  rw [mvpolyPolyEvalDef_14, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun q => aux_eq_lem_16572 e T q

theorem aux_lem_393 {T : Fin s → K} (hT : AlgebraicIndependent F T) {Θ : K}
    {P : Polynomial (MvPolynomial (Fin s) F)} (hP : P.Monic) (h_step_45819 : P.eval₂ (aeval T).toRingHom Θ = 0) :
    ∃ W₀ : Polynomial (MvPolynomial (Fin s) F), W₀.Monic ∧ W₀ ∣ P ∧ W₀.eval₂ (aeval T).toRingHom Θ = 0 ∧
      ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
        q = 0 := by
  let _ : Algebra (MvPolynomial (Fin s) F) K := (aeval T).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) F) K) := hT
  have : FaithfulSMul (MvPolynomial (Fin s) F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hint : IsIntegral (MvPolynomial (Fin s) F) Θ := ⟨P, hP, h_step_45819⟩
  refine ⟨minpoly _ Θ, minpoly.monic hint, minpoly.isIntegrallyClosed_dvd hint h_step_45819, minpoly.aeval _ Θ,
    fun q hq hlt => ?_⟩
  by_contra h0
  exact absurd (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero h0 hq) (not_le.2 hlt)

theorem alg_hom_coeff_eq_zero_of_mvpoly_lem {T : Fin s → K} {Θ : K} {W₀ : Polynomial (MvPolynomial (Fin s) F)}
    (aux_sym_2099 : ∀ q : Polynomial (MvPolynomial (Fin s) F), q.eval₂ (aeval T).toRingHom Θ = 0 → q.degree < W₀.degree →
      q = 0)
    {ε : Type} (e : ε → F) (w : Polynomial (MvPolynomial (ε ⊕ Fin s) ℤ)) (hw : w.degree < W₀.degree)
    (h_step_37883 : mvpolyPolyEvalDef_14 (algebraMap F K ∘ e) T Θ w = 0) (k : ℕ) : aux_sym_636 (algebraMap F K ∘ e) T (w.coeff k) = 0 := by
  have h0 := aux_sym_2099 _ (by rwa [← alg_hom_aeval_eq_of_mvpoly_lem_22]) (Polynomial.degree_map_le.trans_lt hw)
  rw [aux_eq_lem_16572, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]

abbrev AuxNs73 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : Type := Σ k : Fin W₀.natDegree, (W₀.coeff k).support

def aux_sym_77 (W₀ : Polynomial (MvPolynomial (Fin s) F)) : AuxNs73 W₀ → F := fun p => (W₀.coeff p.1).coeff p.2

def aux_sym_2905 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    MvPolynomial ((γ ⊕ AuxNs73 W₀) ⊕ Fin s) ℤ :=
  ∑ α ∈ (W₀.coeff k).support.attach, X (.inl (.inr ⟨k, α⟩)) * rename Sum.inr (monomial α.1 1)

def lift {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) :
    Polynomial (MvPolynomial ((γ ⊕ AuxNs73 W₀) ⊕ Fin s) ℤ) :=
  Polynomial.X ^ W₀.natDegree + ∑ k : Fin W₀.natDegree, Polynomial.C (aux_sym_2905 W₀ k) * Polynomial.X ^ (k : ℕ)

theorem coeff_eq_of_mvpoly_poly_lem_3 {γ : Type} (c : γ → F) (W₀ : Polynomial (MvPolynomial (Fin s) F)) (k : Fin W₀.natDegree) :
    spec (Sum.elim c (aux_sym_77 W₀)) (aux_sym_2905 (γ := γ) W₀ k) = W₀.coeff k := by
  have hr : (spec (Sum.elim c (aux_sym_77 W₀))).comp
      (rename (R := ℤ) (Sum.inr : Fin s → (γ ⊕ AuxNs73 W₀) ⊕ Fin s)).toRingHom = map (Int.castRingHom F) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp [aux_eq_lem_736]
  have hr' : ∀ p, spec (Sum.elim c (aux_sym_77 W₀)) (rename (Sum.inr : Fin s → (γ ⊕ AuxNs73 W₀) ⊕ Fin s) p) =
      map (Int.castRingHom F) p := fun p => by rw [← hr]; rfl
  simp only [aux_sym_2905, map_sum, map_mul, aux_eq_lem_13650, hr', map_monomial, Sum.elim_inr, aux_sym_77, C_mul_monomial,
    map_one, mul_one]
  conv_rhs => rw [← support_sum_monomial_coeff (W₀.coeff k)]
  exact Finset.sum_attach _ (fun α => monomial α ((W₀.coeff k).coeff α))

theorem poly_of_mvpoly_lem_10 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) : (lift (γ := γ) W₀).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem eq_of_mvpoly_poly_lem_32 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_step_44149 : W₀.Monic) :
    (lift (γ := γ) W₀).map (spec (Sum.elim c (aux_sym_77 W₀))) = W₀ := by
  simp only [lift, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, coeff_eq_of_mvpoly_poly_lem_3]
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (W₀.coeff i) * Polynomial.X ^ i)]
  exact h_step_44149.as_sum.symm

theorem eq_of_mvpoly_poly_lem_41 {γ : Type} (c : γ → F) {W₀ : Polynomial (MvPolynomial (Fin s) F)} (h_step_44149 : W₀.Monic) :
    (lift (γ := γ) W₀).degree = W₀.degree := by
  conv_rhs => rw [← eq_of_mvpoly_poly_lem_32 c h_step_44149]
  exact ((poly_of_mvpoly_lem_10 W₀).degree_map _).symm

theorem poly_coeff_of_mvpoly_lem_15 {γ : Type} (W₀ : Polynomial (MvPolynomial (Fin s) F)) {D N : ℕ}
    (hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ D) (hN : ∀ k, (W₀.coeff k).support.card ≤ N)
    (j : ℕ) : aux_sym_388 (1 + D + N + W₀.natDegree + 1) ((lift (γ := γ) W₀).coeff j) := by
  have aux_sym_8976 : ∀ k, aux_sym_388 (1 + D + N) (aux_sym_2905 (γ := γ) W₀ k) := by
    intro k
    refine aux_sym_6714 (by have := hN k; simp only [Finset.card_attach]; omega)
      (sum_of_mvpoly_lem_2 _ _ fun α _ => aux_lem_8754 (mvpoly_lem_226 _) (aux_sym_10023 (aux_lem_17869 α.1 (hD k α.1 α.2)) _))
  simp only [lift, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  refine aux_lem_33424 (aux_sym_6714 le_rfl ?_) ?_
  · split_ifs
    · exact aux_sym_413 _
    · exact mvpoly_lem_83 _
  · simpa using sum_of_mvpoly_lem_2 (g := 1 + D + N) Finset.univ
      (fun k : Fin W₀.natDegree => if j = (k : ℕ) then aux_sym_2905 (γ := γ) W₀ k else 0) fun k _ => by
        split_ifs
        · exact aux_sym_8976 k
        · exact mvpoly_lem_83 _

theorem mvpoly_le_of_poly_coeff_lem_2 {R : Type} [CommSemiring R] (V : Polynomial (MvPolynomial (Fin s) R)) {D₁ D₂ : ℕ}
    (h1 : V.natDegree ≤ D₁) (h2 : ∀ j, (V.coeff j).totalDegree ≤ D₂) :
    ((optionEquivLeft R (Fin s)).symm V).totalDegree ≤ D₁ + D₂ := by
  refine Finset.sup_le fun β hβ => ?_
  rw [← Finsupp.optionElim_some β] at hβ ⊢
  rw [← mem_support_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply] at hβ
  rw [sum_eq_lem_530]
  have hn : V.coeff (β none) ≠ 0 := fun h0 => by simp [h0] at hβ
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_ne_zero hn).trans h1) ((le_totalDegree hβ).trans (h2 _))

theorem mvpoly_le_lem_99 {σ : Type} {p q : MvPolynomial σ F} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private theorem aux_le_lem_8443 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (b + 2) ^ 3 ≤ G b :=
  calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_100 {a g s m : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (hs : s ≤ a) (hm : m ≤ g) :
    m * (2 * g + 1) ^ s ≤ G g ∧ 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ G g := by
  obtain ⟨X, h_step_47152⟩ : ∃ X, X = a + g + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have h_step_40088 : g + 2 ≤ X := by omega
  have h1 : 2 * g + 1 ≤ X ^ 2 := by
    have := Nat.mul_le_mul h_step_40088 h_step_40088
    rw [sq]; nlinarith
  have hY : (2 * g + 1) ^ s ≤ X ^ (2 * a) :=
    calc (2 * g + 1) ^ s ≤ (X ^ 2) ^ s := Nat.pow_le_pow_left h1 _
      _ = X ^ (2 * s) := by rw [← pow_mul]
      _ ≤ X ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_40752 : 0 < X ^ (2 * a) := Nat.pow_pos (by omega)
  have ha : 2 * a + 3 ≤ (a + 10) ^ 2 := by
    have := Nat.mul_le_mul_left (a + 10) (show 2 ≤ a + 10 by omega)
    rw [sq]; linarith
  have h_step_19720 : X ^ (2 * a + 3) ≤ G g := by
    refine le_trans (Nat.pow_le_pow_right (by omega) ha) ?_
    rw [h_step_47152]; exact hG.2 g
  have aux_sym_5406 : X ^ (2 * a + 3) = X ^ 3 * X ^ (2 * a) := by rw [pow_add, mul_comm]
  have h4 : 4 * X ≤ X ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right X (Nat.pow_le_pow_left hX 2)
  constructor
  · calc m * (2 * g + 1) ^ s ≤ X * X ^ (2 * a) := Nat.mul_le_mul (by omega) hY
      _ ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ (2 * a + 3) := aux_sym_5406.symm
      _ ≤ G g := h_step_19720
  · have e1 : 3 * X ≤ 3 * X * X ^ (2 * a) := Nat.le_mul_of_pos_right _ h_step_40752
    have e2 : X ^ (2 * a) ≤ X * X ^ (2 * a) := Nat.le_mul_of_pos_left _ (by omega)
    have aux_sym_7858 : 4 * X * X ^ (2 * a) ≤ X ^ 3 * X ^ (2 * a) := Nat.mul_le_mul_right _ h4
    calc 1 + 2 * g + (2 * g + 1) ^ s + m + 1 ≤ 3 * X + X ^ (2 * a) := by omega
      _ ≤ 4 * X * X ^ (2 * a) := by rw [show 4 * X * X ^ (2 * a) = 3 * X * X ^ (2 * a) + X * X ^ (2 * a) by ring]; omega
      _ ≤ X ^ 3 * X ^ (2 * a) := aux_sym_7858
      _ = X ^ (2 * a + 3) := aux_sym_5406.symm
      _ ≤ G g := h_step_19720

private theorem aux_sym_33 {a g : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) {H : ℝ} (hH : 1 ≤ H) :
    (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ (G^[3] g : ℕ) * H := by
  have aux_sym_8385 : ∀ b, 4 * (b + 2) ≤ G b := fun b => by
    refine le_trans ?_ (aux_le_lem_8443 hG b)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
  have h2g : 2 * g ≤ G g := le_trans (show 2 * g ≤ 4 * (g + 2) by omega) (aux_sym_8385 g)
  have hB : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgA : g + 2 ≤ G g := le_trans (show g + 2 ≤ 4 * (g + 2) by omega) (aux_sym_8385 g)
  have hAC : G g ≤ G (G g) := le_trans (show G g ≤ 4 * (G g + 2) by omega) (aux_sym_8385 (G g))
  have hCE : G (G g) ^ 3 ≤ G (G (G g)) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (aux_le_lem_8443 hG (G (G g)))
  have aux_sym_1276 : G (2 * g) * (G g * G g) ≤ G^[3] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc G (2 * g) * (G g * G g) ≤ G (G g) * (G (G g) * G (G g)) := Nat.mul_le_mul hB (Nat.mul_le_mul hAC hAC)
      _ = G (G g) ^ 3 := by ring
      _ ≤ _ := hCE
  have h_step_31322 : (G (2 * g) : ℝ) * ((G g : ℝ) * G g) ≤ (G^[3] g : ℕ) := by exact_mod_cast aux_sym_1276
  have h_step_45097 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgA
  have hB0 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h_step_37854 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have e1 : (G g : ℝ) * (g + 2) ≤ G g * G g := mul_le_mul_of_nonneg_left h_step_45097 h_step_37854
  have e2 : (G g : ℝ) * (g + 2) * H ≤ G g * G g * H := mul_le_mul_of_nonneg_right e1 (by linarith)
  have aux_sym_7858 : (G g : ℝ) * 1 ≤ G g * H := mul_le_mul_of_nonneg_left hH h_step_37854
  have hinner : 1 + (G g : ℝ) * (1 + g * H) ≤ (G g * G g) * H := by nlinarith
  calc (G (2 * g) : ℝ) * (1 + G g * (1 + g * H)) ≤ G (2 * g) * ((G g * G g) * H) :=
        mul_le_mul_of_nonneg_left hinner hB0
    _ = (G (2 * g) * (G g * G g)) * H := by ring
    _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right h_step_31322 (by linarith)

end AuxNs4881

open AuxNs4881 in
theorem aux_lem_11367 : auxDef_11132 := by
  intro a G hG hQ hF F K γ _ _ _ _ _ s g c T Θ W H hs hγ h_step_52881 hB hH hc hT aux_sym_5102 _
  classical
  set P₀ := W.map (spec c) with hP₀
  have h_step_33550 : P₀.Monic := h_step_52881.map _
  have h_step_44345 : P₀.eval₂ (aeval T).toRingHom Θ = 0 := by rw [← alg_hom_aeval_eq_of_mvpoly_lem_22]; exact aux_sym_5102
  obtain ⟨W₀, h_step_12335, hdvd, h_step_12386, aux_sym_2099⟩ := aux_lem_393 hT h_step_33550 h_step_44345
  have h_step_11923 : P₀.natDegree ≤ g := Polynomial.natDegree_map_le.trans hB.1
  have hm : W₀.natDegree ≤ g := (Polynomial.natDegree_le_of_dvd hdvd h_step_33550.ne_zero).trans h_step_11923
  set P := (optionEquivLeft F (Fin s)).symm P₀ with hP
  set V := (optionEquivLeft F (Fin s)).symm W₀ with hV
  have hP0 : P ≠ 0 := by
    intro h0
    exact h_step_33550.ne_zero ((optionEquivLeft F (Fin s)).symm.injective (h0.trans (map_zero _).symm))
  have h_step_38647 : V ∣ P := map_dvd _ hdvd
  have hPdeg : P.totalDegree ≤ 2 * g := by
    refine (mvpoly_le_of_poly_coeff_lem_2 P₀ h_step_11923 (D₂ := g) fun j => ?_).trans (by omega)
    rw [hP₀, Polynomial.coeff_map, aeval_eq_of_mvpoly_lem_112]
    exact (mvpoly_le_of_ring_hom_lem_4 _ _).trans ((mvpoly_le_lem_147 _).trans (hB.2 j).1)
  have h_step_28248 : ∀ k α, V.coeff (Finsupp.optionElim k α) = (W₀.coeff k).coeff α := by
    intro k α
    rw [← optionEquivLeft_coeff_coeff, hV, AlgEquiv.apply_symm_apply]
  have hD : ∀ k, ∀ α ∈ (W₀.coeff k).support, (α.sum fun _ e => e) ≤ 2 * g := by
    intro k α hα
    have hα' : Finsupp.optionElim k α ∈ V.support := by
      rw [mem_support_iff, h_step_28248]; exact mem_support_iff.1 hα
    have := (le_totalDegree hα').trans ((mvpoly_le_lem_99 h_step_38647 hP0).trans hPdeg)
    rw [sum_eq_lem_530] at this
    omega
  have hN : ∀ k, (W₀.coeff k).support.card ≤ (2 * g + 1) ^ s := fun k => aux_le_lem_8643 _ (hD k)
  obtain ⟨h_step_40890, hsize⟩ := aux_le_lem_100 hG hs hm
  have h_step_38792 : ∑ l, ht (c l) ≤ g * H := by
    calc ∑ l, ht (c l) ≤ (Finset.univ : Finset γ).card • H := Finset.sum_le_card_nsmul _ _ _ fun l _ => hc l
      _ = card γ * H := by rw [nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have h_step_47406 : ∀ β, ht (P.coeff β) ≤ G g * (1 + g * H) := by
    intro β
    rw [← Finsupp.optionElim_some β, ← optionEquivLeft_coeff_coeff, hP, AlgEquiv.apply_symm_apply, hP₀,
      Polynomial.coeff_map, aeval_eq_of_mvpoly_lem_112, coeff_map]
    refine (hQ g F γ c _ ⟨(split (W.coeff (β none))).coeff β.some, 1, coeff_of_mvpoly_lem_5 (hB.2 _) _,
      aux_sym_413 g, by simp, by simp⟩).trans ?_
    have h_step_41509 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    gcongr
  have h_step_14935 := hF (2 * g) F (Option (Fin s)) P V (G g * (1 + g * H)) (by simp; omega) hP0 hPdeg h_step_47406 h_step_38647
    ⟨Finsupp.optionElim W₀.natDegree 0, by rw [h_step_28248, h_step_12335.coeff_natDegree]; simp⟩
  refine ⟨AuxNs73 W₀, inferInstance, aux_sym_77 W₀, lift W₀, poly_of_mvpoly_lem_10 W₀, ?_, ⟨?_, fun j => ?_⟩, fun p => ?_, ?_,
    fun w hw h_step_37883 k => ?_, fun δ' d' w hw h_step_37883 k => ?_⟩
  · calc card (AuxNs73 W₀) = ∑ k : Fin W₀.natDegree, (W₀.coeff k).support.card := by
          simp [Fintype.card_sigma]
      _ ≤ ∑ _k : Fin W₀.natDegree, (2 * g + 1) ^ s := Finset.sum_le_sum fun k _ => hN k
      _ = W₀.natDegree * (2 * g + 1) ^ s := by simp
      _ ≤ G g := h_step_40890
  · rw [Polynomial.natDegree_eq_of_degree_eq (eq_of_mvpoly_poly_lem_41 c h_step_12335)]
    omega
  · exact aux_sym_6714 (by omega) (poly_coeff_of_mvpoly_lem_15 W₀ hD hN j)
  · rw [aux_sym_77, ← h_step_28248]
    exact (h_step_14935 _).trans (aux_sym_33 hG hH)
  · rw [alg_hom_aeval_eq_of_mvpoly_lem_22, eq_of_mvpoly_poly_lem_32 c h_step_12335]; exact h_step_12386
  · exact alg_hom_coeff_eq_zero_of_mvpoly_lem aux_sym_2099 _ w (hw.trans_eq (eq_of_mvpoly_poly_lem_41 c h_step_12335)) h_step_37883 k
  · refine alg_hom_coeff_eq_zero_of_mvpoly_lem aux_sym_2099 _ w (hw.trans_eq ?_) h_step_37883 k
    rw [(poly_of_mvpoly_lem_10 W₀).degree_map, eq_of_mvpoly_poly_lem_41 c h_step_12335]

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
