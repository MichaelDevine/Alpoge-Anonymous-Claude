module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 :=
  ⟨X none, X_ne_zero _, AuxNs3435.mvpoly_lem_226 _, by simp⟩

private theorem aux_lem_14107 {K : Type} [Field K] [CharZero K] {P : Polynomial K} {x : K} (hP : P ≠ 0)
    (hx : P.eval x = 0) : ∃ n, (Polynomial.derivative^[n] P).eval x = 0 ∧
      (Polynomial.derivative (Polynomial.derivative^[n] P)).eval x ≠ 0 := by
  have hm : 0 < P.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hP).2 hx
  obtain ⟨n, hn⟩ : ∃ n, P.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  refine ⟨n, Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  have h := Polynomial.eval_iterate_derivative_rootMultiplicity (p := P) (t := x)
  have h0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  rw [hn, Function.iterate_succ_apply'] at h
  rw [hn] at h0
  rw [h, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h0

private theorem poly_coeff_lem_14 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : AuxNs32.AuxNs2804 G) (E : AuxNs1828) {g : ℕ}
    {P : Polynomial E.K} (hd : P.natDegree ≤ g) (hc : ∀ j, aux_sym_9536 g E.y (P.coeff j)) (n k : ℕ) :
    aux_sym_9536 (G^[3] g) E.y ((Polynomial.derivative^[n] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hk : k + n ≤ g
  · have hc₁ : aux_sym_9536 (G g) E.y (P.coeff (k + n)) := aux_sym_10705 (hG.aux_sym_582 1 g) (hc _)
    have hc₂ : aux_sym_9536 (G (G g)) E.y (P.coeff (k + n)) := aux_sym_10705 (hG.aux_sym_582 2 g) (hc _)
    have hb : (((k + n).descFactorial n : ℕ) : ℤ).natAbs ≤ 2 ^ G g := by
      rw [Int.natAbs_natCast]
      calc (k + n).descFactorial n ≤ (k + n) ^ n := Nat.descFactorial_le_pow _ _
        _ ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ 2 ^ G g := Nat.lt_two_pow_self.le
    have h₁ := (hA E (G g) _ _ hc₁ hc₁).2.2.2.2.2 _ hb
    have h₂ := (hA E (G (G g)) _ _ h₁ hc₂).2.1
    rw [Int.cast_natCast] at h₂
    exact h₂
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact aux_sym_10705 (by have := hG.aux_le_lem_9459 3 g; omega) (aux_lem_19447 _)

private abbrev auxDef_87 (τ : Type) (g : ℕ) : Type := τ ⊕ (Fin (g + 1) ⊕ Unit)

private def auxDef_11681 {τ : Type} {g : ℕ} (k : Fin (g + 1)) (o : Option τ) : auxDef_87 τ g :=
  o.elim (Sum.inr (Sum.inl k)) Sum.inl

private def equations {τ : Type} (g : ℕ) (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) :
    auxDef_87 τ g → MvPolynomial (auxDef_87 τ g) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (auxDef_11681 k) (R k))
    fun _ => ∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ))

private theorem mvpoly_eq_zero_lem_74 {σ ι : Type} (f : σ → ι) (p : MvPolynomial σ ℤ) {l : ι}
    (hl : ∀ s, f s ≠ l) : pderiv l (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hl s hs

private theorem finset_of_mvpoly_poly_lem {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] {g : ℕ} (y : τ → K)
    (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) (Q : Polynomial K) (x : K) (pt : auxDef_87 τ g → K)
    (hpy : ∀ t, pt (Sum.inl t) = y t) (hpq : ∀ k, pt (Sum.inr (Sum.inl k)) = Q.coeff k)
    (hpx : pt (Sum.inr (Sum.inr ())) = x) (h_step_17269 : Q.natDegree < g + 1) (hQ : Q.eval x = 0)
    (hQ' : (Polynomial.derivative Q).eval x ≠ 0)
    (h_step_12408 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (R k) = 0)
    (hR1 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (pderiv none (R k)) ≠ 0) :
    mvpolyFinsetAevalDef_14 (Finset.univ.map Function.Embedding.inl) (equations g R) pt := by
  classical
  have hcomp : ∀ k, pt ∘ auxDef_11681 k = fun o : Option τ => o.elim (Q.coeff k) y := fun k => by
    funext o; cases o <;> simp [auxDef_11681, hpq, hpy]
  have hinj : ∀ k : Fin (g + 1), Function.Injective (auxDef_11681 (τ := τ) k) := fun k a b h => by
    cases a <;> cases b <;> simp_all [auxDef_11681]
  have hsum : aeval pt (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) :
      MvPolynomial (auxDef_87 τ g) ℤ) = Q.eval x := by
    rw [Polynomial.eval_eq_sum_range' h_step_17269, ← Fin.sum_univ_eq_sum_range]
    simp [hpq, hpx]
  have aux_sym_2511 : aeval pt (pderiv (Sum.inr (Sum.inr ())) (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) *
      X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (auxDef_87 τ g) ℤ)) = (Polynomial.derivative Q).eval x := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ h_step_17269, ← Fin.sum_univ_eq_sum_range]
    simp [Derivation.leibniz, Derivation.leibniz_pow, hpq, hpx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 hd => ?_⟩
  · rcases i with t | k | u
    · exact absurd (by simp) hi
    · simp only [equations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp]
      exact h_step_12408 k
    · simp only [equations, Sum.elim_inr]
      rw [hsum]
      exact hQ
  · have hT : ∀ t, v (Sum.inl t) = 0 := fun t => aux_sym_6589 _ (by simp)
    have hc : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h := hd (Sum.inr (Sum.inl k)) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl k))] at h
      · simp only [equations, Sum.elim_inr, Sum.elim_inl] at h
        rw [show (Sum.inr (Sum.inl k) : auxDef_87 τ g) = auxDef_11681 k none from rfl, pderiv_rename (hinj k),
          aeval_rename, hcomp] at h
        exact (mul_eq_zero.1 h).resolve_right (hR1 k)
      · intro l _ hl
        rcases l with t | k' | u
        · simp [hT t]
        · have hk : k' ≠ k := fun h => hl (by rw [h])
          simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [mvpoly_eq_zero_lem_74 _ _ fun s => by cases s <;> simp [auxDef_11681, Ne.symm hk], map_zero, mul_zero]
        · simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [mvpoly_eq_zero_lem_74 _ _ fun s => by cases s <;> simp [auxDef_11681], map_zero, mul_zero]
      · simp
    have hx : v (Sum.inr (Sum.inr ())) = 0 := by
      have h := hd (Sum.inr (Sum.inr ())) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ()))] at h
      · simp only [equations, Sum.elim_inr] at h
        rw [aux_sym_2511] at h
        exact (mul_eq_zero.1 h).resolve_right hQ'
      · intro l _ hl
        rcases l with t | k | u
        · simp [hT t]
        · simp [hc k]
        · exact absurd rfl hl
      · simp
    funext l
    rcases l with t | k | u
    · exact hT t
    · exact hc k
    · exact hx

private theorem aux_lem_24229 {K τ β : Type} [CommRing K] [Fintype τ] {a : ℕ} (p : τ ⊕ β → K) (x : K)
    (h : aux_sym_9536 a (fun t : (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) => p t) x) :
    aux_sym_9536 a (p ∘ Sum.inl) x := by
  classical
  obtain ⟨H, hH, hb, he⟩ := h
  let e : τ ≃ (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl t, by simp⟩) ⟨fun a b h => by simpa using h, fun ⟨i, hi⟩ => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨t, rfl⟩⟩
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH ?_, AuxNs3435.aux_sym_10023 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    have hf : ((fun o : Option τ => o.elim x (p ∘ Sum.inl)) ∘ Option.map e.symm) =
        fun o => o.elim x fun t => p t := by
      funext o
      cases o with
      | none => rfl
      | some t => exact congrArg p (congrArg Subtype.val (e.apply_symm_apply t))
    rw [hf]
    exact he

theorem aux_lem_19657 : AuxNs1070 := by
  intro G G' hL hS E g P x hτ hP hd hc hx
  classical
  obtain ⟨hA, -, -, -, -, -, h_step_52128, -, -, h_step_31211, -, -⟩ := hS
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨n, hQ, hQ'⟩ := aux_lem_14107 hP hx
  have h_step_17269 : (Polynomial.derivative^[n] P).natDegree < g + 1 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  have hq := poly_coeff_lem_14 hG hA E hd hc n
  generalize Polynomial.derivative^[n] P = Q at hQ hQ' h_step_17269 hq
  choose R hRb h_step_12408 hR1 using fun k : Fin (g + 1) => h_step_52128 E _ _ (hq k)
  have h4 : ∀ b, G (G^[3] b) = G^[4] b := fun b => (Function.iterate_succ_apply' G 3 b).symm
  have hcard : card (auxDef_87 E.τ g) ≤ G^[4] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.aux_le_lem_9459 1 g
    have h2 := hG.up (hG.aux_sym_266 h1 h1) (show 2 ≤ 4 by norm_num)
    simp only [auxDef_87, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have aux_sym_7917 : ∀ i ∉ (Finset.univ.map Function.Embedding.inl : Finset (auxDef_87 E.τ g)),
      aux_sym_388 (G^[4] g) (equations g R i) := by
    intro i hi
    rcases i with t | k | u
    · exact absurd (by simp) hi
    · exact AuxNs3435.aux_sym_10023 (AuxNs3435.aux_sym_6714 (h4 g).le (hRb k)) _
    · have h_step_12338 : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), aux_sym_388 (g + 1)
          (X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (auxDef_87 E.τ g) ℤ) :=
        fun k _ => AuxNs3435.aux_sym_6714 (by have := k.2; omega)
          (AuxNs3435.aux_lem_8754 (AuxNs3435.mvpoly_lem_226 _) (AuxNs3435.aux_lem_9332 (AuxNs3435.mvpoly_lem_226 _) k))
      have hs := AuxNs3435.sum_of_mvpoly_lem_2 _ _ h_step_12338
      rw [Finset.card_univ, Fintype.card_fin] at hs
      refine AuxNs3435.aux_sym_6714 ?_ hs
      have h1 : g + 1 ≤ G^[1] g := hG.aux_le_lem_9459 1 g
      exact hG.up (hG.aux_sym_266 h1 h1) (show 2 ≤ 4 by norm_num)
  have hE := h_step_31211 (G^[4] g) (auxDef_87 E.τ g) E.K (Finset.univ.map Function.Embedding.inl) (equations g R)
    (Sum.elim E.y (Sum.elim (fun k : Fin (g + 1) => Q.coeff k) fun _ => x)) hcard aux_sym_7917
    (finset_of_mvpoly_poly_lem E.y R Q x _ (fun _ => rfl) (fun _ => rfl) rfl h_step_17269 hQ hQ' h_step_12408 hR1) (Sum.inr (Sum.inr ()))
  have hy := aux_lem_24229 _ x hE
  refine aux_sym_10705 ?_ hy
  exact hL.le (Function.iterate_succ_apply' G 4 g).ge (by norm_num)

end aux_sym_5167.V.AuxNs1934.AuxNs228
