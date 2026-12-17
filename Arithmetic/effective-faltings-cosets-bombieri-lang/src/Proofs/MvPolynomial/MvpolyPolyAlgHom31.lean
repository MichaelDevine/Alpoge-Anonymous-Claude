module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly100

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs1070

variable {σ τ : Type}

theorem mvpoly_lem_105 (a b : σ) : aux_sym_388 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := aux_lem_31905 σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, aux_sym_1264, -⟩ := aux_lem_31905 σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact aux_sym_1264 (AuxNs3511.mvpoly_lem_226 a) (hneg (AuxNs3511.mvpoly_lem_226 b))

theorem aux_sym_10023 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g P P
  exact h hP f

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g' P Q
  exact h hP hQ

theorem aux_lem_9332 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g P P
  exact h hP k

theorem sum_of_mvpoly_lem_2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g g 0 0
  exact (h s f hf).1

theorem aeval_eq_lem_166 {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem aeval_eq_lem_149 {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end AuxNs1070

theorem aux_lem_19657 : AuxNs1070 := by
  intro G G' aux_sym_5952 hT E g R x _ hR aux_sym_8921 h_step_36023 hx
  classical
  have hL : Lift G G' := AuxNs156.lift (i := 0) aux_sym_5952
  have h_step_51424 : AuxNs32.auxDef_13 G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : AuxNs1828 := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let aux_sym_8391 : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ aux_sym_8391 := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, aux_sym_8391, y', RatFunc.algebraMap_X]
    · simp [w, aux_sym_8391, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, aux_sym_8391, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ aux_sym_8391 := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', aux_sym_8391]
  have h_step_1561 : aeval aux_sym_8391 h = R := by
    simp only [h, aux_sym_8391, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval aux_sym_8391 f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [AuxNs1070.aeval_eq_lem_149 (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, AuxNs1070.aeval_eq_lem_166 (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have aux_sym_8036 : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, h_step_1561]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [AuxNs1070.aeval_eq_lem_149 (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, AuxNs1070.aeval_eq_lem_166 (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, aux_sym_9536 (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, AuxNs3511.aux_sym_6714 (by omega) (AuxNs1070.mvpoly_lem_105 _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := h_step_36023 (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => h_step_8519 (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), AuxNs3511.aux_sym_6714 (by omega) (AuxNs1070.aux_sym_10023 h_step_53716 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [h_step_39941, map_zero])
  have hh : aux_sym_388 (2 * g + 2) h := by
    have := AuxNs1070.sum_of_mvpoly_lem_2 (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => AuxNs3511.aux_sym_6714 (by have := i.2; omega)
        (AuxNs1070.aux_lem_8754 (AuxNs3511.mvpoly_lem_226 _) (AuxNs1070.aux_lem_9332 (AuxNs3511.mvpoly_lem_226 _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact AuxNs3511.aux_sym_6714 (by omega) this
  obtain ⟨H, h_step_8519, h_step_53716, hHs⟩ := h_step_51424 E' (2 * g + 2) _ w Sum.inl h rfl hsize hh aux_sym_8036
  have hspec : AuxNs3351 w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval aux_sym_8391 f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', AuxNs3511.aeval_eq_of_mvpoly_ring_hom_lem_9, hf', map_zero]
  have aux_sym_6647 : aeval w' h = 0 := by
    rw [hw', AuxNs3511.aeval_eq_of_mvpoly_ring_hom_lem_9, h_step_1561]
    simpa using hx
  refine ⟨H, h_step_8519, AuxNs3511.aux_sym_6714 ?_ h_step_53716, hHs E.K w' hspec aux_sym_6647⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (aux_sym_5952.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from aux_sym_5952.1.1 h1) (by norm_num)

end AuxNs3019.AuxNs3294
