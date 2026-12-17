module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.NumberField.NumberFieldDerivationMvpoly33
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs890.aux_sym_7242 aux_sym_5167.AuxNs2660.aux_sym_335
open Fintype (card)

namespace AuxNs6810

variable {M γ : Type} [Field M] [CharZero M]

theorem aeval_eval_of_mvpoly_lem_12 (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aux_lem_24769 {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem of_mvpoly_lem_268 {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : aux_sym_388 g F) (hc : c ≤ 2 ^ h) :
    aux_sym_388 (h + g) (c • F) := by
  have hC : aux_sym_388 h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (aux_lem_31905 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (aux_lem_31905 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem poly_coeff_of_mvpoly_lem_4 {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : AuxNs4315 g Q)
    (j n : ℕ) : aux_sym_388 (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (aux_lem_31905 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine of_mvpoly_lem_268 (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem mvpoly_poly_ne_zero_lem_5 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : aux_sym_9536 g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, aux_sym_388 (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  set Q := optionEquivLeft ℤ γ H with h_step_15839
  have hQ : AuxNs4315 g Q := (aux_lem_31905 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H h_step_53716
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with h_step_3303
  have hf : Function.Injective f := aux_lem_24769 hy
  have h_step_17208 : Q ≠ 0 := fun h => h_step_8519 ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set h_step_24671 := Q.map f with h_step_16133
  have h_step_44000 : h_step_24671 ≠ 0 := by rw [Ne, h_step_16133, Polynomial.map_eq_zero_iff hf]; exact h_step_17208
  have h_step_18592 : h_step_24671.eval x = 0 := by rw [h_step_16133, h_step_3303, ← aeval_eval_of_mvpoly_lem_12]; exact h_step_39941
  have ex : ∃ j, (Polynomial.derivative^[j] h_step_24671).eval x ≠ 0 := by
    refine ⟨h_step_24671.natDegree, ?_⟩
    have aux_sym_8921 : (Polynomial.derivative^[h_step_24671.natDegree] h_step_24671).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative h_step_24671 h_step_24671.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero aux_sym_8921, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 h_step_44000)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) h_step_18592
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] h_step_24671).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have aux_sym_6640 : (Polynomial.derivative (Polynomial.derivative^[k] h_step_24671)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k h_step_24671]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have h_step_1237 : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] h_step_24671 :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at h_step_1237
    rw [← h_step_1237, Polynomial.derivative_zero, Polynomial.eval_zero] at aux_sym_6640
    exact aux_sym_6640 rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [h_step_1237]; exact hk, by rw [h_step_1237]; exact aux_sym_6640⟩
  · rw [← Function.iterate_add_apply]
    exact poly_coeff_of_mvpoly_lem_4 hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem poly_aeval_of_mvpoly_lem_7 {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem poly_coeff_of_mvpoly_lem_8 {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, aux_sym_388 s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    AuxNs6360 s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem aux_sym_6781 {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : aux_sym_9536 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_step_8519, -, h_step_39941⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact h_step_39941)
  exact h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (aux_sym_5060.trans (map_zero _).symm))

theorem aeval_lem_34 {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem aux_lem_23 {a : ℕ} {G : ℕ → ℕ} (hT : AuxNs5212 a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.aux_sym_6938 g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end AuxNs6810

open AuxNs6810 in
theorem aux_lem_28866 : AuxNs6810 := by
  intro h_step_52772 aux_sym_9085 a G G' aux_sym_5024 M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := aux_sym_5024.1
  set y : γ → M := t ∘ e with h_step_54288
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have aux_sym_8186 := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      AuxNs6360 s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, aux_sym_6589, aux_sym_10642, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left aux_sym_10642)
    have hq : AuxNs6360 (G' g) y c := ⟨u, v, aux_sym_6714 hs hu, aux_sym_6714 hs aux_sym_6589, aux_sym_10642, huv⟩
    have h_step_42409 : AuxNs6360 (G' g) y c⁻¹ :=
      ⟨v, u, aux_sym_6714 hs aux_sym_6589, aux_sym_6714 hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ h_step_42409 h)
  have aux_sym_5417 : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, aux_sym_9536 g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, h_step_28935⟩ := mvpoly_poly_ne_zero_lem_5 hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with h_step_493
    have aux_sym_6094 : p.Monic := poly_aeval_of_mvpoly_lem_7 hPl
    have hpx : p.eval x = 0 := by rw [h_step_493, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [h_step_493, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero h_step_28935 (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with h_step_49589
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with h_step_32497
    have h_step_4910 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [h_step_49589, aeval_rename]
      rfl
    have h_step_32377 : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [h_step_32497, map_mul, aeval_X, aeval_eval_of_mvpoly_lem_12, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [h_step_32377]
      exact mul_ne_zero hx0 h_step_28935
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [h_step_32377, h_step_4910, hpd]
      field_simp
    have hsA : aux_sym_388 (g * g + g) A :=
      (aux_lem_31905 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : aux_sym_388 (2 * (g * g + g) + 2) B := by
      have hB' : aux_sym_388 (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (aux_lem_31905 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : aux_sym_388 1 (X none : MvPolynomial (Option γ) ℤ) := (aux_lem_31905 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (aux_lem_31905 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have aux_sym_2965 := aux_lem_23 hT g
    have hquot : AuxNs6360 (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, aux_sym_6714 (by linarith) hsA, aux_sym_6714 aux_sym_2965 hsB, hB0, hBA⟩
    have hxt : aux_sym_9536 g t x := by
      obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => h_step_8519 (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (aux_lem_31905 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact h_step_39941
    have am := hT.aux_sym_5779 ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, aux_sym_9536 (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact aux_sym_10705 (hT.aux_sym_582 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have h_step_1908 := aux_sym_8186.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := aux_sym_6781 hy hx
      have h_step_9423 : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [h_step_9423, div_eq_mul_inv]
      exact (aeval_lem_34 hxa A).mul (IsAlgebraic.inv_iff.2 (aeval_lem_34 hxa B))
    have h_step_10423 := aux_sym_8186.base (G (G g)) γ y _ hy (fun l => aux_sym_10705 (hT.aux_sym_582 1 _) (hwt (some l))) h_step_1908 halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := mvpoly_poly_ne_zero_lem_5 hy h_step_10423
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with h_step_34025
    have hqm : q.Monic := poly_aeval_of_mvpoly_lem_7 hQl
    have h_step_14307 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [h_step_34025, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := aux_sym_5024.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have aux_sym_4074 : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := aux_sym_5024.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := aux_lem_23 hT (G (G (G g)))
      linarith
    refine of_poly_subalgebra_lem_2 D h_step_52772 hR.1 (hR.2.2.2 D hD).1 aux_sym_6094 hqm ?_ hx0 hpx hd h_step_14307
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (poly_coeff_of_mvpoly_lem_8 (fun n => hPb 0 n) hPl k)
    · exact coef D hD aux_sym_4074 (Polynomial.mem_support_iff.1 hk) (poly_coeff_of_mvpoly_lem_8 (fun n => hQb 0 n) hQl k)
  have hfin : {x | aux_sym_9536 g y x ∧ x ∈ O}.Finite := (aux_sym_9085 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have h_step_26337 : ∀ x, x ∈ (T : Set M) ↔ aux_sym_9536 g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs h_step_16278 => le_sup_right (a := R) (Algebra.subset_adjoin ((h_step_26337 s).2 ⟨hs, h_step_16278⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => aux_lem_21223 le_sup_left (aux_sym_5417 D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((h_step_26337 z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact aux_lem_21223 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (h_step_26337 r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (of_subalgebra_lem_53 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (aux_lem_21223 le_sup_left (aux_sym_5417 D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu aux_sym_6589 =>
      rw [map_add]
      exact hu.add aux_sym_6589
    | mul u v hu' hv' hu aux_sym_6589 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((of_subalgebra_lem_53 hu').mul aux_sym_6589).add ((of_subalgebra_lem_53 hv').mul hu)

end aux_sym_5167.AuxNs5494
