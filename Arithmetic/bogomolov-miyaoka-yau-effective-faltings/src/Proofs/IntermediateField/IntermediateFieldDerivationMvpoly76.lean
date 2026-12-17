module
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomNeZero3
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEqZero2
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEqZero
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationEq
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly100

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4442
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_5801 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P := (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem of_mvpoly_lem_309 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : aux_sym_388 g P) :
    aux_sym_388 g (rename f P) := (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem mvpoly_lem_28 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ) (hP : aux_sym_388 g P) :
    aux_sym_388 (2 * g) (pderiv i P) := (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem aux_lem_31768 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (aux_lem_31905 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((aux_lem_31905 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem of_mvpoly_lem_4 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) := (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_lem_214 {σ : Type} (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private theorem sum_of_finset_lem {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem aeval_of_mvpoly_lem_61 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_lem_31905 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem aux_le_lem_5729 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m a : ℕ) (ha : a ≤ G (G m)) :
    2 + 2 * (2 * G (G m) + 1 + a) ≤ G^[50] m := by
  obtain ⟨-, -, -, hmono, aux_sym_446, h_step_256, -⟩ := aux_lem_6251 G hG
  have hβ : G (G m) ≤ G^[3] m := hmono 2 3 m m (by norm_num) le_rfl
  have h7 : 7 ≤ G^[3] m := le_trans (by norm_num) (h_step_256 m)
  have hmul : 7 * G^[3] m ≤ G^[4] m := (aux_sym_446 3 m 7 (G^[3] m) h7 le_rfl).2.1
  have h4 : G^[4] m ≤ G^[50] m := hmono 4 50 m m (by norm_num) le_rfl
  have h_step_42554 := h_step_256 m
  have h5 : 2 + 2 * (2 * G (G m) + 1 + a) ≤ 7 * G^[3] m := by omega
  exact h5.trans (hmul.trans h4)

private theorem aeval_eq_of_ring_hom_lem_3 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : σ → A)
    (h : MvPolynomial σ ℤ) : aeval (fun i => f (z i)) h = f (aeval z h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_eq_of_mvpoly_lem_9 {σ κ Ω : Type} [CommRing κ] [CommRing Ω] [Algebra κ Ω] (W : σ → Ω)
    (h : MvPolynomial σ ℤ) : aeval W (MvPolynomial.map (Int.castRingHom κ) h) = aeval W h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, map_X, aeval_X, aeval_X]

private theorem aeval_of_mvpoly_lem_78 {γ k A σ : Type} [Field k] [CommRing A] [Algebra k A] (c : γ → k) (z : σ → A)
    (Q : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => algebraMap k A (c j)) z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem mvpoly_aeval_lem_45 {γ k σ : Type} [Field k] [DecidableEq σ] (c : γ → k) (Q : MvPolynomial (γ ⊕ σ) ℤ)
    (j : σ) : pderiv j (aeval (Sum.elim (fun j => C (c j)) X) Q : MvPolynomial σ k) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr j) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp, Derivation.leibniz, pderiv_X]
    | inr i =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, Pi.single_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aux_sym_8037 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {x : Fin (r + 1) → K}
    (hx : ∀ l, x l ∈ O) (p : MvPolynomial (Fin (r + 1)) k) : aeval x p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

private theorem alg_hom_eq_lem_399 {O : ValuationSubring K} (hk : ∀ a, algebraMap k K a ∈ O) {a : k} (ha : a ≠ 0) :
    O.valuation (algebraMap k K a) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hk a)
  have h2 := (O.valuation_le_one_iff _).mpr (hk a⁻¹)
  refine le_antisymm h1 ?_
  have : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : _) = O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) := this.symm
    _ ≤ O.valuation (algebraMap k K a) := mul_le_of_le_one_right' h2

private theorem aux_lem_23960 {G : ℕ → ℕ} (hT : AuxNs210 G) (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (i : Fin Φ.n) (l : Fin (r + 1)) : aux_sym_9536 (G (g + 2)) (finsetDef_443 c U ξ T) (Φ.D i (ξ l / ξ b)) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  let v : Fin (r + 1) ⊕ Fin (r + 1) → K := Sum.elim ξ fun j => Φ.D i (ξ j)
  have aux_sym_6589 : ∀ j, aux_sym_9536 (g + 2) (finsetDef_443 c U ξ T) (v j) := by
    rintro (j | j)
    · exact aux_sym_10705 (by omega) (hΦ.2.2.2.2.2.2 j).1
    · exact aux_sym_10705 (by omega) ((hΦ.2.2.2.2.2.2 j).2 i)
  have hnum : aux_sym_388 (g + 2) (MvPolynomial.X (Sum.inr l) * MvPolynomial.X (Sum.inl b) -
      MvPolynomial.X (Sum.inl l) * MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) :=
    aux_lem_5801 (by omega) (aux_lem_31768 (of_mvpoly_lem_4 (mvpoly_lem_214 _) (mvpoly_lem_214 _)) (of_mvpoly_lem_4 (mvpoly_lem_214 _) (mvpoly_lem_214 _)))
  have hden : aux_sym_388 (g + 2) (MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inl b) :
      MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := aux_lem_5801 (by omega) (of_mvpoly_lem_4 (mvpoly_lem_214 _) (mvpoly_lem_214 _))
  have hq : AuxNs6360 (g + 2) v (Φ.D i (ξ l / ξ b)) := by
    refine ⟨_, _, hnum, hden, ?_, ?_⟩
    · simpa [v] using mul_ne_zero hb hb
    · have h := Derivation.leibniz_div (Φ.D i) (ξ l) (ξ b)
      simp only [v, map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [h]
      simp only [smul_eq_mul]
      field_simp
  exact (hT.1.2.1 (auxDef_3569 hΦ) (g + 2) _).1 v _ aux_sym_6589 hq

theorem aux_lem_30106 (G G' G'' : ℕ → ℕ) (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') (hT : AuxNs210 G) (hC : aux_decl_773 G)
    (hL : AuxNs2489 G G') {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.AuxNs1344 o ξ) {U : Finset γ} {T : Finset (Fin (r + 1))}
    (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (O : ValuationSubring K) (hk : ∀ a, algebraMap k K a ∈ O) (hx : ∀ l, ξ l / ξ b ∈ O)
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) (h_step_13612 : Fintype.card ι' ≤ g)
    (h_step_52148 : ∀ i, aux_sym_9536 (G' g) (finsetDef_443 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i)))
    (hτ : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (X : Fin (r + 1) → L) (N : ℕ)
      (R : Fin N → MvPolynomial (Fin (r + 1)) k),
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p = 0 → aeval X p = 0) ∧
      (∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval (fun l => ξ l / ξ b) p) < 1) ∧
      (∀ i, aeval X (τ i) = 0) ∧
      (∀ l, aux_sym_9536 (G'^[9] g) (finsetDef_443 c U ξ T) (aeval (fun j => ξ j / ξ b) (R l)) ∧ aeval X (R l) = 0) ∧
      (∀ V : Fin (r + 1) → L, (∀ l, ∑ j, aeval X (pderiv j (R l)) * V j = 0) →
        ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → ∑ j, aeval X (pderiv j p) * V j = 0) ∧
      ∀ F : MvPolynomial (Fin N × Fin Φ.n) ℤ, aux_sym_388 2 F →
        O.valuation (aeval (fun q => Φ.D q.2 (aeval (fun j => ξ j / ξ b) (R q.1))) F) < 1 →
        aeval (fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)) F = 0 := by
  classical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with h_step_5469
  have h_step_43943 : aux_sym_8606 G := aux_sym_5952.1
  let w : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → K :=
    Sum.elim (fun j => algebraMap k K (c j))
      (Sum.elim x (Sum.elim (fun q => Φ.D q.1 (x q.2)) fun j => aeval x (τ j)))
  have h_step_18087 : ∀ i, w i ∈ O := by
    rintro (j | l | q | j)
    · exact hk _
    · exact hx l
    · show Φ.D q.1 (x q.2) ∈ O
      rw [show Φ.D q.1 (x q.2) = aeval x (d q.1 q.2) from hd q.1 q.2]
      exact aux_sym_8037 hk hx _
    · exact aux_sym_8037 hk hx (τ j)
  let h_step_5050 : _ → O := fun i => ⟨w i, h_step_18087 i⟩
  let aux_sym_7898 := fun i => IsLocalRing.residue O (h_step_5050 i)
  have hres : ∀ h : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ, aeval aux_sym_7898 h = 0 ↔ O.valuation (aeval w h) < 1 := by
    intro h
    rw [show aeval aux_sym_7898 h = IsLocalRing.residue O (aeval h_step_5050 h) from aeval_eq_of_ring_hom_lem_3 _ _ h,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [show ((aeval h_step_5050 h : O) : K) = aeval w h from (aeval_eq_of_ring_hom_lem_3 O.subtype h_step_5050 h).symm]
  haveI : CharZero (IsLocalRing.ResidueField O) := by
    let f : k →+* IsLocalRing.ResidueField O :=
      (IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hk)
    letI := f.toAlgebra
    exact charZero_of_injective_algebraMap f.injective
  have h_step_45063 : g + 2 ≤ G' g := (Nat.le_self_pow (by omega) (g + 2)).trans (hJ'.1.2 g)
  have h_step_7559 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ G' g := by
    have hn : Φ.n ≤ ω.g := by simpa using Φ.independent.fintype_card_le_finrank
    have h1 := hΦ.2.1
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := hJ'.1.2 g
    have h4 : Φ.n * (r + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have h_step_2695 : G g ≤ G' g := le_trans (h_step_43943.1 ((aux_lem_6251 G h_step_43943).1 g).le) (aux_le_lem_6326 aux_sym_5952 g)
  have aux_sym_7803 : G (g + 2) ≤ G' g :=
    (h_step_43943.1 ((Nat.le_self_pow (by omega) (g + 2)).trans (h_step_43943.2 g))).trans (aux_le_lem_6326 aux_sym_5952 g)
  have h_step_40115 : ∀ i, aux_sym_9536 (G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))))
      (finsetDef_443 c U ξ T) (w i) := by
    have hg1 : G' g ≤ G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) :=
      Nat.le_add_right _ _
    rintro (j | l | q | j)
    · exact aux_sym_10705 (by omega) (alg_hom_lem_79 hΦ j)
    · exact aux_sym_10705 (h_step_2695.trans hg1) (aux_lem_2721 hT hΦ hb l)
    · exact aux_sym_10705 (aux_sym_7803.trans hg1) (aux_lem_23960 hT hΦ hb q.1 q.2)
    · exact aux_sym_10705 hg1 (h_step_52148 j)
  set g' := G' g + Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) with hg'
  obtain ⟨m, Ω, _, _, _, W, aux_sym_5197, hgm, h_step_43070, hWx, h_step_39657, hWs, h_step_7366⟩ := hL g' _ _ aux_sym_7898 (by omega)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (IsLocalRing.ResidueField O) Ω).injective
  have h_step_52967 : ∀ h : MvPolynomial _ ℤ, aeval W h = 0 → aeval aux_sym_7898 h = 0 := fun h hh => by
    have := hWx (MvPolynomial.map (Int.castRingHom (IsLocalRing.ResidueField O)) h) (by rwa [aeval_eq_of_mvpoly_lem_9])
    rwa [aeval_eq_of_mvpoly_lem_9] at this
  have h_step_29084 : ∀ h : MvPolynomial _ ℤ, aux_sym_388 (G^[50] m) h → aeval aux_sym_7898 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun aux_sym_8036 => h_step_7366 h hb aux_sym_8036 h0
  have h_step_3107 : ∀ h : MvPolynomial _ ℤ, aux_sym_388 (G^[50] m) h → O.valuation (aeval w h) < 1 → aeval W h = 0 :=
    fun h hb aux_sym_6589 => h_step_29084 h hb ((hres h).2 aux_sym_6589)
  have h_step_16462 : AuxNs3351 w W := by
    have h_step_40784 : G g' ≤ G^[50] m := by
      have := (aux_lem_6251 G h_step_43943).2.2.2.1 1 50 g' m (by norm_num) hgm
      simpa using this
    refine hC (auxDef_3569 hΦ) g' _ w ⟨?_, by omega, ?_⟩ Ω W fun h hh hw0 =>
      h_step_3107 h (AuxNs3511.aux_sym_6714 h_step_40784 hh)
        (by have h_step_27701 : aeval w h = 0 := hw0; rw [h_step_27701, map_zero]; exact zero_lt_one)
    · show Fintype.card (U ⊕ T) ≤ g'
      have h1 := hΦ.2.1
      have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h3 : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    · exact h_step_40115
  have hc₁ : AuxNs3351 c fun j => W (Sum.inl j) := fun h hh => by
    have h1 : aeval w (rename Sum.inl h) = 0 := by
      rw [aeval_rename]
      exact (aeval_eq_of_ring_hom_lem_3 (algebraMap k K) c h).trans (by rw [hh, map_zero])
    have := h_step_16462 _ h1
    rwa [aeval_rename] at this
  have hc₂ : AuxNs3351 (fun j => W (Sum.inl j)) c := fun h hh => by
    have h1 : aeval W (rename Sum.inl h) = 0 := by rw [aeval_rename]; exact hh
    have h2 := (hres _).1 (h_step_52967 _ h1)
    rw [aeval_rename, show w ∘ Sum.inl = fun j => algebraMap k K (c j) from rfl,
      aeval_eq_of_ring_hom_lem_3 (algebraMap k K) c h] at h2
    by_contra aux_sym_8036
    rw [alg_hom_eq_lem_399 hk aux_sym_8036] at h2
    exact lt_irrefl _ h2
  obtain ⟨ψ, hψ⟩ := ring_hom_eq_lem_62 hΦ.1 hc₁ hc₂
  letI : Algebra k Ω := ψ.toAlgebra
  have h_step_16479 : ∀ a, algebraMap k Ω a = ψ a := fun _ => rfl
  set X : Fin (r + 1) → Ω := fun l => W (Sum.inr (Sum.inl l)) with h_step_47152
  let h_step_9805 : γ ⊕ Fin (r + 1) → γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) :=
    Sum.elim Sum.inl fun l => Sum.inr (Sum.inl l)
  have h_step_21582 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval w (rename h_step_9805 Q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) Q := fun Q => by
    rw [aeval_rename]
    exact congrArg (fun f => aeval f Q) (funext fun v => by cases v <;> rfl)
  have h_step_27190 : ∀ Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aeval W (rename h_step_9805 Q) = aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) Q := fun Q => by
    rw [aeval_rename]
    refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
    cases v with
    | inl j => exact (hψ j).symm
    | inr l => rfl
  have h_step_45022 : ∀ p : MvPolynomial (Fin (r + 1)) k, ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ),
      aeval c e ≠ 0 ∧ algebraMap k K (aeval c e) * aeval x p = aeval w (rename h_step_9805 Q) ∧
        algebraMap k Ω (aeval c e) * aeval X p = aeval W (rename h_step_9805 Q) := by
    intro p
    obtain ⟨e, Q, he, hQ⟩ := aux_lem_12963 hΦ.1 p
    refine ⟨e, Q, he, ?_, ?_⟩
    · have := congrArg (aeval x) hQ
      rwa [map_mul, aeval_C, aeval_of_mvpoly_lem_78, ← h_step_21582] at this
    · have := congrArg (aeval X) hQ
      rwa [map_mul, aeval_C, aeval_of_mvpoly_lem_78, ← h_step_27190] at this
  have h_step_54110 : ∀ e : MvPolynomial γ ℤ, aeval W (rename Sum.inl e) = algebraMap k Ω (aeval c e) := fun e => by
    rw [aeval_rename, h_step_16479, ← aeval_eq_of_ring_hom_lem_3 ψ c e]
    exact congrArg (fun f => aeval f e) (funext fun j => (hψ j).symm)
  have h_step_40540 : ∀ e : MvPolynomial γ ℤ, aeval w (rename Sum.inl e) = algebraMap k K (aeval c e) := fun e => by
    rw [aeval_rename]
    exact aeval_eq_of_ring_hom_lem_3 (algebraMap k K) c e
  have h_step_2030 : ∀ (p : MvPolynomial (Fin (r + 1)) k) i, w i = aeval x p → W i = aeval X p := by
    intro p i hi
    obtain ⟨e, Q, he, hxQ, h_step_3155⟩ := h_step_45022 p
    have h0 : aeval w (rename Sum.inl e * MvPolynomial.X i - rename h_step_9805 Q) = 0 := by
      rw [map_sub, map_mul, h_step_40540, aeval_X, hi, hxQ, sub_self]
    have h1 := h_step_16462 _ h0
    rw [map_sub, map_mul, h_step_54110, aeval_X, ← h_step_3155, sub_eq_zero] at h1
    exact mul_left_cancel₀ ((map_ne_zero _).mpr he) h1
  have ha : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval x p = 0 → aeval X p = 0 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_step_3155⟩ := h_step_45022 p
    rw [hp, mul_zero] at hxQ
    have := h_step_16462 _ hxQ.symm
    rw [← h_step_3155] at this
    exact (mul_eq_zero.mp this).resolve_left ((map_ne_zero _).mpr he)
  have aux_sym_4348 : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 → O.valuation (aeval x p) < 1 := by
    intro p hp
    obtain ⟨e, Q, he, hxQ, h_step_3155⟩ := h_step_45022 p
    rw [hp, mul_zero] at h_step_3155
    have := (hres _).1 (h_step_52967 _ h_step_3155.symm)
    rwa [← hxQ, map_mul, alg_hom_eq_lem_399 hk he, one_mul] at this
  have h_step_49954 : ∀ j, aeval X (τ j) = 0 := by
    intro j
    rw [← h_step_2030 (τ j) (Sum.inr (Sum.inr (Sum.inr j))) rfl]
    have h_step_22576 : 1 ≤ G^[50] m := by
      obtain ⟨-, -, -, hmono, -, h_step_256, -⟩ := aux_lem_6251 G h_step_43943
      have := hmono 3 50 m m (by norm_num) le_rfl
      have := h_step_256 m
      omega
    have := h_step_3107 (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j))))
      (aux_lem_5801 h_step_22576 (mvpoly_lem_214 _)) (by simpa [w] using hτ j)
    simpa using this
  have h_step_17414 : ∀ i l, W (Sum.inr (Sum.inr (Sum.inl (i, l)))) = aeval X (d i l) :=
    fun i l => h_step_2030 (d i l) _ (hd i l)
  have hcU : AlgebraicIndependent ℚ fun j : U => c j := by
    have h := hΦ.2.2.2.2.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap k K).toRatAlgHom h
  set Z : U → Ω := fun j => W (Sum.inl (j : γ)) with h_step_28647
  have h_step_30555 : AlgebraicIndependent ℚ Z := by
    have h := hcU.map' (f := ψ.toRatAlgHom) ψ.injective
    convert h using 1
    funext j
    exact (hψ j).symm
  have hZc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k Ω (c j)) := by
    intro j
    obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := hΦ.2.2.2.2.2.1 j
    have h1 : aux_sym_9536 g Z (algebraMap k Ω (c j)) := by
      refine ⟨H, h_step_8519, h_step_53716, ?_⟩
      have h_step_55675 : (fun o : Option U => o.elim (algebraMap k Ω (c j)) Z) =
          fun o => ψ (o.elim (c j) fun j' : U => c j') := funext fun v => by
        cases v with
        | none => rfl
        | some j' => exact (hψ j').symm
      rw [h_step_55675, aeval_eq_of_ring_hom_lem_3, hH, map_zero]
    exact IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      (AuxNs2489.aux_sym_6781 h_step_30555 h1)
  obtain ⟨B, hB, hBmax⟩ : ∃ B : Finset (Fin (r + 1)), AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1))) ∧
      ∀ l : Fin (r + 1), l ∉ B → ¬ AlgebraicIndependent ℚ fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))) := by
    classical
    let S := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter
      fun B : Finset (Fin (r + 1)) => AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X (t : Fin (r + 1)))
    have h0 : (∅ : Finset (Fin (r + 1))) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinj : Function.Injective
          (Sum.elim id fun t : (∅ : Finset (Fin (r + 1))) => absurd t.2 (Finset.notMem_empty _) : U ⊕ _ → U) := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · exact congrArg _ h
        · exact absurd hb (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
        · exact absurd ha (Finset.notMem_empty _)
      convert h_step_30555.comp _ hinj using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · exact absurd ht (Finset.notMem_empty _)
    obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card ⟨_, h0⟩
    refine ⟨B, (Finset.mem_filter.mp hBS).2, fun l hl hind => ?_⟩
    have h_step_35346 : insert l B ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let φ : U ⊕ (insert l B : Finset (Fin (r + 1))) → Option (U ⊕ B) := Sum.elim (fun j => some (Sum.inl j))
        fun t => if h : (t : Fin (r + 1)) = l then none
          else some (Sum.inr ⟨t, (Finset.mem_insert.mp t.2).resolve_left h⟩)
      have hφ : Function.Injective φ := by
        rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
        · simpa [φ] using h
        · by_cases hb' : b = l <;> simp [φ, hb'] at h
        · by_cases ha' : a = l <;> simp [φ, ha'] at h
        · by_cases ha' : a = l <;> by_cases hb' : b = l
          · subst ha'; subst hb'; rfl
          · simp [φ, ha', hb'] at h
          · simp [φ, ha', hb'] at h
          · simp only [φ, Sum.elim_inr, ha', hb', dite_false, Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            rfl
      convert hind.comp φ hφ using 1
      funext v
      rcases v with j | ⟨t, ht⟩
      · rfl
      · by_cases h : t = l
        · subst h
          simp [φ]
        · simp [φ, h]
    have := hBmax _ h_step_35346
    rw [Finset.card_insert_of_notMem hl] at this
    omega
  haveI : IsScalarTower ℚ (IsLocalRing.ResidueField O) Ω := IsScalarTower.of_algebraMap_eq fun q => by simp
  have h_step_54373 : AlgebraicIndependent ℚ fun t : aux_sym_5197 => W t := h_step_39657.1.restrictScalars (algebraMap ℚ _).injective
  let E₁ : AuxNs1828 := { K := Ω, τ := aux_sym_5197, y := fun t : aux_sym_5197 => W t, indep := h_step_54373 }
  have h_step_18594 : Fintype.card (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ≤ m := by omega
  have hrel : ∀ l, ∃ P : MvPolynomial (Option (U ⊕ B)) ℤ, aux_sym_388 (G (G m)) P ∧
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) P = 0 ∧ (l ∉ B →
      aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) (pderiv none P) ≠ 0) := by
    intro l
    by_cases hl : l ∈ B
    · exact ⟨0, (aux_lem_31905 (Option (U ⊕ B)) (Option (U ⊕ B)) (G (G m)) 0 0 0).2.1, map_zero _, fun h => absurd hl h⟩
    · have h_step_19443 : Fintype.card E₁.τ ≤ m := by
        show Fintype.card aux_sym_5197 ≤ m
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ aux_sym_5197).trans h_step_18594
      have h_step_32736 : Fintype.card (Option (U ⊕ B)) ≤ m := by
        have h1 := hΦ.2.1
        have h2 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
        have h3 : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
        omega
      have h_step_32633 := hT.1.2.2.1 E₁ m (Option (U ⊕ B)) (fun o => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1))))
        ⟨h_step_19443, h_step_32736, fun o => by
          rcases o with _ | (j | t)
          · exact hWs _
          · exact hWs _
          · exact hWs _⟩ (hBmax l hl)
      let E₂ : AuxNs1828 := { K := Ω, τ := U ⊕ B, y := Sum.elim Z fun t : B => X (t : Fin (r + 1)), indep := hB }
      obtain ⟨P, hPb, hP0, hP1⟩ := hT.1.2.2.2.2.2.2.1 E₂ (G m) (X l) h_step_32633
      exact ⟨P, hPb, hP0, fun _ => hP1⟩
  choose R' h_step_32442 h_step_28969 h_step_17547 using hrel
  let f : Fin (r + 1) → Option (U ⊕ B) → γ ⊕ Fin (r + 1) := fun l o =>
    o.elim (Sum.inr l) (Sum.elim (fun j => Sum.inl (j : γ)) fun t => Sum.inr (t : Fin (r + 1)))
  let h_step_16295 : Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := fun l => rename (f l) (R' l)
  let R : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun l => aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (h_step_16295 l)
  have h_step_37400 : ∀ l (Q : MvPolynomial (Option (U ⊕ B)) ℤ),
      aeval (Sum.elim (fun j => algebraMap k Ω (c j)) X) (rename (f l) Q) =
        aeval (fun o : Option (U ⊕ B) => o.elim (X l) (Sum.elim Z fun t : B => X (t : Fin (r + 1)))) Q := by
    intro l Q
    rw [aeval_rename]
    refine congrArg (fun F => aeval F Q) (funext fun o => ?_)
    rcases o with _ | (j | t)
    · rfl
    · exact hψ j
    · rfl
  have h_step_20630 : ∀ l, aeval X (R l) = 0 := fun l => by
    rw [aeval_of_mvpoly_lem_78, h_step_37400]
    exact h_step_28969 l
  have h_step_38055 : ∀ l, aeval x (R l) = aeval w (rename h_step_9805 (h_step_16295 l)) := fun l => by
    rw [aeval_of_mvpoly_lem_78, h_step_21582]
  have hpd : ∀ l j, pderiv j (R l) = aeval (Sum.elim (fun j => C (c j)) MvPolynomial.X) (pderiv (Sum.inr j) (h_step_16295 l)) :=
    fun l j => mvpoly_aeval_lem_45 c (h_step_16295 l) j
  have hf_inj : ∀ l, l ∉ B → Function.Injective (f l) := by
    intro l hl
    rintro (_ | (u₁ | ⟨u₁, hu₁⟩)) (_ | (aux_sym_2424 | ⟨aux_sym_2424, hu₂⟩)) h
    · rfl
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₂) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inl, Sum.inl.injEq] at h
      rw [Subtype.ext h]
    · simp [f] at h
    · simp only [f, Option.elim_none, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      exact absurd (h ▸ hu₁) hl
    · simp [f] at h
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at h
      obtain rfl := h
      rfl
  have h_step_29834 : ∀ l, l ∉ B → ∀ j, j ∉ insert l B → pderiv j (R l) = 0 := by
    intro l hl j hj
    rw [hpd, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro aux_sym_6589
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (R' l) aux_sym_6589)
    rcases o with _ | (j' | ⟨t, ht⟩)
    · simp only [f, Option.elim_none, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_self _ _)
    · simp [f] at ho
    · simp only [f, Option.elim_some, Sum.elim_inr, Sum.inr.injEq] at ho
      exact hj (ho ▸ Finset.mem_insert_of_mem ht)
  have hR₁ : ∀ l, l ∉ B → aeval X (pderiv l (R l)) ≠ 0 := by
    intro l hl
    rw [hpd, aeval_of_mvpoly_lem_78, show (Sum.inr l : γ ⊕ Fin (r + 1)) = f l none from rfl,
      pderiv_rename (hf_inj l hl), h_step_37400]
    exact h_step_17547 l hl
  have h_step_53952 : g' ≤ G (G m) := by
    have h1 := (aux_lem_6251 G h_step_43943).1 m
    have h2 := (aux_lem_6251 G h_step_43943).1 (G m)
    omega
  have aux_sym_7114 : G (G (G m)) ≤ G'^[9] g := by
    obtain ⟨-, -, -, hmono, -, -, -⟩ := aux_lem_6251 G h_step_43943
    obtain ⟨-, -, -, h_step_26193, h_step_42591, -, -⟩ := aux_lem_6251 G' hJ'.1
    have h1 : G (G (G m)) ≤ G' g' := le_trans (hmono 3 50 m m (by norm_num) le_rfl) h_step_43070
    have h2 : g' ≤ G'^[2] g := by
      rw [hg']
      exact (h_step_42591 1 g (G' g) _ le_rfl h_step_7559).1
    have h3 : G' g' ≤ G'^[3] g := hJ'.1.1 h2
    have h4 : G'^[3] g ≤ G'^[9] g := h_step_26193 3 9 g g (by norm_num) le_rfl
    omega
  have h_step_48419 : ∀ l, aux_sym_9536 (G'^[9] g) (finsetDef_443 c U ξ T) (aeval x (R l)) := by
    intro l
    have hRb : aux_sym_388 (G (G m)) (rename h_step_9805 (h_step_16295 l)) := of_mvpoly_lem_309 h_step_9805 (of_mvpoly_lem_309 (f l) (h_step_32442 l))
    have h1 : aux_sym_388 (G (G m)) (1 : MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ) := by
      simpa using (aux_lem_31905 (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) Unit (G (G m)) 0 0 0).2.2.2.1 1
        (Nat.one_le_two_pow)
    have hq := ((hT.1.2.1 (auxDef_3569 hΦ) (G (G m)) _).1 w (aeval x (R l))
      (fun i => aux_sym_10705 h_step_53952 (h_step_40115 i)) ⟨rename h_step_9805 (h_step_16295 l), 1, hRb, h1, by simp, by rw [map_one]; exact (one_mul (aeval x (R l))).trans (h_step_38055 l)⟩)
    exact aux_sym_10705 aux_sym_7114 hq
  refine ⟨Ω, inferInstance, inferInstance, X, r + 1, R, ha, aux_sym_4348, h_step_49954, fun l => ⟨h_step_48419 l, h_step_20630 l⟩, ?_, ?_⟩
  · intro V hV p hp
    exact mvpoly_aeval_eq_zero_of_intermediate_field_lem hΦ.1 Z hZc hB R h_step_29834 (fun l _ => h_step_20630 l) hR₁ V (fun l _ => hV l) p hp
  · intro F hF aux_sym_6589
    let s : Fin (r + 1) × Fin Φ.n → MvPolynomial (γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι'))) ℤ :=
      fun q => ∑ j, rename h_step_9805 (pderiv (Sum.inr j) (h_step_16295 q.1)) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))
    have h_step_12413 : ∀ q : Fin (r + 1) × Fin Φ.n, aeval w (s q) = Φ.D q.2 (aeval x (R q.1)) := by
      intro q
      have hD := IntermediateFieldDerivationNs38.aeval_lem ((Φ.D q.2).restrictScalars ℤ)
        (Sum.elim (fun j => algebraMap k K (c j)) x) (h_step_16295 q.1)
      rw [Fintype.sum_sum_type] at hD
      simp only [Sum.elim_inl, Sum.elim_inr, Derivation.coe_restrictScalars, Derivation.map_algebraMap, smul_zero,
        Finset.sum_const_zero, zero_add, smul_eq_mul] at hD
      rw [show aeval x (R q.1) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) (h_step_16295 q.1) from
        aeval_of_mvpoly_lem_78 c x (h_step_16295 q.1)]
      refine Eq.trans ?_ hD.symm
      simp only [s, map_sum, map_mul, aeval_X, h_step_21582, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    have h_step_12165 : ∀ q : Fin (r + 1) × Fin Φ.n,
        aeval W (s q) = ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j) := by
      intro q
      simp only [s, map_sum, map_mul, aeval_X, h_step_27190, hpd, aeval_of_mvpoly_lem_78]
      exact Finset.sum_congr rfl fun j _ => by rw [h_step_17414]
    have h_step_9688 : aux_sym_388 (G^[50] m) (aeval s F) := by
      have hβ : ∀ q : Fin (r + 1) × Fin Φ.n, aux_sym_388 (2 * G (G m) + 1 + (r + 1)) (s q) := fun q => by
        have h := sum_of_finset_lem Finset.univ (fun j : Fin (r + 1) => rename h_step_9805 (pderiv (Sum.inr j) (h_step_16295 q.1)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (q.2, j))))) fun j _ =>
          of_mvpoly_lem_4 (of_mvpoly_lem_309 h_step_9805 (mvpoly_lem_28 _ (of_mvpoly_lem_309 (f q.1) (h_step_32442 q.1)))) (mvpoly_lem_214 _)
        simpa using h
      refine aux_lem_5801 ?_ (aeval_of_mvpoly_lem_61 hF s hβ)
      have hr : r + 1 ≤ G (G m) := by
        have h1 := hΦ.2.1
        have h2 := (aux_lem_6251 G h_step_43943).1 m
        have h3 := (aux_lem_6251 G h_step_43943).1 (G m)
        omega
      exact aux_le_lem_5729 h_step_43943 m (r + 1) hr
    have hcomp : ∀ (A : Type) [CommRing A] (z : γ ⊕ (Fin (r + 1) ⊕ ((Fin Φ.n × Fin (r + 1)) ⊕ ι')) → A),
        aeval z (aeval s F) = aeval (fun q => aeval z (s q)) F := fun A _ z => by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have h1 : O.valuation (aeval w (aeval s F)) < 1 := by
      rw [hcomp, show (fun q => aeval w (s q)) = fun q => Φ.D q.2 (aeval x (R q.1)) from funext h_step_12413]
      exact aux_sym_6589
    have h2 := h_step_3107 (aeval s F) h_step_9688 h1
    rwa [hcomp, show (fun q => aeval W (s q)) = fun q => ∑ j, aeval X (pderiv j (R q.1)) * aeval X (d q.2 j)
      from funext h_step_12165] at h2


end AuxNs4442
end AuxNs3019.AuxNs3294
