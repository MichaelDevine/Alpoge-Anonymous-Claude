module

public import Proofs.PolynomialRings.CoreMvpolyPolyStruct388
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Core
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs2056

def IsMvpolyPolySuppLePred22 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_sum_mem_of_mvpoly_poly_lem_2 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    IsMvpolyPolySuppLePred22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma combinatorics_graph_le_of_mvpoly_poly_lem_62 {τ : Type} (P Q : MvPolynomial τ ℤ) : IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 (P + Q) support_add, coeff_sum_mem_of_mvpoly_poly_lem_2 P Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_2 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma sum_le_of_mvpoly_poly_lem_34 {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) :=
  Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred22 (by simp [IsMvpolyPolySuppLePred22]) combinatorics_graph_le_of_mvpoly_poly_lem_62 s f

lemma abs_le_lem_2406 {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : IsMvpolyPolySuppLePred22 (monomial s a) ≤ a.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma mvpoly_poly_le_lem_90 {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma combinatorics_graph_le_lem_146 {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def derivAbsDef_18 {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((derivAbsDef_18 ℓ d).1 - Finsupp.single i 1, (derivAbsDef_18 ℓ d).2 * (derivAbsDef_18 ℓ d).1 i)

lemma deriv_eq_lem_688 {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (derivAbsDef_18 ℓ d).1 (a * ((derivAbsDef_18 ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [derivAbsDef_18]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [derivAbsDef_18, mul_assoc]

lemma abs_le_lem_334 {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (derivAbsDef_18 ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma polynomial_rings_le_lem_362 {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (derivAbsDef_18 ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [derivAbsDef_18]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((abs_le_lem_334 ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma deriv_sum_mem_of_mvpoly_poly_lem_10 {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def mvpolyPolySuppDef_46 {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (derivAbsDef_18 ℓ m.1).1 ((derivAbsDef_18 ℓ m.1).2 : ℤ))

lemma mvpoly_poly_deriv_eq_lem_38 {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (mvpolyPolySuppDef_46 γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, deriv_sum_mem_of_mvpoly_poly_lem_10, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold mvpolyPolySuppDef_46
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [deriv_eq_lem_688, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma core_arithmetic_le_lem_6780 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := combinatorics_graph_le_lem_146 (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma card_supp_le_of_mvpoly_poly_lem_30 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (IsPolyCoeffNatDegLePred6 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((core_arithmetic_le_lem_6780 hd i).trans IsPolyCoeffNatDegLePred6)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma tot_deg_le_of_mvpoly_poly_lem_56 {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (IsPolyCoeffNatDegLePred6 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (mvpolyPolySuppDef_46 γ H₀ ℓ).totalDegree ≤ g + 1 ∧ IsMvpolyPolySuppLePred22 (mvpolyPolySuppDef_46 γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold mvpolyPolySuppDef_46
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (combinatorics_graph_le_lem_146 (abs_le_lem_334 ℓ m.1)).trans ((le_totalDegree m.2).trans IsPolyCoeffNatDegLePred6)
  · refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (abs_le_lem_2406 _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (polynomial_rings_le_lem_362 ℓ fun i => (core_arithmetic_le_lem_6780 m.2 i).trans IsPolyCoeffNatDegLePred6).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6 hT)

def mvpolyPolyDef_542 {σ : Type} [DecidableEq σ] (S : MatrixLinearStateNs σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : MatrixLinearStateNs σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma polynomial_rings_prop_of_mvpoly_poly_lem_202 {σ F : Type} [Field F] [DecidableEq σ] (S : MatrixLinearStateNs σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : IsMvpolyPolyPropPred238 S.U S.H c) :
    IsMvpolyPolyPropPred238 (mvpolyPolyDef_542 S M j P).U (mvpolyPolyDef_542 S M j P).H (Sum.elim c b : (mvpolyPolyDef_542 S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => core_arithmetic_eq_lem_15176 _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [mvpolyPolyDef_542, pderiv_rename Sum.inl_injective, aeval_rename, core_arithmetic_eq_lem_15176 _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact core_arithmetic_eq_lem_15176 _ (hr m)

end PolynomialRingsNs2056

open PolynomialRingsNs2056 in
theorem card_le_lem_702 : PolynomialRingsNs2056 := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS h_le_hyp_8720 r ⟨H₀, h_step_hyp_334, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, witt_subspace_eq_zero_lem_174⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ h_le_hyp_8720.2
    (by simpa [MvPolynomial.map_id] using h_step_hyp_334) witt_subspace_eq_zero_lem_174
  have h_le_hyp_6106 : ℓ.length ≤ g := hℓ.trans IsPolyCoeffNatDegLePred6
  obtain ⟨h_step_hyp_19510, h_nat_deg_hyp_20⟩ := tot_deg_le_of_mvpoly_poly_lem_56 (γ := S.γ) ℓ IsPolyCoeffNatDegLePred6 hT h_le_hyp_6106
  have h_le_hyp_724 := hG.1
  have h₀ : g ≤ G^[2] g := h_le_hyp_724.core_arithmetic_le_lem_262 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (h_le_hyp_724.core_arithmetic_le_lem_2840 g)
  have hs : g + 1 ≤ G^[3] g := h_le_hyp_724.log_le_lem_14 h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := h_le_hyp_724.artin_galois_le_of_nat_deg_lem hs (h_le_hyp_724.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (h_le_hyp_724.tensor_liouville_le_lem_8 hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (h_le_hyp_724.log_le_lem_14 (h_le_hyp_724.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : Bounded2 (G' g) (mvpolyPolySuppDef_46 S.γ H₀ ℓ) :=
    ⟨h_step_hyp_19510.trans hd, h_nat_deg_hyp_20.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨mvpolyPolyDef_542 S H₀.support j (mvpolyPolySuppDef_46 S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6 hT)) hc
  · intro k
    cases k with
    | inl k => exact witt_subspace_prop_of_mvpoly_poly_lem_190 hg (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inl_injective (hS.2.1 k))
    | inr m => exact mvpoly_poly_le_lem_90 _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [mvpolyPolyDef_542] using hQ
    · simpa [mvpolyPolyDef_542, Function.update_of_ne hi] using
        witt_subspace_prop_of_mvpoly_poly_lem_190 hg (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_202 S H₀.support j _ c _ h_le_hyp_8720.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((mvpolyPolyDef_542 S H₀.support j (mvpolyPolySuppDef_46 S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [mvpolyPolyDef_542] using mvpoly_poly_deriv_eq_lem_38 H₀ ℓ c
      · simp only [mvpolyPolyDef_542, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (h_eq_hyp_7622 m.1)

end Arithmetic2.Variants.PolynomialRingsNs966.Core
