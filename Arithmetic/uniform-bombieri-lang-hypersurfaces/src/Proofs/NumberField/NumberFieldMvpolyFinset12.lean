module

public import Proofs.NumberField.NumberFieldMvpolyCard9
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Core
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs6131

def mvpolyCoeffSumDef_22 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_sum_eq_of_mvpoly_lem_5 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma le_of_mvpoly_lem_175 {τ : Type} (P Q : MvPolynomial τ ℤ) : mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 (P + Q) support_add, coeff_sum_eq_of_mvpoly_lem_5 P Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_5 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma sum_le_of_mvpoly_finset_lem_10 {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_22 (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175 s f

lemma aux_le_lem_10512 {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : mvpolyCoeffSumDef_22 (monomial s a) ≤ a.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma aux_sym_6714 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma aux_sym_10023 {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma mvpoly_lem_83 {τ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma sum_le_lem_25 {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def finsuppListDef_3 {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((finsuppListDef_3 ℓ d).1 - Finsupp.single i 1, (finsuppListDef_3 ℓ d).2 * (finsuppListDef_3 ℓ d).1 i)

lemma mvpoly_eq_of_list_lem_6 {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (finsuppListDef_3 ℓ d).1 (a * ((finsuppListDef_3 ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [finsuppListDef_3]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [finsuppListDef_3, mul_assoc]

lemma le_of_list_lem {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (finsuppListDef_3 ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma le_of_list_lem_4 {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (finsuppListDef_3 ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [finsuppListDef_3]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((le_of_list_lem ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma mvpoly_sum_eq_of_finset_lem {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def mvpolyFinsetListDef {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (finsuppListDef_3 ℓ m.1).1 ((finsuppListDef_3 ℓ m.1).2 : ℤ))

lemma mvpoly_coeff_of_finset_lem {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (mvpolyFinsetListDef γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, mvpoly_sum_eq_of_finset_lem, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold mvpolyFinsetListDef
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mvpoly_eq_of_list_lem_6, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma aux_lem_33159 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := sum_le_lem_25 (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma aux_le_lem_8643 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (aux_sym_8921 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((aux_lem_33159 hd i).trans aux_sym_8921)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma mvpoly_le_of_finset_card_lem {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (aux_sym_8921 : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (mvpolyFinsetListDef γ H₀ ℓ).totalDegree ≤ g + 1 ∧ mvpolyCoeffSumDef_22 (mvpolyFinsetListDef γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold mvpolyFinsetListDef
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (sum_le_lem_25 (le_of_list_lem ℓ m.1)).trans ((le_totalDegree m.2).trans aux_sym_8921)
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (aux_le_lem_10512 _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (le_of_list_lem_4 ℓ fun i => (aux_lem_33159 m.2 i).trans aux_sym_8921).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (aux_le_lem_8643 aux_sym_8921 hT)

def mvpolyFinsetDef_7 {σ : Type} [DecidableEq σ] (S : AuxNs343 σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : AuxNs343 σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma of_mvpoly_lem_69 {σ F : Type} [Field F] [DecidableEq σ] (S : AuxNs343 σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : mvpolyFinsetAevalDef_14 S.U S.H c) :
    mvpolyFinsetAevalDef_14 (mvpolyFinsetDef_7 S M j P).U (mvpolyFinsetDef_7 S M j P).H (Sum.elim c b : (mvpolyFinsetDef_7 S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => aux_sym_6589 _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [mvpolyFinsetDef_7, pderiv_rename Sum.inl_injective, aeval_rename, aux_sym_6589 _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact aux_sym_6589 _ (hr m)

end AuxNs6131

open AuxNs6131 in
theorem aux_lem_19400 : AuxNs6131 := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS h_step_31185 r ⟨H₀, h_step_265, aux_sym_8921, h_step_43670, aux_sym_6647⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ h_step_31185.2
    (by simpa [MvPolynomial.map_id] using h_step_265) aux_sym_6647
  have h_step_21990 : ℓ.length ≤ g := hℓ.trans aux_sym_8921
  obtain ⟨h_step_17269, h_step_22423⟩ := mvpoly_le_of_finset_card_lem (γ := S.γ) ℓ aux_sym_8921 hT h_step_21990
  have h_step_2695 := hG.1
  have h₀ : g ≤ G^[2] g := h_step_2695.aux_sym_582 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (h_step_2695.aux_le_lem_4309 g)
  have hs : g + 1 ≤ G^[3] g := h_step_2695.aux_sym_266 h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := h_step_2695.aux_sym_32 hs (h_step_2695.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (h_step_2695.aux_sym_351 hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (h_step_2695.aux_sym_266 (h_step_2695.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : aux_sym_388 (G' g) (mvpolyFinsetListDef S.γ H₀ ℓ) :=
    ⟨h_step_17269.trans hd, h_step_22423.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨mvpolyFinsetDef_7 S H₀.support j (mvpolyFinsetListDef S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (aux_le_lem_8643 aux_sym_8921 hT)) hc
  · intro k
    cases k with
    | inl k => exact aux_sym_6714 hg (aux_sym_10023 Sum.inl_injective (hS.2.1 k))
    | inr m => exact mvpoly_lem_83 _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [mvpolyFinsetDef_7] using hQ
    · simpa [mvpolyFinsetDef_7, Function.update_of_ne hi] using
        aux_sym_6714 hg (aux_sym_10023 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact of_mvpoly_lem_69 S H₀.support j _ c _ h_step_31185.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((mvpolyFinsetDef_7 S H₀.support j (mvpolyFinsetListDef S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [mvpolyFinsetDef_7] using mvpoly_coeff_of_finset_lem H₀ ℓ c
      · simp only [mvpolyFinsetDef_7, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (h_step_43670 m.1)

end aux_sym_5167.AuxNs105.AuxNs2938.Core
