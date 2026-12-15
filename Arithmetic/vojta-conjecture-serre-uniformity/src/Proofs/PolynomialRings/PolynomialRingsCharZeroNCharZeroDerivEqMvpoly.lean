module
public import Proofs.WittSubspace.EffectiveFormCardLePred42

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsCharZeroNs
open MvPolynomial

section PolynomialRingsCharZeroNs
variable {σ R : Type} [CommRing R]

theorem deriv_eq_of_mvpoly_poly_lem_108 (i j : σ) (P : MvPolynomial σ R) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m]
    ring

def mvpolyPolyDerivDef_20 (ℓ : List σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ℓ.foldr (fun i Q => pderiv i Q) P

@[simp] theorem mvpoly_poly_deriv_eq_lem_148 (P : MvPolynomial σ R) : mvpolyPolyDerivDef_20 [] P = P := rfl

@[simp] theorem deriv_eq_of_mvpoly_poly_lem_148 (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    mvpolyPolyDerivDef_20 (i :: ℓ) P = pderiv i (mvpolyPolyDerivDef_20 ℓ P) := rfl

theorem deriv_eq_of_mvpoly_poly_lem_84 (ℓ : List σ) (i : σ) (P : MvPolynomial σ R) :
    mvpolyPolyDerivDef_20 (ℓ ++ [i]) P = mvpolyPolyDerivDef_20 ℓ (pderiv i P) := by
  simp [mvpolyPolyDerivDef_20, List.foldr_append]

theorem mvpoly_poly_deriv_eq_zero_lem_44 (ℓ : List σ) : mvpolyPolyDerivDef_20 ℓ (0 : MvPolynomial σ R) = 0 := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [deriv_eq_of_mvpoly_poly_lem_148, ih, map_zero]

theorem deriv_eq_of_mvpoly_poly_lem_114 (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    pderiv i (mvpolyPolyDerivDef_20 ℓ P) = mvpolyPolyDerivDef_20 ℓ (pderiv i P) := by
  induction ℓ with
  | nil => rfl
  | cons j ℓ ih => rw [deriv_eq_of_mvpoly_poly_lem_148, deriv_eq_of_mvpoly_poly_lem_148, deriv_eq_of_mvpoly_poly_lem_108, ih]

theorem supp_le_lem_6 (m : σ →₀ ℕ) (s : σ) : m s ≤ m.sum fun _ e => e := by
  classical
  by_cases hs : s ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact Nat.zero_le _

theorem polynomial_rings_eq_lem_5724 (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_ne_zero_of_mvpoly_poly_lem_4 {i : σ} {P : MvPolynomial σ R}
    {n : σ →₀ ℕ} (hn : n ∈ (pderiv i P).support) : P.coeff (n + Finsupp.single i 1) ≠ 0 := by
  intro h0
  rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
  exact hn rfl

theorem deriv_tot_deg_lt_of_mvpoly_poly_lem_2 {i : σ} {P : MvPolynomial σ R} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro n hn
    have := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mvpoly_poly_lem_4 hn))
    rwa [polynomial_rings_eq_lem_5724] at this
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have h1 := key n hn
  have : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun m hm => Nat.le_sub_one_of_lt (key m hm)
  omega

theorem tot_deg_eq_zero_of_mvpoly_poly_lem (ℓ : List σ) (P : MvPolynomial σ R) :
    mvpolyPolyDerivDef_20 ℓ P = 0 ∨ (mvpolyPolyDerivDef_20 ℓ P).totalDegree + ℓ.length ≤ P.totalDegree := by
  induction ℓ with
  | nil => exact Or.inr (by simp)
  | cons i ℓ ih =>
    rw [deriv_eq_of_mvpoly_poly_lem_148, List.length_cons]
    by_cases h : pderiv i (mvpolyPolyDerivDef_20 ℓ P) = 0
    · exact Or.inl h
    · rcases ih with h0 | ih
      · rw [h0, map_zero] at h
        exact absurd rfl h
      · have := deriv_tot_deg_lt_of_mvpoly_poly_lem_2 h
        exact Or.inr (by omega)

theorem tot_deg_le_of_mvpoly_poly_lem_120 {ℓ : List σ} {P : MvPolynomial σ R}
    (h : mvpolyPolyDerivDef_20 ℓ P ≠ 0) : ℓ.length ≤ P.totalDegree := by
  have := (tot_deg_eq_zero_of_mvpoly_poly_lem ℓ P).resolve_left h
  omega

theorem tot_deg_le_of_mvpoly_poly_lem_270 (ℓ : List σ) (P : MvPolynomial σ R) :
    (mvpolyPolyDerivDef_20 ℓ P).totalDegree ≤ P.totalDegree := by
  rcases tot_deg_eq_zero_of_mvpoly_poly_lem ℓ P with h | h
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · omega

theorem deriv_eq_zero_of_mvpoly_poly_lem_60 {τ : Type} {f : σ → τ} {k : τ} (hk : ∀ s, f s ≠ k)
    (P : MvPolynomial σ R) : pderiv k (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hk s hs

theorem deriv_ne_zero_of_mvpoly_poly_lem_22 {γ : Type} {P : MvPolynomial (γ ⊕ σ) R} (hP : P ≠ 0) :
    ∃ ℓ : List σ, mvpolyPolyDerivDef_20 (ℓ.map Sum.inr) P ≠ 0 ∧
      ∀ s, pderiv (Sum.inr s) (mvpolyPolyDerivDef_20 (ℓ.map Sum.inr) P) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ s, pderiv (Sum.inr s) P ≠ 0
  · obtain ⟨s, hs⟩ := hd
    obtain ⟨ℓ, h1, h2⟩ := ih _ (hn ▸ deriv_tot_deg_lt_of_mvpoly_poly_lem_2 hs) hs rfl
    refine ⟨ℓ ++ [s], ?_, ?_⟩ <;>
      simpa only [List.map_append, List.map_cons, List.map_nil, deriv_eq_of_mvpoly_poly_lem_84]
  · simp only [not_exists, not_not] at hd
    exact ⟨[], hP, hd⟩

end PolynomialRingsCharZeroNs

section CharZero
variable {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem deriv_ne_zero_of_mvpoly_poly_lem_12 {i : σ} {P : MvPolynomial σ R} (h : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).1 h
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  intro h0
  have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by simp [h0]
  rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hmi)] at h2
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact mem_support_iff.1 hm h1
  · exact Nat.cast_add_one_ne_zero _ h1

theorem polynomial_rings_exists_of_mvpoly_poly_lem_76 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    ∃ (ℓ : List σ) (a : R), a ≠ 0 ∧ mvpolyPolyDerivDef_20 ℓ P = C a := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ i, pderiv i P ≠ 0
  · obtain ⟨i, hi⟩ := hd
    obtain ⟨ℓ, a, ha, hℓ⟩ := ih _ (hn ▸ deriv_tot_deg_lt_of_mvpoly_poly_lem_2 hi) hi rfl
    exact ⟨ℓ ++ [i], a, ha, by rw [deriv_eq_of_mvpoly_poly_lem_84, hℓ]⟩
  · simp only [not_exists, not_not] at hd
    have h0 : P.totalDegree = 0 := (totalDegree_eq_zero_iff (p := P)).2 fun m hm x => by
      by_contra hx
      exact deriv_ne_zero_of_mvpoly_poly_lem_12
        ((mem_vars_iff_mem_support x).2 ⟨m, hm, Finsupp.mem_support_iff.2 hx⟩) (hd x)
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    refine ⟨[], P.coeff 0, fun h1 => hP ?_, h0⟩
    rw [h0, h1, map_zero]

end CharZero

section ConvexMeasureNs2232
variable {σ : Type}

def mvpolyPolySuppDef_64 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem tot_deg_iff_of_mvpoly_poly_lem_2 {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded2 g P ↔ P.totalDegree ≤ g ∧ mvpolyPolySuppDef_64 P ≤ 2 ^ g := Iff.rfl

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_42 (i : σ) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_64 P := by
  classical
  have hc := fun n (hn : n ∈ (pderiv i P).support) => coeff_ne_zero_of_mvpoly_poly_lem_4 hn
  calc mvpolyPolySuppDef_64 (pderiv i P)
      ≤ ∑ n ∈ (pderiv i P).support, P.totalDegree * (P.coeff (n + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : ((n i : ℤ) + 1).natAbs = n i + 1 := by omega
        have h2 := le_totalDegree (mem_support_iff.2 (hc n hn))
        have h3 := supp_le_lem_6 n i
        rw [polynomial_rings_eq_lem_5724] at h2
        omega
    _ = P.totalDegree * ∑ n ∈ (pderiv i P).support, (P.coeff (n + Finsupp.single i 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ P.totalDegree * mvpolyPolySuppDef_64 P := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs)
          (g := fun n => n + Finsupp.single i 1) fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        exact mem_support_iff.2 (hc n hn)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1002 {g d : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hd : P.totalDegree ≤ d) (ℓ : List σ) : Bounded2 (g + d * ℓ.length) (mvpolyPolyDerivDef_20 ℓ P) := by
  have key : mvpolyPolySuppDef_64 (mvpolyPolyDerivDef_20 ℓ P) ≤ d ^ ℓ.length * mvpolyPolySuppDef_64 P := by
    induction ℓ with
    | nil => simp
    | cons i ℓ ih =>
      calc mvpolyPolySuppDef_64 (mvpolyPolyDerivDef_20 (i :: ℓ) P)
          ≤ (mvpolyPolyDerivDef_20 ℓ P).totalDegree * mvpolyPolySuppDef_64 (mvpolyPolyDerivDef_20 ℓ P) := deriv_tot_deg_le_of_mvpoly_poly_lem_42 _ _
        _ ≤ d * (d ^ ℓ.length * mvpolyPolySuppDef_64 P) :=
          Nat.mul_le_mul ((tot_deg_le_of_mvpoly_poly_lem_270 ℓ P).trans hd) ih
        _ = d ^ (i :: ℓ).length * mvpolyPolySuppDef_64 P := by rw [List.length_cons, pow_succ]; ring
  refine ⟨(tot_deg_le_of_mvpoly_poly_lem_270 ℓ P).trans (hP.1.trans (Nat.le_add_right _ _)), ?_⟩
  calc mvpolyPolySuppDef_64 (mvpolyPolyDerivDef_20 ℓ P) ≤ d ^ ℓ.length * 2 ^ g := key.trans (Nat.mul_le_mul_left _ hP.2)
    _ ≤ (2 ^ d) ^ ℓ.length * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (g + d * ℓ.length) := by rw [← pow_mul, ← pow_add, add_comm]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_58 {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (rename f P) = mvpolyPolySuppDef_64 P := by
  classical
  unfold mvpolyPolySuppDef_64
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simp only [coeff_rename_mapDomain f hf]

theorem tot_deg_eq_of_mvpoly_poly_lem_48 {τ : Type} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f P) (Finset.sup_le fun m hm => ?_)
  have hm' : Finsupp.mapDomain f m ∈ (rename f P).support := by
    rw [support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have h := le_totalDegree hm'
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h

theorem polynomial_rings_iff_of_mvpoly_poly_lem_74 {τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} : Bounded2 g (rename f P) ↔ Bounded2 g P := by
  rw [tot_deg_iff_of_mvpoly_poly_lem_2, tot_deg_iff_of_mvpoly_poly_lem_2, polynomial_rings_eq_of_mvpoly_poly_lem_58 hf, tot_deg_eq_of_mvpoly_poly_lem_48 hf]

theorem abelian_heights_le_of_mvpoly_poly_lem_14 (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  unfold mvpolyPolySuppDef_64
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero]]

theorem sum_le_of_mvpoly_poly_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) :=
  Finset.le_sum_of_subadditive mvpolyPolySuppDef_64 (by simp [mvpolyPolySuppDef_64]) abelian_heights_le_of_mvpoly_poly_lem_14 s f

theorem mvpoly_poly_deriv_eq_lem_234 (m : σ →₀ ℕ) : mvpolyPolySuppDef_64 (monomial m (1 : ℤ)) = 1 := by
  classical
  simp [mvpolyPolySuppDef_64, support_monomial, coeff_monomial]

end ConvexMeasureNs2232

section Evaluation
variable {γ σ F : Type} [Field F]

theorem mvpoly_poly_deriv_eq_lem_226 (c : γ → F) (s : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) P) =
      pderiv s (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

theorem mvpoly_poly_eq_lem_520 (c : γ → F) (ℓ : List σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (mvpolyPolyDerivDef_20 (ℓ.map Sum.inr) P) =
      mvpolyPolyDerivDef_20 ℓ (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  induction ℓ with
  | nil => rfl
  | cons s ℓ ih => rw [List.map_cons, deriv_eq_of_mvpoly_poly_lem_148, mvpoly_poly_deriv_eq_lem_226, ih, deriv_eq_of_mvpoly_poly_lem_148]

theorem mvpoly_poly_eq_lem_1934 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q h =>
    rw [map_mul, map_mul, h, map_mul, aeval_X, aeval_X]
    cases q <;> simp

end Evaluation

theorem deriv_exists_of_mvpoly_poly_lem_14 {ι R F : Type} [CommRing R] [Field F] [Algebra R F] {T : Finset ι}
    {P : MvPolynomial ι R} {x : ι → F} (hT : ∀ l ∉ T, pderiv l P = 0) (h0 : aeval x P = 0)
    {ℓ : List ι} (hℓ : aeval x (mvpolyPolyDerivDef_20 ℓ P) ≠ 0) :
    ∃ (val_fld_2370 : List ι) (j : ι), j ∈ T ∧ (∀ l ∉ T, pderiv l (mvpolyPolyDerivDef_20 val_fld_2370 P) = 0) ∧
      aeval x (mvpolyPolyDerivDef_20 val_fld_2370 P) = 0 ∧ aeval x (pderiv j (mvpolyPolyDerivDef_20 val_fld_2370 P)) ≠ 0 := by
  induction ℓ with
  | nil => exact absurd h0 hℓ
  | cons a ℓ ih =>
    have hT' : ∀ l ∉ T, pderiv l (mvpolyPolyDerivDef_20 ℓ P) = 0 := fun l hl => by
      rw [deriv_eq_of_mvpoly_poly_lem_114, hT l hl, mvpoly_poly_deriv_eq_zero_lem_44]
    by_cases h : aeval x (mvpolyPolyDerivDef_20 ℓ P) = 0
    · refine ⟨ℓ, a, ?_, hT', h, hℓ⟩
      by_contra ha
      rw [deriv_eq_of_mvpoly_poly_lem_148, hT' a ha, map_zero] at hℓ
      exact hℓ rfl
    · exact ih h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_382 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F] {T : Finset ι} {ρ : ι → MvPolynomial ι R} {x : ι → F} (h : IsMvpolyPolyPropPred238 T ρ x)
    {j : ι} (hj : j ∈ T) {Q : MvPolynomial ι R} (hT : ∀ l ∉ T, pderiv l Q = 0)
    (h0 : aeval x Q = 0) (h1 : aeval x (pderiv j Q) ≠ 0) :
    IsMvpolyPolyPropPred238 (T.erase j) (Function.update ρ j Q) x := by
  refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 hsum => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rwa [Function.update_self]
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_mem_hyp_4128 => hi (Finset.mem_erase.2 ⟨hij, h_mem_hyp_4128⟩)
  have h_eq_zero_hyp_56 : v j = 0 := by
    have := hsum j (Finset.notMem_erase j T)
    rw [Function.update_self, Finset.sum_eq_single j] at this
    · exact (mul_eq_zero.1 this).resolve_right h1
    · intro l _ hl
      by_cases h_norm_hyp_30 : l ∈ T
      · rw [core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hl, h_norm_hyp_30⟩), zero_mul]
      · rw [hT l h_norm_hyp_30, map_zero, mul_zero]
    · exact fun hj' => absurd (Finset.mem_univ j) hj'
  refine h.2 v (fun l hl => ?_) fun i hi => ?_
  · by_cases hl' : l = j
    · rw [hl', h_eq_zero_hyp_56]
    · exact core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hl', hl⟩)
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    have := hsum i fun hi' => hi (Finset.mem_of_mem_erase hi')
    rwa [Function.update_of_ne hij] at this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_872 {γ κ F : Type} [Fintype γ] [Fintype κ] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : IsMvpolyPolyPropPred238 U H c) (d : κ → F) :
    IsMvpolyPolyPropPred238 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) fun _ => 0)
      (Sum.elim c d) := by
  classical
  have h_step_hyp_868 : ∀ v : γ ⊕ κ → F, (∀ l ∈ U.disjSum Finset.univ, v l = 0) → ∀ k, v (Sum.inr k) = 0 :=
    fun v core_arithmetic_eq_lem_15176 k => core_arithmetic_eq_lem_15176 _ (Finset.inr_mem_disjSum.2 (Finset.mem_univ k))
  refine ⟨?_, fun v core_arithmetic_eq_lem_15176 hsum => ?_⟩
  · rintro (j | k) hj
    · simp only [Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h.1 j fun hj' => hj (Finset.inl_mem_disjSum.2 hj')
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ k)) hj
  have hw : (fun j => v (Sum.inl j)) = 0 := by
    refine h.2 _ (fun l hl => core_arithmetic_eq_lem_15176 _ (Finset.inl_mem_disjSum.2 hl)) fun i hi => ?_
    have := hsum (Sum.inl i) fun hi' => hi (Finset.inl_mem_disjSum.1 hi')
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, pderiv_rename Sum.inl_injective,
      aeval_rename, Sum.elim_comp_inl, h_step_hyp_868 v core_arithmetic_eq_lem_15176, zero_mul, Finset.sum_const_zero,
      add_zero] using this
  funext l
  rcases l with l | k
  · exact congrFun hw l
  · exact h_step_hyp_868 v core_arithmetic_eq_lem_15176 k


end Arithmetic2.V.EffectiveForm.PolynomialRingsCharZeroNs
