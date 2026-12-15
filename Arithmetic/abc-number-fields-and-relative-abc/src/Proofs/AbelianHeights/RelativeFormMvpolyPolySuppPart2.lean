import Proofs.WittSubspace.RelativeFormDefsOrderPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Fintype (card)

private def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    mvpolyPolySuppDef_64 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (P + Q) ≤
    mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) _ support_add, coeff_sum_mem_of_mvpoly_poly_lem_74 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_74 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_poly_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_64]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_eq_zero_lem_20 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpolyPolySuppDef_64]
  · simp [mvpolyPolySuppDef_64, support_monomial, hc]

private theorem abelian_heights_le_of_mvpoly_poly_lem_26 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (rename e P) ≤ mvpolyPolySuppDef_64 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_20]

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    mvpolyPolySuppDef_64 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_64 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans ?_
  rw [mvpolyPolySuppDef_64, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, mvpoly_poly_supp_eq_zero_lem_20, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : Bounded2 b P) :
    Bounded2 b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (abelian_heights_le_of_mvpoly_poly_lem_26 e P).trans h.2⟩

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_26 {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      Bounded2 (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans h1, (deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans (h2.trans ?_),
      (deriv_tot_deg_le_of_mvpoly_poly_lem_42 _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring

private def combinatoricsGraphDef_18 {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def mvpolyPolyDef_1126 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (combinatoricsGraphDef_18 E) 1)

private theorem coeff_eq_of_mvpoly_poly_lem_352 {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (combinatoricsGraphDef_18 E) (P.coeff (combinatoricsGraphDef_18 E)) = P := by
  classical
  have hinj : Function.Injective (combinatoricsGraphDef_18 (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [combinatoricsGraphDef_18] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [combinatoricsGraphDef_18]⟩
  · simp [notMem_support_iff.1 hd]

private theorem coeff_eq_of_mvpoly_poly_lem_160 {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (combinatoricsGraphDef_18 E)) (mvpolyPolyDef_1126 γ e g) = rename e P := by
  conv_rhs => rw [← coeff_eq_of_mvpoly_poly_lem_352 P hP]
  simp only [subst, mvpolyPolyDef_1126, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem tot_deg_le_lem_102 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (mvpolyPolyDef_1126 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (combinatoricsGraphDef_18 E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [combinatoricsGraphDef_18] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem abelian_heights_prop_lem_444 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    Bounded2 ((g + 1) ^ s + (s * g + 1)) (mvpolyPolyDef_1126 γ e g) := by
  refine ⟨(tot_deg_le_lem_102 e).trans (Nat.le_add_left _ _), ?_⟩
  have h : mvpolyPolySuppDef_64 (mvpolyPolyDef_1126 γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ h_step_hyp_63400 : Fin s → Fin (g + 1), 1 :=
          (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, mvpoly_poly_supp_eq_zero_lem_20]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))

private theorem deriv_eq_of_mvpoly_poly_lem_220 {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem deriv_eq_of_mvpoly_poly_lem_158 {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [deriv_eq_of_mvpoly_poly_lem_220, ih]

private theorem deriv_eq_of_mvpoly_poly_lem_144 {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]

private theorem abelian_heights_eq_of_mvpoly_poly_lem_54 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem abelian_heights_le_lem_248 {g s d : ℕ} (hs : 1 ≤ s) (artin_galois_eq_lem_3870 : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left matrix_linear_eq_zero_lem_508 s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ polynomial_rings_eq_of_mvpoly_poly_lem_560)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ matrix_linear_eq_zero_lem_508
  constructor <;> omega

private theorem log_height_le_lem_74 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem abelian_heights_eq_lem_1068 : IsWittSubspaceEqPred1272 := by
  intro cut k _ _ d g 𝓛 c a h hS h_step_hyp_25732 core_arithmetic_eq_lem_21646
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_39580, h_step_hyp_24646⟩ := core_arithmetic_eq_lem_21646
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have h_inj_hyp_74 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_eq_hyp_4572⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) h_step_hyp_25732
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_ne_zero_hyp_280 (rename_injective _ h_inj_hyp_74 (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at h_step_hyp_24646; exact h_step_hyp_24646)
  obtain ⟨j₀, -, prop_fld_236⟩ := Finset.mem_map.1 j.2
  rw [← prop_fld_236] at h_eq_hyp_4572
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_tot_deg_hyp_2)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have artin_galois_eq_lem_3870 : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨h_eq_zero_hyp_76, h_step_hyp_37510⟩ := abelian_heights_le_lem_248 (g := g) hs1 artin_galois_eq_lem_3870
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have h_inj_hyp_66 : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have coeff_ne_zero_of_val_lem : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (combinatoricsGraphDef_18 E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (mvpolyPolyDef_1126 𝓛.γ 𝓛.e g)
  let h_step_hyp_10992 : V.WittSubspaceNs66.PolynomialRingsNs116 (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp h_inj_hyp_66⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have mvpoly_poly_coeff_eq_lem_106 : Finset.univ.map h_step_hyp_10992.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => coeff_ne_zero_of_val_lem m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (h_step_hyp_10992.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, deriv_eq_of_mvpoly_poly_lem_158, coeff_eq_of_mvpoly_poly_lem_160 c 𝓛.e H h_tot_deg_hyp_2,
        deriv_eq_of_mvpoly_poly_lem_144 Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, abelian_heights_eq_of_mvpoly_poly_lem_54]
  have h_step_hyp_29918 : IsMvpolyPolyPropPred234 h_step_hyp_10992 c' a := by
    show IsMvpolyPolyPropPred238 (Finset.univ.map h_step_hyp_10992.e) (fun i => subst c' (h_step_hyp_10992.R i)) a
    rw [mvpoly_poly_coeff_eq_lem_106, hR]
    exact h_eq_hyp_4572
  have h0 : 0 ≤ h := (log_height_le_lem_74 _).trans (h_step_hyp_39580 0)
  refine ⟨h_step_hyp_10992, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, h_step_hyp_29918, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans h_eq_zero_hyp_76
  · show Bounded2 _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (deriv_tot_deg_le_of_mvpoly_poly_lem_26 (abelian_heights_prop_lem_444 (γ := 𝓛.γ) (g := g) 𝓛.e)
        (tot_deg_le_lem_102 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans h_eq_zero_hyp_76)
          (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [height_2, height_2, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (combinatoricsGraphDef_18 E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => h_step_hyp_39580 _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) artin_galois_eq_lem_3870) h0
    linarith

end Arithmetic2.RelativeForm
