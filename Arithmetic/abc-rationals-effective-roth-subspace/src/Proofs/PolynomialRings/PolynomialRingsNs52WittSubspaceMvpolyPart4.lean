import Proofs.PolynomialRings.PolynomialRingsNs52MatrixStruct22Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsNs1478

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hB : CombinatoricsGraphNs518) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P := (hB ι ι g g' P P).1 h hP

theorem mvpoly_poly_inj_le_lem_8 (hB : CombinatoricsGraphNs518) {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem mvpoly_poly_le_lem_90 (hB : CombinatoricsGraphNs518) {ι : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem mvpoly_poly_eq_lem_34 (hB : CombinatoricsGraphNs518) {ι : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_poly_tot_deg_eq_lem_20 (hB : CombinatoricsGraphNs518) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) :
    Bounded2 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hB : CombinatoricsGraphNs518) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem deriv_prop_of_mvpoly_poly_lem_30 (hB : CombinatoricsGraphNs518) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (i : ι) : Bounded2 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hB : CombinatoricsGraphNs518) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_card_prop_of_mvpoly_poly_lem_8 (hB : CombinatoricsGraphNs518) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem coeff_prop_of_mvpoly_poly_lem_22 (hB : CombinatoricsGraphNs518) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded2 g R)
    (a : ι →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem polynomial_rings_le_lem_624 {N g W D l' : ℕ} : g ≤ polynomialRingsDef_462 N g W D l' := by
  unfold polynomialRingsDef_462 polynomialRingsDef_74
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem polynomial_rings_le_lem_1230 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    polynomialRingsDef_462 N g W D l' := by
  unfold polynomialRingsDef_462 polynomialRingsDef_74
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c y P = aeval (Sum.elim c y) P := by
  simp [mvpolyPolyDef_56, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_554 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        mvpolyPolyDef_56 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : CombinatoricsGraphNs518) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : IsMvpolyPolyEqZeroPred32 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 G P) (h0 : mvpolyPolyDef_56 c₀ (q ∘ pt) P
        = 0) :
    mvpolyPolyDef_56 c (v ∘ pt) P = 0 := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_554]
  exact hI _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB _ hP) (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_554]; exact h0)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_350 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : CombinatoricsGraphNs518) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : IsMvpolyPolyEqZeroPred32 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 B P) (h_le_hyp_7698 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = mvpolyPolyDef_56 c₀ (q ∘ pt) P) : mvpolyPolyDef_56 c (v ∘ pt) P = v p := by
  have hb : Bounded2 (B + 1) (rename (Sum.map id pt) P) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) hP)
  have hX : Bounded2 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    mvpoly_poly_tot_deg_eq_lem_20 hB (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) (mvpoly_poly_inj_le_lem_8 hB _))
  have h := hI _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB h_le_hyp_7698 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 hB hb hX)) (by
    rw [map_add, map_neg, polynomial_rings_eq_of_mvpoly_poly_lem_554, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, polynomial_rings_eq_of_mvpoly_poly_lem_554, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem abelian_heights_eq_of_mvpoly_poly_lem_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add p q hp hq => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_eq_of_mvpoly_poly_lem_12 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (MatrixLinearNs1236.PolynomialRingsNs14.subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)).coeff m) := by
  rw [abelian_heights_eq_of_mvpoly_poly_lem_2, coeff_map]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = mvpolyPolyDef_56 c y P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
  induction P using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add p q hp hq => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) =
        MatrixLinearNs1236.PolynomialRingsNs14.subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add p q hp hq => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem matrix_det_eq_of_mvpoly_poly_lem_18 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) =
      mvpolyPolyDef_56 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) =
      MatrixLinearNs1236.PolynomialRingsNs14.subst c (Matrix.of
          fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDetDerivDef, show MatrixLinearNs1236.PolynomialRingsNs14.subst c (Matrix.of
        fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
        MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact deriv_eq_of_mvpoly_poly_lem_6 c (Sum.inr j) (ρ i)
  rw [h, polynomial_rings_eq_of_mvpoly_poly_lem_1238]

theorem matrix_det_mem_of_mvpoly_poly_lem_2 {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    mvpolyPolyDef_56 c y (Matrix.of
        fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
      (R i)).det = (Matrix.of
          fun i j => if i ∈ E then (if i = j then 1 else 0) else mvpolyPolyDef_56 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem polynomial_rings_exists_of_matrix_lem {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : PolynomialRingsNs116 σ r}
    {𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ}
    {nm : Ξ → Φ}
    (h : MatrixStruct22 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg WittSubspaceNs788.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end PolynomialRingsNs1478

open PolynomialRingsNs1478 in
theorem polynomial_rings_eq_lem_3956 : PolynomialRingsNs1478 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI core_arithmetic_eq_lem_15176 hT z
  classical
  choose pt matrix_linear_exists_lem_288 using polynomial_rings_exists_of_matrix_lem h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg WittSubspaceNs788.x h.names) l
    rw [matrix_linear_exists_lem_288 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [matrix_linear_exists_lem_288 l]
    rfl
  have hG : g ≤ polynomialRingsDef_462 (card σ + r) g W D l' := polynomial_rings_le_lem_624
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact core_arithmetic_eq_lem_15176 _
  · rw [hz]
    exact transfer hB hI pt _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_eq_of_mvpoly_poly_lem_12 𝓛.c (𝓛.ρ i) m
    have e₁ := coeff_eq_of_mvpoly_poly_lem_12 c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff
        m) = 0 := by
      rw [← e₀]
      by_contra coeff_ne_zero_of_val_lem
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 coeff_ne_zero_of_val_lem)) (h.degree i))
    have hQ := coeff_prop_of_mvpoly_poly_lem_22 hB _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (witt_subspace_prop_of_mvpoly_poly_lem_190 hB hG (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have matrix_eq_zero_lem_168 := det_card_prop_of_mvpoly_poly_lem_8 hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => deriv_prop_of_mvpoly_poly_lem_30 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at matrix_eq_zero_lem_168
    rw [matrix_det_eq_of_mvpoly_poly_lem_18, hz, polynomial_rings_eq_of_mvpoly_poly_lem_350 hB hI pt _ matrix_eq_zero_lem_168 (polynomial_rings_le_lem_1230 (by omega)) p
      (by rw [← hx, ← matrix_det_eq_of_mvpoly_poly_lem_18, ← coe_aeval_eq_eval]; exact hp)]
    exact core_arithmetic_eq_lem_15176 _
  · have h0 : eval (x ∘ Sum.inl) (MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1238, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := det_card_prop_of_mvpoly_poly_lem_8 hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact mvpoly_poly_eq_lem_34 hB _
        · exact mvpoly_poly_le_lem_90 hB _
        · exact deriv_prop_of_mvpoly_poly_lem_30 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := polynomial_rings_eq_of_mvpoly_poly_lem_350 hB hI (pt ∘ Sum.inl) _ hE (polynomial_rings_le_lem_1230 (by omega)) p
      (by rw [matrix_det_mem_of_mvpoly_poly_lem_2]; exact hp)
    rw [hz, ← matrix_det_mem_of_mvpoly_poly_lem_2]
    exact (congrArg IsUnit e).mpr (core_arithmetic_eq_lem_15176 (nm p))

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
