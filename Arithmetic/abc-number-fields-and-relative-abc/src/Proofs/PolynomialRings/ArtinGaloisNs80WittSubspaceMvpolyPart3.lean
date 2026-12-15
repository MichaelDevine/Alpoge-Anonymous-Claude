import Proofs.MatrixLinear.ArtinGaloisNs80MatrixLinearNs1008

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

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
    abelianHeightsDef_36 c y P = aeval (Sum.elim c y) P := by
  simp [abelianHeightsDef_36, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_554 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        abelianHeightsDef_36 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : CombinatoricsGraphNs518) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : IsMvpolyPolyEqZeroPred32 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 G P) (h0 : abelianHeightsDef_36 c₀ (q ∘ pt) P = 0) :
    abelianHeightsDef_36 c (v ∘ pt) P = 0 := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_554]
  exact hI _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB _ hP) (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_554]; exact h0)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_350 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : CombinatoricsGraphNs518) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : IsMvpolyPolyEqZeroPred32 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 B P) (h_le_hyp_7698 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = abelianHeightsDef_36 c₀ (q ∘ pt) P) : abelianHeightsDef_36 c (v ∘ pt) P = v p := by
  have hb : Bounded2 (B + 1) (rename (Sum.map id pt) P) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) hP)
  have hX : Bounded2 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    mvpoly_poly_tot_deg_eq_lem_20 hB (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) (mvpoly_poly_inj_le_lem_8 hB _))
  have h := hI _ (witt_subspace_prop_of_mvpoly_poly_lem_190 hB h_le_hyp_7698 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 hB hb hX)) (by
    rw [map_add, map_neg, polynomial_rings_eq_of_mvpoly_poly_lem_554, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, polynomial_rings_eq_of_mvpoly_poly_lem_554, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem abelian_heights_eq_of_mvpoly_poly_lem_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_eq_of_mvpoly_poly_lem_12 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [abelian_heights_eq_of_mvpoly_poly_lem_2, coeff_map]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = abelianHeightsDef_36 c y P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem matrix_det_eq_of_mvpoly_poly_lem_18 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDetDerivDef fun i => subst c (ρ i)) =
      abelianHeightsDef_36 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDetDerivDef fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDetDerivDef, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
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
    abelianHeightsDef_36 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else abelianHeightsDef_36 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem polynomial_rings_exists_of_matrix_lem {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : PolynomialRingsNs116 σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : MatrixStruct22 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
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
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI core_arithmetic_eq_lem_15176 hT z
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
    have e₀ := coeff_eq_of_mvpoly_poly_lem_12 c₀ (𝓛.ρ i) m
    have e₁ := coeff_eq_of_mvpoly_poly_lem_12 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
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
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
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

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace PolynomialRingsNs1134

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem deriv_eq_of_mvpoly_poly_lem_76 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem artin_galois_prop_lem_1126 (hB : CombinatoricsGraphNs518) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem mvpoly_poly_le_lem_90 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem deriv_prop_of_mvpoly_poly_lem_30 (hB : CombinatoricsGraphNs518) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hB : CombinatoricsGraphNs518) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem mvpoly_poly_prop_lem_316 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact mvpoly_poly_le_lem_90 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) {c₀ : 𝓛.γ → F}

def mvpolyPolyMatrixDef_36 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyPolyMatrixDef_84 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def mvpolyPolyMatrixDef_32 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def IsMvpolyPolyMatrixEqZeroPred16 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem polynomial_rings_eq_zero_of_matrix_deriv_lem {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with matrix_eq_zero_lem_168
  have diff_det_eq_of_matrix_lem_6 : J.det ≠ 0 := by
    have h := h_le_hyp_8720.prop_fld_1786
    rw [matrixDetDerivDef, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [matrix_eq_zero_lem_168, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [deriv_eq_of_mvpoly_poly_lem_76]
  have core_arithmetic_eq_lem_15176 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, matrix_eq_zero_lem_168, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_600 (hB : CombinatoricsGraphNs518) {g : ℕ} (hS : 𝓛.PolynomialRingsNs10 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_36 𝓛 a l) := by
  rcases a with j | i
  · simp only [mvpolyPolyMatrixDef_36, Matrix.of_apply, Sum.elim_inl]
    exact mvpoly_poly_prop_lem_316 hB _ _
  · exact deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem abs_eq_lem_940 (hB : CombinatoricsGraphNs518) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_84 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_poly_prop_lem_316 hB _ _
  · exact mvpoly_poly_le_lem_90 hB _

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_172 (hB : CombinatoricsGraphNs518) {g : ℕ} (hS : 𝓛.PolynomialRingsNs10 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_32 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact mvpoly_poly_prop_lem_316 hB _ _
    · simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB (deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.1 j) (.inr l')) _
      · exact mvpoly_poly_le_lem_90 hB _
  · exact deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_1872 (hB : CombinatoricsGraphNs518) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k a) := by
  rcases a with j | i'
  · exact mvpoly_poly_prop_lem_316 hB _ _
  · exact mvpoly_poly_le_lem_90 hB _

theorem sum_eq_lem_1446 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (mvpolyPolyMatrixDef_36 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (mvpolyPolyMatrixDef_84 𝓛 i a) := by
  rcases a with j | i'
  · simp [mvpolyPolyMatrixDef_36, mvpolyPolyMatrixDef_84, apply_ite, h_le_hyp_8720.dual i j]
  · simpa [mvpolyPolyMatrixDef_36, mvpolyPolyMatrixDef_84, polynomial_rings_eq_of_mvpoly_poly_lem_400] using h_le_hyp_8720.tangent i i'

theorem polynomial_rings_eq_zero_of_sum_lem_6 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (mvpolyPolyMatrixDef_36 𝓛 a l) * u l = 0) : u = 0 := by
  refine polynomial_rings_eq_zero_of_matrix_deriv_lem 𝓛 h_le_hyp_8720 u (fun j => ?_) (fun i => ?_)
  · simpa [mvpolyPolyMatrixDef_36, apply_ite] using hu (.inl j)
  · simpa only [mvpolyPolyMatrixDef_36, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem sum_eq_lem_828 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (mvpolyPolyMatrixDef_32 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [mvpolyPolyMatrixDef_32, IsMvpolyPolyMatrixEqZeroPred16, apply_ite, h_le_hyp_8720.submodule_exists_of_sum_prod_lem k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have coeff_ne_zero_of_val_lem : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_le_hyp_8720.prop_fld_1704 k).2 j hj
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_400] at h
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [IsMvpolyPolyMatrixEqZeroPred16, coeff_ne_zero_of_val_lem, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [mvpolyPolyMatrixDef_32, IsMvpolyPolyMatrixEqZeroPred16, polynomial_rings_eq_of_mvpoly_poly_lem_400] using (h_le_hyp_8720.prop_fld_1704 k).1 i'

theorem polynomial_rings_eq_zero_of_sum_lem_16 (h_le_hyp_8720 : ArtinGaloisNs1958 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (mvpolyPolyMatrixDef_32 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_le_hyp_8720.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [deriv_eq_of_mvpoly_poly_lem_76, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact polynomial_rings_eq_zero_of_matrix_deriv_lem 𝓛 h_le_hyp_8720 u (fun j => congrFun hσ j)
    (fun i => by simpa only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end PolynomialRingsNs1134

open PolynomialRingsNs1134 in
theorem polynomial_rings_le_lem_1542 : PolynomialRingsNs1134 := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS h_le_hyp_8720 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      polynomialRingsDef_74 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, polynomialRingsDef_74]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact artin_galois_prop_lem_1126 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (mvpolyPolyMatrixDef_36 𝓛)
        (mvpolyPolyMatrixDef_84 𝓛 i)
      (V i) (polynomial_rings_prop_lem_600 hB hS) (abs_eq_lem_940 hB g i) (polynomial_rings_eq_zero_of_sum_lem_6 h_le_hyp_8720)
          (sum_eq_lem_1446 h_le_hyp_8720 i) l)
  · exact artin_galois_prop_lem_1126 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (mvpolyPolyMatrixDef_32 𝓛)
        (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k)
      (A k) (polynomial_rings_prop_lem_172 hB hS) (polynomial_rings_prop_lem_1872 hB g k) (polynomial_rings_eq_zero_of_sum_lem_16 h_le_hyp_8720)
          (sum_eq_lem_828 h_le_hyp_8720 k) l)

end Arithmetic2.RelativeForm.ArtinGaloisNs80

end
