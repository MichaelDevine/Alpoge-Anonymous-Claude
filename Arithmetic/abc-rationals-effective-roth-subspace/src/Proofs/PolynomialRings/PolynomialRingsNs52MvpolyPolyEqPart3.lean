import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRings1138Part2
import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsEqPart5

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)
open PolynomialRingsNs1134 (polynomial_rings_eq_of_mvpoly_poly_lem_400 deriv_eq_of_mvpoly_poly_lem_76 artin_galois_prop_lem_1126 mvpoly_poly_le_lem_90
  deriv_prop_of_mvpoly_poly_lem_30 polynomial_rings_prop_of_mvpoly_poly_lem_1020)

namespace PolynomialRingsNs1526

theorem mvpoly_poly_eq_lem_34 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_poly_inj_le_lem_8 (hB : CombinatoricsGraphNs518) {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem det_card_prop_of_mvpoly_poly_lem_8 (hB : CombinatoricsGraphNs518) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
        Bounded2 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem polynomial_rings_le_lem_1366 (N g W D l' : ℕ) :
    polynomialRingsDef_74 N g + g + 1 ≤ polynomialRingsDef_146 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        polynomialRingsDef_146 N g W D l' := by
  have h1 : polynomialRingsDef_74 N g + g + 1 ≤ polynomialRingsDef_146 N g W D l' := by
    unfold polynomialRingsDef_146
    have := Nat.le_mul_of_pos_left (polynomialRingsDef_74 N g + g + 2)
      (by positivity : 0 < 100 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ polynomialRingsDef_74 N g := by
    unfold polynomialRingsDef_74
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem witt_subspace_prop_of_mvpoly_poly_lem_352 (hB : CombinatoricsGraphNs518) {τ : Type} {g : ℕ} (w : τ → ℚ) {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, mvpoly_poly_eq_lem_34 hB g, by simp, by simp⟩

theorem card_prop_lem_90 (hB : CombinatoricsGraphNs518) {τ τ' : Type} {g : ℕ} (w : τ' → ℚ) (f : τ → τ') {y : ℚ}
    (hy : QuotOfSize g (w ∘ f) y) : QuotOfSize g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB ha f,
      polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem polynomial_rings_prop_lem_1580 (hB : CombinatoricsGraphNs518) {τ : Type} {g : ℕ} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ)
  (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)

theorem polynomial_rings_prop_lem_486 (hB : CombinatoricsGraphNs518) (hT : MatrixLinearNs1008) (hS : 𝓛.PolynomialRingsNs10 g)
    (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (k : ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize (polynomialRingsDef_74 (card σ + r) g + g + 1) (Sum.elim (Sum.elim 𝓛.c c') x)
      (artinGaloisDef_450 (matrixDef_466 ε x V A ν) k) := by
  have hc : Sum.elim 𝓛.c x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine artin_galois_prop_lem_1126 hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        mvpoly_poly_eq_lem_34 hB 1, by simp, by simp [artinGaloisDef_450, matrixDef_466]⟩
  · have h := (hT σ r g 𝓛 x V A hS h_le_hyp_8720 l).1 (ε a)
    rw [hc] at h
    exact artin_galois_prop_lem_1126 hB (by omega) (polynomial_rings_prop_lem_1580 hB (card_prop_lem_90 hB _ _ h) (Sum.inr l)
        (h_le_hyp_8720.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS h_le_hyp_8720 l).2 a
    rw [hc] at h
    exact artin_galois_prop_lem_1126 hB (by omega) (polynomial_rings_prop_lem_1580 hB (card_prop_lem_90 hB _ _ h) (Sum.inr l)
        (h_le_hyp_8720.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact artin_galois_prop_lem_1126 hB (by omega) (polynomial_rings_prop_lem_1580 hB (card_prop_lem_90 hB _ _ h) (Sum.inr l)
        (h_le_hyp_8720.ne_zero l))

omit [DecidableEq σ] in
theorem polynomial_rings_le_lem_1370 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ConvexMeasureStruct, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_le_lem_692 (hr' : r' ≤ card σ) :
    card (ArtinGaloisNs64 (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [ArtinGaloisNs64, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_980 (hB : CombinatoricsGraphNs518) (hT : MatrixLinearNs1008) (hQ : PolynomialRingsNs906)
    (hS : 𝓛.PolynomialRingsNs10 g)
    (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : ℚ} (P Q : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded2 b P)
    (hQb : Bounded2 b Q)
    (hb : b ≤ polynomialRingsDef_1238 (card σ + r) W D l' + polynomialRingsDef_74 (card σ + r) g)
    (h_step_hyp_56252 : y = aeval (artinGaloisDef_450 (matrixDef_466 ε x V A ν)) P / aeval (artinGaloisDef_450 (matrixDef_466 ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  subst h_step_hyp_56252
  have h := hQ hB b (polynomialRingsDef_74 (card σ + r) g + g + 1) _ (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') ℚ
    (Sum.elim (Sum.elim 𝓛.c c') x) (artinGaloisDef_450 (matrixDef_466 ε x V A ν)) (rename Sum.inr P)
        (rename Sum.inr Q)
    (polynomial_rings_prop_lem_486 𝓛 ε c' x V A ν hB hT hS h_le_hyp_8720 hν) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB hP _)
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine artin_galois_prop_lem_1126 hB ?_ h
  have hcard := polynomial_rings_le_lem_1370 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold polynomialRingsDef_146
  generalize card σ + r = N at *
  generalize polynomialRingsDef_1238 N W D l' = C at *
  generalize polynomialRingsDef_74 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem polynomial_rings_prop_lem_864 (hB : CombinatoricsGraphNs518) (hT : MatrixLinearNs1008) (hQ : PolynomialRingsNs906)
    (hN : CoreArithmeticNs2590)
    (hC : PolynomialRingsLawsNs) (hS : 𝓛.PolynomialRingsNs10 g) (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : ComplexAnalyticNs64 σ s 𝓛.s r)
    (hκ : κ.Regular2 (matrixDef_466 ε x V A ν) W) {y : ℚ}
    (hy0 : y ≠ 0) (hy : y = κ.ArtinGaloisStruct12 (matrixDef_466 ε x V A ν) ∨
      (∃ i, y = κ.wittSubspaceDef_14 (matrixDef_466 ε x V A ν) i) ∨ y =
      (κ.wittSubspaceDef_534 (matrixDef_466 ε x V A ν) D W l').1 / (κ.wittSubspaceDef_534 (matrixDef_466 ε x V A ν) D W l').2.1 ∨ ∃ i, y =
      (κ.wittSubspaceDef_20 (matrixDef_466 ε x V A ν) i).1 / (κ.wittSubspaceDef_20 (matrixDef_466 ε x V A ν) i).2.1) :
    QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  set z := matrixDef_466 ε x V A ν
  set gen := mvpolyPolyDef_210 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (artinGaloisDef_450 z) : MvPolynomial _ ℤ →ₐ[ℤ] ℚ).toRingHom = z := by
    simp only [gen, WittSubspaceNs788.map, mvpolyPolyDef_210, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ ℚ (aeval (artinGaloisDef_450 z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : ℚ} P Q hP hQb => polynomial_rings_prop_of_mvpoly_poly_lem_980 𝓛 ε c' x V A ν hB hT hQ hS h_le_hyp_8720 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 polynomial_rings_eq_lem_4406 (mvpoly_poly_eq_lem_34 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (mvpoly_poly_eq_lem_1986 i) (mvpoly_poly_eq_lem_34 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 (by rw [h4]; rfl) hy0
  · exact key _ _ (polynomial_rings_eq_lem_3516 i).1 (polynomial_rings_eq_lem_3516 i).2 (by rw [h3 i]; rfl) hy0

end PolynomialRingsNs1526

open PolynomialRingsNs1526 in
theorem polynomial_rings_eq_lem_1392 : PolynomialRingsNs1526 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 ε c' x V A ν span hS h_le_hyp_8720 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨h_step_hyp_25094, h_step_hyp_48816⟩ := polynomial_rings_le_lem_1366 (card σ + r) g W D l'
  set z := matrixDef_466 ε x V A ν with hz
  set w := Sum.elim (Sum.elim 𝓛.c c') x with hw
  have hc : Sum.elim 𝓛.c x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim 𝓛.c (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : ℚ} (PolynomialRingsNs922 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded2 n PolynomialRingsNs922 →
      n ≤ polynomialRingsDef_146 (card σ + r) g W D l' → y = aeval w PolynomialRingsNs922 →
          QuotOfSize (polynomialRingsDef_146 (card σ + r) g W D l') w y := by
    rintro n y PolynomialRingsNs922 hP hn rfl
    exact artin_galois_prop_lem_1126 hB hn (witt_subspace_prop_of_mvpoly_poly_lem_352 hB w hP)
  obtain ⟨hfin, h_card_hyp_132⟩ := hL σ s 𝓛.s r W
  let T : ComplexAnalyticNs64 σ s 𝓛.s r → Finset ℚ := fun κ => insert (κ.ArtinGaloisStruct12 z)
    (insert ((κ.wittSubspaceDef_534 z D W l').1 / (κ.wittSubspaceDef_534 z D W l').2.1)
      (Finset.univ.image (κ.wittSubspaceDef_14 z) ∪ Finset.univ.image fun i =>
          (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1))
  let F : Finset ℚ := (Finset.univ.image (artinGaloisDef_450 z) ∪ {aeval x (matrixDetDerivDef
      fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else mvpolyPolyDef_56 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑F := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun i => (κ.wittSubspaceDef_20 z i).1 / (κ.wittSubspaceDef_20 z i).2.1) (Finset.mem_univ i))))
  have h_mem_hyp_1064 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (ArtinGaloisNs64 (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : F.card ≤ card (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (ArtinGaloisNs64 (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => h_mem_hyp_1064 κ))
  refine ⟨F.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ polynomialRingsDef_552 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h_card_hyp_132
    have h1 := polynomial_rings_le_lem_1370 𝓛 hs hs' hr'
    have h2 := card_le_lem_692 (r := r) hr'
    have h3 : card σ + r + 3 + card (ArtinGaloisNs64 (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold polynomialRingsDef_1138
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize polynomialRingsDef_552 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have core_arithmetic_eq_lem_23628 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact artin_galois_prop_lem_1126 hB h_step_hyp_25094 (polynomial_rings_prop_lem_486 𝓛 ε c' x V A ν hB hT hS h_le_hyp_8720 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (det_card_prop_of_mvpoly_poly_lem_8 hB _ fun i j => polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB (deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.2 i) _) _)
        (by simpa using h_step_hyp_48816 r (by omega)) ?_
      rw [matrixDetDerivDef, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          deriv_eq_of_mvpoly_poly_lem_76, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (det_card_prop_of_mvpoly_poly_lem_8 hB _ fun i j => ?_) (h_step_hyp_48816 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact mvpoly_poly_eq_lem_34 hB _
        · exact mvpoly_poly_le_lem_90 hB _
        · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB (deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400, ← hcR]
    · refine polynomial_rings_prop_of_mvpoly_poly_lem_980 𝓛 ε c' x V A ν hB hT hQ hS h_le_hyp_8720 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (det_card_prop_of_mvpoly_poly_lem_8 hB (g := 1) _ fun i j => ?_) (mvpoly_poly_eq_lem_34 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact mvpoly_poly_inj_le_lem_8 hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold polynomialRingsDef_74
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [artinGaloisDef_450]
    · exact polynomial_rings_prop_lem_864 𝓛 ε c' x V A ν hB hT hQ hN hC hS h_le_hyp_8720 hν hr' D W l' κ hκ hy0 hy

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
