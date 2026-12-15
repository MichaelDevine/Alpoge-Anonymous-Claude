module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem artin_galois_mem_lem_24 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem h h'), polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z h', ← map_mul]
  rfl

theorem artin_galois_mem_lem_6 {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (neg_mem h), polynomial_rings_eq_lem_4206 z h, ← map_neg]
  rfl

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

theorem witt_subspace_eq_zero_lem_104 (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

end Values

section h_step_hyp_26870
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (abelianHeightsDef_36 c x f) = abelianHeightsDef_36 (k ∘ c) (k ∘ x) f := by
  simp only [abelianHeightsDef_36, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem poly_deriv_eq_of_mvpoly_lem_32 (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => deriv_sum_eq_of_mvpoly_poly_lem_70 k c x f

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end h_step_hyp_26870

section MatrixLinearNs1410
variable {K F γ ι : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem witt_subspace_mem_of_mvpoly_poly_lem_90 (f : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x f ∈ z.A ∧ z.val (abelianHeightsDef_36 c x f) = abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ x) f := by
  have e := deriv_sum_eq_of_mvpoly_poly_lem_70 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [witt_subspace_eq_zero_lem_104, deriv_sum_eq_of_mvpoly_poly_lem_70, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (polynomial_rings_eq_lem_4206 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (polynomial_rings_eq_lem_4206 z (hx i)).symm]

theorem witt_subspace_mem_of_mvpoly_poly_lem_58 (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x Θ a ∈ z.A ∧ z.val (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := poly_deriv_eq_of_mvpoly_lem_32 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [witt_subspace_eq_zero_lem_104, poly_deriv_eq_of_mvpoly_lem_32, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (polynomial_rings_eq_lem_4206 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (polynomial_rings_eq_lem_4206 z (hx i)).symm,
    ← polynomial_rings_eq_lem_4206 z hΘ]

end MatrixLinearNs1410

theorem mvpoly_poly_mem_lem_304 {K F γ : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := polynomial_rings_eq_of_mvpoly_poly_lem_142 z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [witt_subspace_eq_zero_lem_104, polynomial_rings_eq_of_mvpoly_poly_lem_142, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (polynomial_rings_eq_lem_4206 z (hc j)).symm]

theorem witt_subspace_eq_lem_2546 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : abelianHeightsDef_608 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * abelianHeightsDef_608 d u := by
  unfold abelianHeightsDef_608
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem witt_subspace_eq_lem_1140 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : abelianHeightsDef_608 d (u ∘ π) = abelianHeightsDef_608 d u ∨ abelianHeightsDef_608 d (u ∘ π) = -abelianHeightsDef_608 d u := by
  rw [witt_subspace_eq_lem_2546]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem witt_subspace_eq_lem_2540 : IsArtinGaloisEqPred22 := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.val_fld_5326
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, tensorLiouvilleDef_128, hcomplete, hdl, hW, h_le_hyp_4608, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => abelianHeightsDef_608 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (primePrimeDef c) hs tensorLiouvilleDef_128 hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ IsPolyCoeffNatDegLePred6 z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have val_fld_2606 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, abelianHeightsDef_608 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨h_step_hyp_57706, h_step_hyp_46602⟩ := witt_subspace_mem_of_mvpoly_poly_lem_90 z c X.T hc hT 𝓜.dl
  have h_step_hyp_44926 : abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_hyp_46602]
    intro h0
    have h1 := artin_galois_mem_lem_24 z h_step_hyp_57706 hinv
    rw [mul_inv_cancel₀ hdl, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_hyp_278 : MatrixLinearNs402 (primePrimeDef c) (z.val ∘ c) := by
    intro g hg
    rw [← (mvpoly_poly_mem_lem_304 z c hc g).2, (RingHom.mem_ker).1 hg, artin_galois_eq_zero_lem_6]
  have hW' : mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (witt_subspace_mem_of_mvpoly_poly_lem_58 z c X.T hc hT ϑ val_fld_2606 𝓜.W).2, hW, artin_galois_eq_zero_lem_6]
  have h_step_hyp_50078 : ∀ f, abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_step_hyp_46602, ← (witt_subspace_mem_of_mvpoly_poly_lem_58 z c X.T hc hT ϑ val_fld_2606 (𝓜.el f)).2, ← h_le_hyp_4608 f, Function.comp_apply,
      artin_galois_mem_lem_24 z h_step_hyp_57706 (core_arithmetic_eq_lem_15176 f)]
  have hj : ∀ β, (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = z.val (abelianHeightsDef_608 X.D (ξ β)) ∨
      (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = -z.val (abelianHeightsDef_608 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases witt_subspace_eq_lem_1140 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _) (hL β), h1, tensor_liouville_eq_zero_lem_2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← artin_galois_mem_lem_6 z (hL β), ← artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _) (neg_mem (hL β)), h1, tensor_liouville_eq_zero_lem_2]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = w (z.val (abelianHeightsDef_608 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_step_hyp_31156 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = p (z.val (abelianHeightsDef_608 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_hyp_25798 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = p (z.val (abelianHeightsDef_608 X.D (ξ β))) := fun p β => hw p.1 β
  have h_diff_on_diff_eventually_hyp : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : infPlaceFinPlaceDef_4 (fun β => (z.val (v (𝓜.absDef_232 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold infPlaceFinPlaceDef_4
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_step_hyp_31156]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [h_step_hyp_25798]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_diff_on_diff_eventually_hyp w (b w)).1 h1) h2
      · exact absurd ((h_diff_on_diff_eventually_hyp w (b w)).2 h2) h1
      · rfl
  exact hF F IsPolyCoeffNatDegLePred6 J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc h_exists_hyp_278 (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) h_step_hyp_44926 hW' h_step_hyp_50078 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end Arithmetic2.V.ArtinGaloisNs3096
