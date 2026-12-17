module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem aux_lem_585 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [aux_sym_6400 z (mul_mem h h'), aux_sym_6400 z h, aux_sym_6400 z h', ← map_mul]
  rfl

theorem aux_eq_lem_77 {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [aux_sym_6400 z (neg_mem h), aux_sym_6400 z h, ← map_neg]
  rfl

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

theorem aux_eq_lem_6227 (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

end Values

section h_step_23757
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem of_mvpoly_lem_168 (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (aux_sym_636 c x f) = aux_sym_636 (k ∘ c) (k ∘ x) f := by
  simp only [aux_sym_636, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem eq_of_mvpoly_poly_lem_26 (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (mvpolyPolyEvalDef_14 c x Θ a) = mvpolyPolyEvalDef_14 (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => of_mvpoly_lem_168 k c x f

theorem aeval_of_mvpoly_lem_11 (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end h_step_23757

section AuxNs3499
variable {K F γ ι : Type} [Field K] [Field F] (z : AuxStruct13 K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem eq_of_mvpoly_lem_206 (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x f ∈ z.A ∧ z.val (aux_sym_636 c x f) = aux_sym_636 (z.val ∘ c) (z.val ∘ x) f := by
  have e := of_mvpoly_lem_168 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [aux_eq_lem_6227, of_mvpoly_lem_168, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (aux_sym_6400 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (aux_sym_6400 z (hx i)).symm]

theorem eq_of_mvpoly_poly_lem_22 (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c x Θ a ∈ z.A ∧ z.val (mvpolyPolyEvalDef_14 c x Θ a) = mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := eq_of_mvpoly_poly_lem_26 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [aux_eq_lem_6227, eq_of_mvpoly_poly_lem_26, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (aux_sym_6400 z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (aux_sym_6400 z (hx i)).symm,
    ← aux_sym_6400 z hΘ]

end AuxNs3499

theorem aux_sym_10227 {K F γ : Type} [Field K] [Field F] (z : AuxStruct13 K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := aeval_of_mvpoly_lem_11 z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [aux_eq_lem_6227, aeval_of_mvpoly_lem_11, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (aux_sym_6400 z (hc j)).symm]

theorem eq_of_derivation_lem_539 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : aux_sym_7846 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * aux_sym_7846 d u := by
  unfold aux_sym_7846
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem aux_sym_3756 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : aux_sym_7846 d (u ∘ π) = aux_sym_7846 d u ∨ aux_sym_7846 d (u ∘ π) = -aux_sym_7846 d u := by
  rw [eq_of_derivation_lem_539]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem aux_lem_23622 : auxDef_395 := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.fld_2344
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, aux_sym_6193, hcomplete, hdl, hW, h_step_16731, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (aux_sym_636 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => aux_sym_7846 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (aux_decl_31 c) hs aux_sym_6193 hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ aux_sym_8921 z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have aux_sym_4395 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (aux_sym_636 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have aux_sym_6589 : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, aux_sym_7846 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨h_step_51075, h_step_41170⟩ := eq_of_mvpoly_lem_206 z c X.T hc hT 𝓜.dl
  have h_step_39661 : aux_sym_636 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_41170]
    intro h0
    have h1 := aux_lem_585 z h_step_51075 hinv
    rw [mul_inv_cancel₀ hdl, aux_lem_319, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_step_32556 : AuxNs1139 (aux_decl_31 c) (z.val ∘ c) := by
    intro g hg
    rw [← (aux_sym_10227 z c hc g).2, (RingHom.mem_ker).1 hg, aux_sym_290]
  have hW' : mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eq_of_mvpoly_poly_lem_22 z c X.T hc hT ϑ aux_sym_4395 𝓜.W).2, hW, aux_sym_290]
  have h_step_44318 : ∀ f, aux_sym_636 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_step_41170, ← (eq_of_mvpoly_poly_lem_22 z c X.T hc hT ϑ aux_sym_4395 (𝓜.el f)).2, ← h_step_16731 f, Function.comp_apply,
      aux_lem_585 z h_step_51075 (aux_sym_6589 f)]
  have hj : ∀ β, (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = z.val (aux_sym_7846 X.D (ξ β)) ∨
      (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = -z.val (aux_sym_7846 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases aux_sym_3756 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← aux_lem_585 z (aux_sym_6589 _) (hL β), h1, aux_lem_319]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← aux_eq_lem_77 z (hL β), ← aux_lem_585 z (aux_sym_6589 _) (neg_mem (hL β)), h1, aux_lem_319]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = w (z.val (aux_sym_7846 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_step_27496 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = p (z.val (aux_sym_7846 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_22806 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = p (z.val (aux_sym_7846 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_28198 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : aux_sym_5267 (fun β => (z.val (v (𝓜.aux_sym_4184 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold aux_sym_5267
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_step_27496]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [h_step_22806]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_step_28198 w (b w)).1 h1) h2
      · exact absurd ((h_step_28198 w (b w)).2 h2) h1
      · rfl
  exact hF F aux_sym_8921 J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc h_step_32556 (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) h_step_39661 hW' h_step_44318 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end aux_sym_5167.V.AuxNs6735
