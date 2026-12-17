module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq34

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial MvpolyPolyNs34

private theorem of_mvpoly_lem_287 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : aux_sym_270 X b P) : aux_sym_270 X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [mvpolyCoeffSumDef_18, mvpolyCoeffSumDef_18, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem of_mvpoly_poly_lem_109 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : AuxNs6277 X b q) :
    AuxNs6277 X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact of_mvpoly_lem_287 hX hb (h.2 k)⟩

private theorem mvpoly_option_eq_zero_of_subring_lem {s d X b : ℕ} {K : intermediateFieldDef_17 s} {𝒟 : AuxNs2465 K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : AuxNs2436 𝒟 (auxDef_5146 ζ x) X b S) (h0 : ∀ φ, 𝒯.aux_sym_104 φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : AuxNs2569 Γ) {T : Fin s → A} {v : finsetDef_344 d s S → A}
    (hT : ∀ i, (mvpolyAlgHomDef_19 K i, T i) ∈ Γ) (aux_sym_6589 : ∀ φ, (𝒯.aux_sym_104 φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (auxDef_2871 𝒯.root i) = T i) ∧ v (auxDef_11337 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (auxDef_2871 (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (auxDef_2871 β i)) → aeval y (𝒯.P β) = 0 ∧
      v (auxDef_11337 β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (auxDef_11337 β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (auxDef_11337 β 2) * v (auxDef_2871 (𝒯.par β) (𝒯.pos β)) * v (auxDef_11337 β 1) =
        -(v (auxDef_11337 (𝒯.par β) 2) * v (auxDef_2871 β (𝒯.pos β)) * v (auxDef_11337 β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => aux_eq_lem_15305 hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (optionDef_16 (auxDef_5146 ζ x) β.1 i, v (auxDef_2871 β i)) ∈ Γ := fun β i => by
    have e : 𝒯.aux_sym_104 (auxDef_2871 β i) = optionDef_16 (auxDef_5146 ζ x) β.1 i := by
      unfold auxDef_2871 optionDef_16
      cases β.1 i <;> rfl
    exact e ▸ aux_sym_6589 _
  have aux_sym_4184 : ∀ β : S, ((∏ i, optionDef_16 (auxDef_5146 ζ x) β.1 i) / 𝒟.det (optionDef_16 (auxDef_5146 ζ x) β.1),
    v (auxDef_11337 β 2)) ∈ Γ := fun β => aux_sym_6589 (auxDef_11337 β 2)
  have aux_sym_638 : optionDef_16 (auxDef_5146 ζ x) 𝒯.root.1 = mvpolyAlgHomDef_19 K := by
    rw [𝒯.aux_sym_9206]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun aux_sym_638 i), ?_, fun β hβ y aux_sym_3129 aux_sym_2778 => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (aux_sym_6589 _) (aux_sym_6589 _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (aux_sym_6589 _) (aux_sym_6589 _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := aeval_mem_of_mvpoly_lem_29 hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (mvpolyAlgHomDef_19 K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (aux_sym_4184 _) h1 (by rw [aux_sym_638, AuxNs2465.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := 𝒯.edge β hβ
  have p1 : optionDef_16 (auxDef_5146 ζ x) (𝒯.par β).1 (𝒯.pos β) = mvpolyAlgHomDef_19 K (𝒯.pos β) := by
    rw [optionDef_16, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), optionDef_16 (auxDef_5146 ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), optionDef_16 (auxDef_5146 ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [optionDef_16, optionDef_16, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (optionDef_98 (auxDef_5146 ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← aux_sym_3129] at this
    · exact aux_sym_2778 i ▸ fr β i
  have u0 : (auxDef_12804 (aeval (optionDef_98 (auxDef_5146 ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (auxDef_11337 β 0)) ∈ Γ :=
    aux_sym_6589 (auxDef_11337 β 0)
  have u1 : (auxDef_12804 (aeval (optionDef_98 (auxDef_5146 ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (auxDef_11337 β 1)) ∈ Γ := aux_sym_6589 (auxDef_11337 β 1)
  rw [auxDef_12804, if_neg (inv_ne_zero aux_sym_7858)] at u0
  rw [auxDef_12804, if_neg (inv_ne_zero aux_sym_755)] at u1
  refine ⟨hΓ _ (e2 ▸ aeval_mem_of_mvpoly_lem_29 arg _), eq (mul u0 (aeval_mem_of_mvpoly_lem_29 arg _)) one (inv_mul_cancel₀ aux_sym_7858),
    eq (mul u1 (aeval_mem_of_mvpoly_lem_29 arg _)) one (inv_mul_cancel₀ aux_sym_755),
    eq (mul (mul (aux_sym_4184 β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (aux_sym_4184 _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.aux_sym_8781 β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq aux_sym_7858 aux_sym_6595, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (optionDef_16 (auxDef_5146 ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem aux_lem_3861 : finsetDef_411 := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (mvpolyDef_89 s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (mvpolyDef_89 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := auxDef_2871
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => auxDef_11337 β 0
    u' := fun β => auxDef_11337 β 1
    aux_sym_4184 := fun β => auxDef_11337 β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    aux_sym_8621 := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    aux_sym_10494 := by simp [𝒯.aux_sym_9206]
    step := fun β hβ => ?_ }, ⟨of_mvpoly_lem_287 hX h₂ R.small.1, of_mvpoly_poly_lem_109 hX h₂ R.small.2.2.1,
      fun φ => ⟨of_mvpoly_poly_lem_109 hX h₂ (R.small.2.2.2 φ).1, of_mvpoly_poly_lem_109 hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => of_mvpoly_lem_287 hX h₁ (𝒯.aux_sym_8781 β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [auxDef_2871, auxDef_2871, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [aeval_eq_of_mvpoly_lem_69, aeval_eval_eq_of_mvpoly_lem_71, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, aux_sym_6589⟩ := subring_mem_of_aeval_eval_lem R a1 a2 a3
    obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := mvpoly_option_eq_zero_of_subring_lem 𝒯 h0 hΓ hT aux_sym_6589
    exact ⟨c1, fun φ => ⟨aux_sym_7635 φ, c2 φ⟩, aux_sym_4725, aux_sym_5959, fun β hβ => aux_sym_6145 β hβ _ rfl fun _ => rfl⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
