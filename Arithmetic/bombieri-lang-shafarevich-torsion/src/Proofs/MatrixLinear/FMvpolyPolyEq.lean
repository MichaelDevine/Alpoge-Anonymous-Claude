import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

noncomputable section

namespace MatrixLinearNs2372.F

open MvPolynomial

private theorem mvpoly_poly_eq_lem_864 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsPolyCoeffNatDegLePred6]
  ring

private theorem matrix_linear_eq_lem_3008 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem matrix_linear_eq_lem_12252 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem matrix_linear_iff_lem_872 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ IsMvpolyPolyCoeffExistsPred32 θ K) {a b : A} (h : ConvexMeasureNs1122 (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, mvpoly_poly_eq_lem_864 hP]
  simp [hs]

private theorem matrix_linear_iff_lem_428 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : ConvexMeasureNs1122 (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => matrix_linear_iff_lem_872 (hT hf) h)

private theorem matrix_linear_iff_of_mvpoly_poly_lem_12 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : ArtinGaloisNs4 X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, mvpoly_poly_eq_lem_864 (hP.map _), hσ]
  simp [hs]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_572 (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem matrix_linear_prop_lem_1458 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : ArtinGaloisNs4 X θ σ.symm a b) : ArtinGaloisNs4 X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have h_ne_zero_hyp_1246 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero h_ne_zero_hyp_1246, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ h_ne_zero_hyp_1246]

private theorem matrix_linear_iff_lem_404 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ IsMvpolyPolyCoeffExistsPred32 θ K)
    {p p' : A} (h : ArtinGaloisNs4 X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have mvpoly_poly_coeff_eq_lem_106 : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := matrix_linear_iff_of_mvpoly_poly_lem_12 h hP
  rw [mvpoly_poly_coeff_eq_lem_106] at key
  exact key.symm

private theorem matrix_linear_subset_lem_44 (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (AlgebraicNumbers : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem matrix_linear_subset_lem_16 : (AlgebraicNumbers : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem matrix_linear_subset_lem_76 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem matrix_linear_prop_lem_1452 {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (h_subset_hyp_216 : K ⊆ K') {W : Set A}
    (hW : IsMvpolyPolySubmoduleEqZeroPred θ K W) : IsMvpolyPolySubmoduleEqZeroPred θ K' W := fun k P hP h_step_hyp_48220 =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => h_subset_hyp_216 (hQ.2.1 m), hQ.2.2⟩) (hW k P hP h_step_hyp_48220)

end MatrixLinearNs2372.F

open MvPolynomial

theorem MatrixLinearNs2372.F.matrix_linear_le_lem_1954 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 := by
  intro hN1 hTR h_le_hyp_3118 h_mvpoly_poly_eq_hyp_2 hP2 A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hS
  have core_arithmetic_le_lem_3934 : ∀ W W', W ⊆ W' → dim X (polynomial_rings_iff_lem_218 θ) W ≤ dim X (polynomial_rings_iff_lem_218 θ) W' :=
    (hN1 A X (polynomial_rings_iff_lem_218 θ) (h_le_hyp_3118 A κ X θ 𝒯 hM).1).2.2.2.1
  have h_step_hyp_2838 : ∀ K : Set ℂ, (AlgebraicNumbers : Set ℂ) ⊆ K → ∀ p ∈ X, core_arithmetic_eq_lem_236 X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have mvpoly_poly_submodule_exists_lem_6 := (hS.least p hp).1
    obtain ⟨hsub, h_step_hyp_50860⟩ := hS.sub _ mvpoly_poly_submodule_exists_lem_6.1
    obtain ⟨T, hT, h_step_hyp_61742⟩ := ((h_mvpoly_poly_eq_hyp_2 A κ X θ).1 _ hsub.1).2.1 K (MatrixLinearNs2372.F.matrix_linear_prop_lem_1452 hK h_step_hyp_50860)
    have hp' := mvpoly_poly_submodule_exists_lem_6.2
    rw [h_step_hyp_61742] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W AlgebraicNumbers hW MatrixLinearNs2372.F.matrix_linear_subset_lem_16
    have hpX : p ∈ X := MatrixLinearNs2372.F.matrix_linear_subset_lem_76 hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (h_step_hyp_2838 _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := h_step_hyp_2838 K (MatrixLinearNs2372.F.matrix_linear_subset_lem_44 K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X (polynomial_rings_iff_lem_218 θ) S = n} = dim X (polynomial_rings_iff_lem_218 θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', h_step_hyp_20798, rfl⟩
      exact core_arithmetic_le_lem_3934 _ _ ((hS.least p hp).2 ⟨hS', h_step_hyp_20798 hpW⟩)
    simp only [defect, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have h_step_hyp_38120 : CoreArithmeticNs262 X (polynomial_rings_iff_lem_218 θ) (ArtinGaloisNs4 X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.galois_mem_lem_4 σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.galois_mem_lem_4 σ.symm hσ' τ' hτ'
        exact ⟨τ, MatrixLinearNs2372.F.matrix_linear_prop_lem_1458 h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (MatrixLinearNs2372.F.matrix_linear_iff_of_mvpoly_poly_lem_12 h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := MatrixLinearNs2372.F.matrix_linear_iff_of_mvpoly_poly_lem_12 h (hP.map σ.symm.toRingHom)
        rw [MatrixLinearNs2372.F.matrix_linear_eq_of_mvpoly_poly_lem_572] at key
        exact key.symm
    have h_mem_hyp_4156 : ∀ a b, a ∈ X → b ∈ X → ConvexMeasureNs1122 (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (MatrixLinearNs2372.F.matrix_linear_iff_lem_428 (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have h_step_hyp_12944 : ∀ p p', ArtinGaloisNs4 X θ σ p p' → dim X (polynomial_rings_iff_lem_218 θ) (sp p') = dim X (polynomial_rings_iff_lem_218 θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.galois_mem_lem_4 σ hσ p h.1
      have coreArithmeticDef_1500 : ConvexMeasureNs1122 (θ p'') (θ p') := MatrixLinearNs2372.F.matrix_linear_eq_lem_12252 (MatrixLinearNs2372.F.matrix_linear_eq_lem_3008 h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (h_mem_hyp_4156 _ _ h''.2.1 h.2.1 coreArithmeticDef_1500).antisymm
        (h_mem_hyp_4156 _ _ h.2.1 h''.2.1 (MatrixLinearNs2372.F.matrix_linear_eq_lem_3008 coreArithmeticDef_1500))
      rw [← heq, hd]
    refine ⟨h_step_hyp_38120, fun p p' h => ⟨h_step_hyp_12944 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V → ∀ a b, ArtinGaloisNs4 X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => MatrixLinearNs2372.F.matrix_linear_iff_lem_404 hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (MatrixLinearNs2372.F.matrix_linear_iff_lem_404 hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, h_mem_hyp_8, hWV, hdim, mvpoly_poly_submodule_exists_lem_6⟩
    have h_eq_hyp_6898 := (hTR A X (polynomial_rings_iff_lem_218 θ) _ h_step_hyp_38120).1
    obtain ⟨-, hmem, -, h_step_hyp_52416, h_step_hyp_29746⟩ := (hTR A X (polynomial_rings_iff_lem_218 θ) _ h_eq_hyp_6898).2 W hW.1
    have h_step_hyp_2704 : dim X (polynomial_rings_iff_lem_218 θ) (IsAbsExistsPred156 (flip (ArtinGaloisNs4 X θ σ)) W) = dim X (polynomial_rings_iff_lem_218 θ) W := by
      simp only [dim, h_step_hyp_29746]
    refine ⟨IsAbsExistsPred156 (flip (ArtinGaloisNs4 X θ σ)) W, h_step_hyp_52416 hW, (hmem p' p h).mp h_mem_hyp_8, ?_, h_step_hyp_2704.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [h_step_hyp_2704, ← h_step_hyp_12944 τ y hR, ← h_step_hyp_12944 p p' h]
      exact mvpoly_poly_submodule_exists_lem_6 y hy
