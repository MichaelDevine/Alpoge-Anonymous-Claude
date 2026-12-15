import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.WittSubspace.ArtinGaloisNs3096ValuesPolynomialRingsEq

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.ArtinGaloisNs3096
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift Bounded2 PolynomialRingsNs1628 AlgOfSize ArtinGaloisNs758)
open Arithmetic2.V.EffectiveForm.Field (Sized2 FewOptimal)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hx⟩

private theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') : IsMvpolyPolyExistsPred246 e' r t :=
  let ⟨H, hH, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  ⟨H, hH, IsPolyCoeffNatDegLePred6.trans he, h_eq_hyp_7622, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

private theorem witt_subspace_prop_lem_1018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B}
    {g g' : ℕ} (h : PolynomialRingsNs1628 g 𝓜) (hg : g ≤ g') : PolynomialRingsNs1628 g' 𝓜 :=
  ⟨h.1.trans hg, witt_subspace_prop_of_mvpoly_poly_lem_190 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2.2 β) hg⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG m)

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact combinatorics_graph_le_lem_1332 hG _)

private theorem abelian_heights_le_lem_742 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hL.1 hk b).trans (hL.2 b)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_2 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = abelianHeightsDef_36 c x f := rfl

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem witt_subspace_le_lem_108 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem witt_subspace_eq_lem_1226 : IsWittSubspaceEqPred168 := by
  intro val_fld_5846 G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_step_hyp_62314 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, val_fld_5832, h_step_hyp_8928, hvs, tensorLiouvilleDef_128, hcomplete, hdl, hW, h_le_hyp_4608, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB h_step_hyp_62314 hξ
  choose node perm hπ using hfr
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk X.K τ y hS.indep
  have h_step_hyp_50084 : EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs1630 G := witt_subspace_eq_of_mvpoly_poly_lem_350.1
  have nat_deg_ne_zero_of_coeff_lem : EffectiveForm.PolynomialRingsNs10.WittSubspaceNs60 G := witt_subspace_eq_of_mvpoly_poly_lem_350.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let h_step_hyp_366 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let h_step_hyp_17142 : Finset X.K := Finset.univ.image fun β => abelianHeightsDef_608 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_hyp_366 ∪ h_step_hyp_17142
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => combinatorics_graph_le_lem_1586 hG hk g
  have val_fld_4070 := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at val_fld_4070 hN1
  have hinv : AlgOfSize (G (G g)) y (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹ := by
    refine (nat_deg_ne_zero_of_coeff_lem E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, mvpoly_poly_eq_lem_34 _, val_fld_5832.2.1, by rw [matrix_linear_eq_of_mvpoly_poly_lem_2]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact artin_galois_prop_lem_3028 (hS.size.1 j) (combinatorics_graph_le_lem_1332 hG g)
      · exact artin_galois_prop_lem_3028 (hS.size.2.2 i) (combinatorics_graph_le_lem_1332 hG g)
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_2, matrix_linear_eq_of_mvpoly_poly_lem_2, map_one, mul_inv_cancel₀ hdl]
  have h_step_hyp_5298 : ∀ β, AlgOfSize (G^[3] g) y (abelianHeightsDef_608 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.absDef_232 (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases witt_subspace_eq_lem_1140 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact artin_galois_prop_lem_3028 (h_step_hyp_50084 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : abelianHeightsDef_608 X.D (ξ β) = -(v (𝓜.absDef_232 (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (h_step_hyp_50084 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (h_step_hyp_50084 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, AlgOfSize (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, h_step_hyp_366, h_step_hyp_17142, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact artin_galois_prop_lem_3028 (hS.size.1 j) val_fld_4070
    · exact artin_galois_prop_lem_3028 (hS.size.2.2 i) val_fld_4070
    · exact artin_galois_prop_lem_3028 h_step_hyp_8928 hN1
    · exact artin_galois_prop_lem_3028 hinv (by simpa using hN2)
    · exact artin_galois_prop_lem_3028 (hvs f) hN1
    · exact artin_galois_prop_lem_3028 (h_step_hyp_62314 p.1 p.2) val_fld_4070
    · exact h_step_hyp_5298 β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : h_step_hyp_366.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : h_step_hyp_17142.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_hyp_366) h_step_hyp_17142
    have tensorLiouvilleDef_56 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) h_step_hyp_366
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := val_fld_5832.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (combinatorics_graph_le_lem_1332 hG g)) (hsg.trans (combinatorics_graph_le_lem_1332 hG g))
    have h_le_hyp_13138 := combinatorics_graph_le_lem_1332 hG g
    have hsq := witt_subspace_le_lem_1242 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_hyp_366 ∪ h_step_hyp_17142).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (abelian_heights_le_lem_742 hL (by norm_num) g),
    fun x hx => artin_galois_prop_lem_3028 (hsize x hx) (abelian_heights_le_lem_742 hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_step_hyp_17692 h_abs_le_hyp_124 a b hsum
  have h_le_hyp_8934 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast combinatorics_graph_le_lem_1332 hG g₁
  have prop_fld_1244 : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have prop_fld_1140 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right h_le_hyp_8934 prop_fld_1244.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (primePrimeDef c) (G g₁) δ C hs tensorLiouvilleDef_128 hcomplete
    (witt_subspace_prop_lem_1018 val_fld_5832 (hG.1 hg₁)) prop_fld_1140 (hC.trans h_le_hyp_8934)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have h_eq_hyp_6070 : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := witt_subspace_le_lem_1242 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := combinatorics_graph_le_lem_1332 hG g₂
      nlinarith
    have h3 := abelian_heights_le_lem_742 hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have h_lt_hyp_894 : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have h_le_hyp_6354 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_eq_hyp_6070) h_lt_hyp_894.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have val_fld_2606 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have h_step_hyp_62490 : (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have h_step_hyp_36432 : ∀ β, abelianHeightsDef_608 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, h_step_hyp_17142])
  obtain ⟨h_step_hyp_57706, h_step_hyp_46602⟩ := witt_subspace_mem_of_mvpoly_poly_lem_90 z c X.T hc hT 𝓜.dl
  have h_step_hyp_44926 : abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_hyp_46602]
    intro h0
    have h1 := artin_galois_mem_lem_24 z h_step_hyp_57706 h_step_hyp_62490
    rw [mul_inv_cancel₀ hdl, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_hyp_278 : MatrixLinearNs402 (primePrimeDef c) (z.val ∘ c) := by
    intro f hf
    rw [← (mvpoly_poly_mem_lem_304 z c hc f).2, (RingHom.mem_ker).1 hf, artin_galois_eq_zero_lem_6]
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
      rw [← artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _) (h_step_hyp_36432 β), h1, tensor_liouville_eq_zero_lem_2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← artin_galois_mem_lem_6 z (h_step_hyp_36432 β), ← artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _) (neg_mem (h_step_hyp_36432 β)), h1, tensor_liouville_eq_zero_lem_2]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = p (z.val (abelianHeightsDef_608 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have h_step_hyp_31156 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = p (z.val (abelianHeightsDef_608 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_hyp_25798 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = p (z.val (abelianHeightsDef_608 X.D (ξ β))) := fun p β => hw p.1 β
  have h_diff_on_diff_eventually_hyp : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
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
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [h_step_hyp_25798]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_diff_on_diff_eventually_hyp p (b p)).1 h1) h2
      · exact absurd ((h_diff_on_diff_eventually_hyp p (b p)).2 h2) h1
      · rfl
  have h_step_hyp_22378 := ((val_fld_5846 F).2 (G' g₂))
  have h_le_hyp_5180 : mvpolyPolyIdealDef_30 (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((val_fld_5846 F).2 (G (G g₁ + g₂))).2.2 (G' g₂) h_eq_hyp_6070).trans
      (witt_subspace_le_lem_108 h_lt_hyp_894.le (by linarith [h_step_hyp_22378.1]) h_le_hyp_6354 (by rw [← h_step_hyp_22378.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) h_le_hyp_5180 h_exists_hyp_278
    (fun j => witt_subspace_le_lem_108 h_lt_hyp_894.le (log_height_le_lem_88 _) h_le_hyp_6354 (h_step_hyp_17692 j)) (h_abs_le_hyp_124 _ (by simp [𝒢, A₃]))
    (fun f => h_abs_le_hyp_124 _ (by simp [𝒢, A₄])) h_step_hyp_44926 hW' h_step_hyp_50078 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine abelian_heights_prop_lem_492 hrel (he.trans ?_)
  have h2 := abelian_heights_le_lem_742 hL (k := 2) (by norm_num) g₁
  simpa using h2

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
