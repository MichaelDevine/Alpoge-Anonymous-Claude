import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.AuxNs6735
open aux_sym_4157 (ht)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift aux_sym_388 AuxNs4843 aux_sym_9536 AuxNs1828)
open aux_sym_5167.V.aux_sym_7037.Field (AuxNs302 AuxNs1384)
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, aux_sym_6714 hb hg, hx⟩

private theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') : mvpolyDef_257 e' r t :=
  let ⟨H, hH, aux_sym_8921, h_step_43670, aux_sym_398⟩ := h
  ⟨H, hH, aux_sym_8921.trans he, h_step_43670, aux_sym_398⟩

private theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : AuxNs400 γ s Φ B}
    {g g' : ℕ} (h : AuxNs4843 g 𝓜) (hg : g ≤ g') : AuxNs4843 g' 𝓜 :=
  ⟨h.1.trans hg, aux_sym_6714 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => aux_sym_6714 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => aux_sym_6714 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => aux_sym_6714 (h.2.2.2.2 β) hg⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (aux_le_lem_9836 hG m)

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact aux_sym_5016 hG _)

private theorem aux_le_lem_6721 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (aux_le_lem_5421 hL.1 hk b).trans (hL.2 b)

private theorem aeval_eq_of_mvpoly_lem {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = aux_sym_636 c x f := rfl

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_1021 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem aux_lem_11801 : auxDef_1600 := by
  intro aux_sym_9614 G G' hL aux_sym_8186 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_step_55180 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, aux_sym_9596, h_step_7856, hvs, aux_sym_6193, hcomplete, hdl, hW, h_step_16731, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB h_step_55180 hξ
  choose node perm hπ using hfr
  let E : AuxNs1828 := AuxNs1828.mk X.K τ y hS.indep
  have h_step_44323 : aux_sym_7037.AuxNs32.AuxNs2804 G := aux_sym_8186.1
  have aux_sym_1762 : aux_sym_7037.AuxNs32.aux_sym_309 G := aux_sym_8186.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (aux_sym_636 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let h_step_282 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let h_step_15126 : Finset X.K := Finset.univ.image fun β => aux_sym_7846 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_282 ∪ h_step_15126
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => aux_le_lem_5421 hG hk g
  have aux_sym_6804 := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at aux_sym_6804 hN1
  have hinv : aux_sym_9536 (G (G g)) y (aux_sym_636 c X.T 𝓜.dl)⁻¹ := by
    refine (aux_sym_1762 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, aux_sym_413 _, aux_sym_9596.2.1, by rw [aeval_eq_of_mvpoly_lem]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact aux_sym_10705 (hS.size.1 j) (aux_sym_5016 hG g)
      · exact aux_sym_10705 (hS.size.2.2 i) (aux_sym_5016 hG g)
    · rw [aeval_eq_of_mvpoly_lem, aeval_eq_of_mvpoly_lem, map_one, mul_inv_cancel₀ hdl]
  have h_step_4656 : ∀ β, aux_sym_9536 (G^[3] g) y (aux_sym_7846 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.aux_sym_4184 (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases aux_sym_3756 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact aux_sym_10705 (h_step_44323 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : aux_sym_7846 X.D (ξ β) = -(v (𝓜.aux_sym_4184 (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (h_step_44323 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (h_step_44323 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, aux_sym_9536 (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, h_step_282, h_step_15126, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact aux_sym_10705 (hS.size.1 j) aux_sym_6804
    · exact aux_sym_10705 (hS.size.2.2 i) aux_sym_6804
    · exact aux_sym_10705 h_step_7856 hN1
    · exact aux_sym_10705 hinv (by simpa using hN2)
    · exact aux_sym_10705 (hvs f) hN1
    · exact aux_sym_10705 (h_step_55180 p.1 p.2) aux_sym_6804
    · exact h_step_4656 β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : h_step_282.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : h_step_15126.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_282) h_step_15126
    have aux_sym_2424 := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) h_step_282
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := aux_sym_9596.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (aux_sym_5016 hG g)) (hsg.trans (aux_sym_5016 hG g))
    have h_step_47354 := aux_sym_5016 hG g
    have hsq := aux_le_lem_9836 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ h_step_282 ∪ h_step_15126).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (aux_le_lem_6721 hL (by norm_num) g),
    fun x hx => aux_sym_10705 (hsize x hx) (aux_le_lem_6721 hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_step_15598 h_step_23322 a b hsum
  have h_step_31993 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast aux_sym_5016 hG g₁
  have aux_sym_6035 : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have aux_sym_5513 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right h_step_31993 aux_sym_6035.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (aux_decl_31 c) (G g₁) δ C hs aux_sym_6193 hcomplete
    (aux_lem_33018 aux_sym_9596 (hG.1 hg₁)) aux_sym_5513 (hC.trans h_step_31993)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have h_step_34892 : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := aux_le_lem_9836 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := aux_sym_5016 hG g₂
      nlinarith
    have h3 := aux_le_lem_6721 hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have h_step_22640 : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have h_step_22850 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_34892) h_step_22640.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have aux_sym_4395 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have h_step_55331 : (aux_sym_636 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have aux_sym_6589 : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have h_step_32148 : ∀ β, aux_sym_7846 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, h_step_15126])
  obtain ⟨h_step_51075, h_step_41170⟩ := eq_of_mvpoly_lem_206 z c X.T hc hT 𝓜.dl
  have h_step_39661 : aux_sym_636 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_41170]
    intro h0
    have h1 := aux_lem_585 z h_step_51075 h_step_55331
    rw [mul_inv_cancel₀ hdl, aux_lem_319, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_step_32556 : AuxNs1139 (aux_decl_31 c) (z.val ∘ c) := by
    intro f hf
    rw [← (aux_sym_10227 z c hc f).2, (RingHom.mem_ker).1 hf, aux_sym_290]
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
      rw [← aux_lem_585 z (aux_sym_6589 _) (h_step_32148 β), h1, aux_lem_319]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← aux_eq_lem_77 z (h_step_32148 β), ← aux_lem_585 z (aux_sym_6589 _) (neg_mem (h_step_32148 β)), h1, aux_lem_319]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = p (z.val (aux_sym_7846 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have h_step_27496 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = p (z.val (aux_sym_7846 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_22806 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = p (z.val (aux_sym_7846 X.D (ξ β))) := fun p β => hw p.1 β
  have h_step_28198 : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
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
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [h_step_22806]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_step_28198 p (b p)).1 h1) h2
      · exact absurd ((h_step_28198 p (b p)).2 h2) h1
      · rfl
  have h_step_19785 := ((aux_sym_9614 F).2 (G' g₂))
  have h_step_18584 : numberFieldFinrankLogDef_10 (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((aux_sym_9614 F).2 (G (G g₁ + g₂))).2.2 (G' g₂) h_step_34892).trans
      (aux_le_lem_1021 h_step_22640.le (by linarith [h_step_19785.1]) h_step_22850 (by rw [← h_step_19785.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) h_step_18584 h_step_32556
    (fun j => aux_le_lem_1021 h_step_22640.le (aux_sym_6339 _) h_step_22850 (h_step_15598 j)) (h_step_23322 _ (by simp [𝒢, A₃]))
    (fun f => h_step_23322 _ (by simp [𝒢, A₄])) h_step_39661 hW' h_step_44318 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine aux_lem_22205 hrel (he.trans ?_)
  have h2 := aux_le_lem_6721 hL (k := 2) (by norm_num) g₁
  simpa using h2

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
