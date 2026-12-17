module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V.AuxNs6735
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem aux_sym_3933 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem aux_le_lem_9836 (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (aux_sym_3933 hG _).le

private theorem aux_le_lem_9295 (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (aux_le_lem_5421 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem aux_le_lem_2277 (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (aux_le_lem_5421 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem aux_le_lem_9409 (hG : aux_sym_8606 G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := aux_le_lem_9836 hG (G b)
  have h2 := hG.1 h
  have h3 := aux_sym_3933 hG b
  nlinarith

end Bounds

section AuxNs6858

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 a P) : aux_sym_388 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : AuxNs4315 a q) : AuxNs4315 b q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, h0⟩

private theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : AuxNs400 γ s Φ B} (hM : AuxNs4843 a 𝓜) : AuxNs4843 b 𝓜 :=
  ⟨hM.1.trans h, aux_sym_6714 h hM.2.1, of_mvpoly_poly_lem_7 h hM.2.2.1,
    fun f => of_mvpoly_poly_lem_7 h (hM.2.2.2.1 f), fun β => aux_sym_6714 h (hM.2.2.2.2 β)⟩

private theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : mvpolyDef_257 a r t) : mvpolyDef_257 b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem aeval_eq_of_mvpoly_lem_56 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = aux_sym_636 c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end AuxNs6858

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem aux_le_lem_1021 {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (aux_sym_5952 : b * x ≤ J) : x ≤ ρ * J := by
  have h_step_22640 : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) h_step_22640) hx,
    mul_le_mul_of_nonneg_left aux_sym_5952 h_step_22640]

theorem aux_lem_11801 : auxDef_1600 := by
  intro G G' hGG' aux_sym_8186 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ h_step_42791
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, aux_sym_7917, aux_sym_4395, aux_sym_6589, aux_sym_6193, hcomplete, hdl, hW, h_step_16731, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ h_step_42791
  choose node perm hπ using hfr
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := aux_sym_3933 hG g
  have hg1 := aux_sym_3933 hG (G g)
  have hg2 := aux_sym_3933 hG (G (G g))
  have h_step_4656 : ∀ β, aux_sym_7846 X.D (ξ β) = (v (𝓜.aux_sym_4184 (node β)))⁻¹ ∨
      aux_sym_7846 X.D (ξ β) = -(v (𝓜.aux_sym_4184 (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases aux_sym_3756 X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have h_step_3985 : aux_sym_9536 (G (G g)) y (aux_sym_636 c X.T 𝓜.dl)⁻¹ := by
    refine (aux_sym_8186.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, aux_sym_413 _, aux_sym_7917.2.1, by rwa [aeval_eq_of_mvpoly_lem_56], ?_⟩
    · rcases l with j | i
      · exact aux_sym_10705 hg0.le (hS.size.1 j)
      · exact aux_sym_10705 hg0.le (hS.size.2.2 i)
    · rw [aeval_eq_of_mvpoly_lem_56, map_one, mul_inv_cancel₀ hdl]
  have h_step_40564 : ∀ β, aux_sym_9536 (G (G (G g))) y (aux_sym_7846 X.D (ξ β)) := by
    intro β
    have hi := (aux_sym_8186.1 E (G g) _ _ (aux_sym_6589 (𝓜.aux_sym_4184 (node β))) (aux_sym_6589 (𝓜.aux_sym_4184 (node β)))).2.2.2.1
    rcases h_step_4656 β with h | h <;> rw [h]
    · exact aux_sym_10705 hg2.le hi
    · exact (aux_sym_8186.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (aux_sym_636 c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => aux_sym_7846 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := aux_sym_7917.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have aux_sym_1323 := aux_le_lem_9836 hG g
    have aux_sym_1492 := aux_le_lem_9836 hG (G g)
    have aux_sym_4257 := aux_le_lem_2277 hGG' g
    nlinarith
  have aux_sym_10764 : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → aux_sym_9536 a y x → aux_sym_9536 (G' g) y x :=
    fun h hx => aux_sym_10705 (h.trans (aux_le_lem_9295 hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, aux_sym_9536 (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact aux_sym_10764 (by omega) (hS.size.1 j)
    · exact aux_sym_10764 (by omega) (hS.size.2.2 i)
    · cases t
      · exact aux_sym_10764 (by omega) h_step_3985
      · exact aux_sym_10764 (by omega) aux_sym_4395
    · exact aux_sym_10764 (by omega) (aux_sym_6589 f)
    · exact aux_sym_10764 (by omega) (hξ β i)
    · exact aux_sym_10764 le_rfl (h_step_40564 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_step_15598 h_step_13351 a b hsum =>
    ?_⟩
  have aux_sym_6035 : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have h_step_2695 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (aux_decl_31 c) (G g + g₁) δ C hs aux_sym_6193 hcomplete
    (aux_lem_33018 (by omega) aux_sym_7917) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have h_step_16697 : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx aux_sym_5952 =>
    aux_le_lem_1021 hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (aux_le_lem_9409 hG (by omega : g ≤ g₂)).trans (aux_le_lem_9295 hGG' g₂)) aux_sym_5952
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have h_step_13310 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (aux_sym_636 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have h_step_3190 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, aux_sym_7846 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨h_step_51075, h_step_41170⟩ := eq_of_mvpoly_lem_206 z c X.T hc hT 𝓜.dl
  have h_step_39661 : aux_sym_636 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_41170]
    intro h0
    have h1 := aux_lem_585 z h_step_51075 hinv
    rw [mul_inv_cancel₀ hdl, aux_lem_319, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_step_32556 : AuxNs1139 (aux_decl_31 c) (z.val ∘ c) := by
    intro f hf
    rw [← (aux_sym_10227 z c hc f).2, (RingHom.mem_ker).1 hf, aux_sym_290]
  have hW' : mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eq_of_mvpoly_poly_lem_22 z c X.T hc hT ϑ h_step_13310 𝓜.W).2, hW, aux_sym_290]
  have h_step_44318 : ∀ f, aux_sym_636 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_step_41170, ← (eq_of_mvpoly_poly_lem_22 z c X.T hc hT ϑ h_step_13310 (𝓜.el f)).2, ← h_step_16731 f, Function.comp_apply,
      aux_lem_585 z h_step_51075 (h_step_3190 f)]
  have hj : ∀ β, (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = z.val (aux_sym_7846 X.D (ξ β)) ∨
      (z.val (v (𝓜.aux_sym_4184 (node β))))⁻¹ = -z.val (aux_sym_7846 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases aux_sym_3756 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← aux_lem_585 z (h_step_3190 _) (hL β), h1, aux_lem_319]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← aux_eq_lem_77 z (hL β), ← aux_lem_585 z (h_step_3190 _) (neg_mem (hL β)), h1, aux_lem_319]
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
  have hsum' : aux_sym_5267 (fun β => (z.val (v (𝓜.aux_sym_4184 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  refine aux_lem_22205 (he.trans ((aux_le_lem_9409 hG hg₁).trans (aux_le_lem_9295 hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (h_step_16697 (log_le_lem_338 F) hdisc) h_step_32556 (fun j => h_step_16697 (aux_sym_6339 _) (h_step_15598 j))
    (h_step_13351 _ (hm (.inr (.inr (.inl true)))))
    (fun f => h_step_13351 _ (hm (.inr (.inr (.inr (.inl f)))))) h_step_39661 hW' h_step_44318 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end aux_sym_5167.V.aux_sym_7037.Field
