module
public import Proofs.PolynomialRings.FieldSized2
import Proofs.WittSubspace.ArtinGaloisNs3096ValuesPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem artin_galois_le_lem_1256 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem witt_subspace_le_lem_1242 (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (artin_galois_le_lem_1256 hG _).le

private theorem witt_subspace_le_lem_1168 (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem witt_subspace_le_lem_270 (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (combinatorics_graph_le_lem_1586 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem witt_subspace_le_lem_1182 (hG : CoreArithmeticNs3170 G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := witt_subspace_le_lem_1242 hG (G b)
  have h2 := hG.1 h
  have h3 := artin_galois_le_lem_1256 hG b
  nlinarith

end Bounds

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : PolynomialRingsNs1488 a q) : PolynomialRingsNs1488 b q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0⟩

private theorem witt_subspace_prop_lem_1018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ArtinGaloisNs80 γ s Φ B} (hM : PolynomialRingsNs1628 a 𝓜) : PolynomialRingsNs1628 b 𝓜 :=
  ⟨hM.1.trans h, witt_subspace_prop_of_mvpoly_poly_lem_190 h hM.2.1, witt_subspace_prop_of_mvpoly_poly_lem_18 h hM.2.2.1,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 h (hM.2.2.2.1 f), fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hM.2.2.2.2 β)⟩

private theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : IsMvpolyPolyExistsPred246 a r t) : IsMvpolyPolyExistsPred246 b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem witt_subspace_eq_of_mvpoly_poly_lem_122 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = abelianHeightsDef_36 c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end ConvexMeasureNs2232

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem witt_subspace_le_lem_108 {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (matrix_eq_zero_lem_168 : b * x ≤ J) : x ≤ ρ * J := by
  have h_lt_hyp_894 : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) h_lt_hyp_894) hx,
    mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_lt_hyp_894]

theorem witt_subspace_eq_lem_1226 : IsWittSubspaceEqPred168 := by
  intro G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ h_exists_hyp_344
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, supp_coeff_le_of_mvpoly_poly_lem_80, val_fld_2606, core_arithmetic_eq_lem_15176, tensorLiouvilleDef_128, hcomplete, hdl, hW, h_le_hyp_4608, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ h_exists_hyp_344
  choose node perm hπ using hfr
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := artin_galois_le_lem_1256 hG g
  have hg1 := artin_galois_le_lem_1256 hG (G g)
  have hg2 := artin_galois_le_lem_1256 hG (G (G g))
  have h_step_hyp_5298 : ∀ β, abelianHeightsDef_608 X.D (ξ β) = (v (𝓜.absDef_232 (node β)))⁻¹ ∨
      abelianHeightsDef_608 X.D (ξ β) = -(v (𝓜.absDef_232 (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases witt_subspace_eq_lem_1140 X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have h_step_hyp_4538 : AlgOfSize (G (G g)) y (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹ := by
    refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, mvpoly_poly_eq_lem_34 _, supp_coeff_le_of_mvpoly_poly_lem_80.2.1, by rwa [witt_subspace_eq_of_mvpoly_poly_lem_122], ?_⟩
    · rcases l with j | i
      · exact artin_galois_prop_lem_3028 hg0.le (hS.size.1 j)
      · exact artin_galois_prop_lem_3028 hg0.le (hS.size.2.2 i)
    · rw [witt_subspace_eq_of_mvpoly_poly_lem_122, map_one, mul_inv_cancel₀ hdl]
  have h_step_hyp_45948 : ∀ β, AlgOfSize (G (G (G g))) y (abelianHeightsDef_608 X.D (ξ β)) := by
    intro β
    have hi := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G g) _ _ (core_arithmetic_eq_lem_15176 (𝓜.absDef_232 (node β))) (core_arithmetic_eq_lem_15176 (𝓜.absDef_232 (node β)))).2.2.2.1
    rcases h_step_hyp_5298 β with h | h <;> rw [h]
    · exact artin_galois_prop_lem_3028 hg2.le hi
    · exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => abelianHeightsDef_608 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := supp_coeff_le_of_mvpoly_poly_lem_80.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have witt_subspace_eq_lem_336 := witt_subspace_le_lem_1242 hG g
    have core_arithmetic_exists_lem_182 := witt_subspace_le_lem_1242 hG (G g)
    have matrix_linear_ne_zero_lem_334 := witt_subspace_le_lem_270 hGG' g
    nlinarith
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → AlgOfSize a y x → AlgOfSize (G' g) y x :=
    fun h hx => artin_galois_prop_lem_3028 (h.trans (witt_subspace_le_lem_1168 hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, AlgOfSize (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hS.size.1 j)
    · exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hS.size.2.2 i)
    · cases t
      · exact mvpoly_poly_ideal_exists_lem_42 (by omega) h_step_hyp_4538
      · exact mvpoly_poly_ideal_exists_lem_42 (by omega) val_fld_2606
    · exact mvpoly_poly_ideal_exists_lem_42 (by omega) (core_arithmetic_eq_lem_15176 f)
    · exact mvpoly_poly_ideal_exists_lem_42 (by omega) (hξ β i)
    · exact mvpoly_poly_ideal_exists_lem_42 le_rfl (h_step_hyp_45948 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_step_hyp_17692 h_step_hyp_15120 a b hsum =>
    ?_⟩
  have prop_fld_1244 : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have h_le_hyp_724 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (primePrimeDef c) (G g + g₁) δ C hs tensorLiouvilleDef_128 hcomplete
    (witt_subspace_prop_lem_1018 (by omega) supp_coeff_le_of_mvpoly_poly_lem_80) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have h_le_hyp_4602 : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx matrix_eq_zero_lem_168 =>
    witt_subspace_le_lem_108 hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (witt_subspace_le_lem_1182 hG (by omega : g ≤ g₂)).trans (witt_subspace_le_lem_1168 hGG' g₂)) matrix_eq_zero_lem_168
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have h_mem_hyp_1068 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (abelianHeightsDef_36 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have h_det_lt_hyp_2 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, abelianHeightsDef_608 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨h_step_hyp_57706, h_step_hyp_46602⟩ := witt_subspace_mem_of_mvpoly_poly_lem_90 z c X.T hc hT 𝓜.dl
  have h_step_hyp_44926 : abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_step_hyp_46602]
    intro h0
    have h1 := artin_galois_mem_lem_24 z h_step_hyp_57706 hinv
    rw [mul_inv_cancel₀ hdl, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_hyp_278 : MatrixLinearNs402 (primePrimeDef c) (z.val ∘ c) := by
    intro f hf
    rw [← (mvpoly_poly_mem_lem_304 z c hc f).2, (RingHom.mem_ker).1 hf, artin_galois_eq_zero_lem_6]
  have hW' : mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (witt_subspace_mem_of_mvpoly_poly_lem_58 z c X.T hc hT ϑ h_mem_hyp_1068 𝓜.W).2, hW, artin_galois_eq_zero_lem_6]
  have h_step_hyp_50078 : ∀ f, abelianHeightsDef_36 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      mvpolyPolyDef_1352 (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_step_hyp_46602, ← (witt_subspace_mem_of_mvpoly_poly_lem_58 z c X.T hc hT ϑ h_mem_hyp_1068 (𝓜.el f)).2, ← h_le_hyp_4608 f, Function.comp_apply,
      artin_galois_mem_lem_24 z h_step_hyp_57706 (h_det_lt_hyp_2 f)]
  have hj : ∀ β, (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = z.val (abelianHeightsDef_608 X.D (ξ β)) ∨
      (z.val (v (𝓜.absDef_232 (node β))))⁻¹ = -z.val (abelianHeightsDef_608 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases witt_subspace_eq_lem_1140 X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← artin_galois_mem_lem_24 z (h_det_lt_hyp_2 _) (hL β), h1, tensor_liouville_eq_zero_lem_2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← artin_galois_mem_lem_6 z (hL β), ← artin_galois_mem_lem_24 z (h_det_lt_hyp_2 _) (neg_mem (hL β)), h1, tensor_liouville_eq_zero_lem_2]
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
  have hsum' : infPlaceFinPlaceDef_4 (fun β => (z.val (v (𝓜.absDef_232 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  refine abelian_heights_prop_lem_492 (he.trans ((witt_subspace_le_lem_1182 hG hg₁).trans (witt_subspace_le_lem_1168 hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (h_le_hyp_4602 (discr_log_abs_le_lem_16 F) hdisc) h_exists_hyp_278 (fun j => h_le_hyp_4602 (log_height_le_lem_88 _) (h_step_hyp_17692 j))
    (h_step_hyp_15120 _ (hm (.inr (.inr (.inl true)))))
    (fun f => h_step_hyp_15120 _ (hm (.inr (.inr (.inr (.inl f)))))) h_step_hyp_44926 hW' h_step_hyp_50078 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end Arithmetic2.V.EffectiveForm.Field
