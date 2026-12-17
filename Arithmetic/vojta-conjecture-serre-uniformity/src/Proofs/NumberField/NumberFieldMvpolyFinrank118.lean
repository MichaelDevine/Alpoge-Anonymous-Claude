import Proofs.General.LogLe28
import Proofs.NumberField.NumberFieldDerivationMvpoly8

noncomputable section
namespace aux_sym_5167.AuxNs2703
open NumberField Module Height MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open aux_sym_5167.V.AuxNs1303.AuxNs4190 (numberFieldDerivationSubfieldDef)

namespace AuxNs6695

private theorem of_mvpoly_lem_13 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 2 b P) : aux_sym_388 b P :=
  ⟨h.1, h.2⟩

private theorem aux_lem_2953 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : aux_sym_388 g P) :
    aux_sym_270 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_lem_7501 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6589⟩

private theorem aux_lem_31877 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, aux_sym_9536 g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, aux_sym_6647⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact aux_sym_6647
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem aux_ne_zero_lem_90 {k : Type} [Field k] {V : AuxNs4790 k} {D : V.AuxNs84}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.auxDef_9563 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem of_number_field_lem_56 {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : aux_sym_9762 F} {ℓ : ℝ} (hΦ : 𝒢.numberFieldNormLogDef_9 Φ N w ℓ) : 𝒢.numberFieldNormLogDef_9 Ψ N w ℓ := by
  obtain ⟨u, hu, aux_sym_5952, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), aux_sym_5952, hle⟩

private theorem aux_le_lem_8524 {h_step_17241 aux_sym_2504 H Y S B E d aux_sym_9989 C1 aux_sym_3388 g : ℝ} (hsum : aux_sym_2504 = h_step_17241) (h_step_2030 : aux_sym_2504 ≤ 1 / B * H + E + 2 * d * aux_sym_9989)
    (hH : H ≤ S * (Y + d * C1)) (h_step_8519 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * aux_sym_9989 + C1 ≤ aux_sym_3388) (aux_sym_9197 : 0 ≤ C1) : h_step_17241 ≤ 1 / (g + 1) * Y + (E + d * aux_sym_3388) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_step_16762 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd aux_sym_9197]
  have h3 : d * (2 * aux_sym_9989 + C1) ≤ d * aux_sym_3388 := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith


variable {F : Type} [Field F] [NumberField F]

open Classical in
def normLogFinsetDef_2 {ι : Type} (κ : ι → F) (φ : F) (b : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (x : T → ℝ) (w : aux_sym_9762 F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem norm_log_of_finset_lem (hPL : AuxNs1230) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (x : T → ℝ) :
    (normLogFinsetDef_2 κ φ b T x).support.Finite ∧ ∑ᶠ w, normLogFinsetDef_2 κ φ b T x w =
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : aux_sym_9762 F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : aux_sym_9762 F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : aux_sym_9762 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have aux_sym_2202 : ∀ w, normLogFinsetDef_2 κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have aux_sym_2075 : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [aux_sym_2075, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [normLogFinsetDef_2, hl, hX, hw, ↓reduceDIte]
    · simp only [normLogFinsetDef_2, hl, hX, hw, ↓reduceDIte]
  have h_step_31492 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_step_275 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have h_step_35875 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_31492 w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (h_step_275.union hBf).subset (Function.support_add _ _)
  have heq : normLogFinsetDef_2 κ φ b T x = fun w => A w + B w + X w := funext aux_sym_2202
  refine ⟨heq ▸ (hAB.union h_step_35875).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_31492 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB h_step_35875, finsum_add_distrib h_step_275 hBf, hsB, hXs, add_zero]

private theorem aux_lem_29005 (hPL : AuxNs1230) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : aux_sym_9762 F} {ℓ : ℝ} (hΦ : 𝒢.numberFieldNormLogDef_9 Φ N w ℓ) : 𝒢.numberFieldNormLogDef_9 Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, aux_sym_5952, hle⟩ := hΦ
  refine ⟨u, hu, aux_sym_5952, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end AuxNs6695

open AuxNs6695 in
theorem aux_lem_29325 : AuxNs6695 := by
  intro hPL h_step_35767 h_step_18731 hLP h_step_1720 hSR hCe hBC h_step_21776 h_step_14151 hCF hPG e err h_step_52251
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨h_step_34063, h_step_18945, h_step_17358, h_step_21305⟩ := aux_le_lem_1576 g
  have h_step_19164 : ∀ m' ≤ g, (size (aux_sym_217 g) + 2) ^ (m' + 3) ≤ auxDef_13656 g := fun m' hm' => aux_le_lem_5395 hm'
  have hframe := aux_le_lem_9617 g n
  have h_step_31285 := aux_le_lem_6501 g n
  have h_step_41482 : ∀ s' x, s' ≤ g → x ≤ 2 ^ auxDef_13656 g → s' + x ≤ aux_decl_128 g := fun _ _ h1 h2 => aux_le_lem_1535 h1 h2
  have h_step_52239 : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ aux_decl_128 g := fun _ _ h1 h2 => aux_le_lem_7301 h1 h2
  have h_step_44231 := aux_sym_2127 g n
  have h_step_2469 := aux_le_lem_8126 g
  have hN : aux_sym_7170 1 (size (g + 1 + aux_sym_4185 (g + 1) 5)) = auxDef_14163 g := rfl
  unfold aux_sym_9147
  generalize aux_sym_217 g = L₁ at hCF h_step_18945 h_step_21305 h_step_19164 hframe h_step_2469
  generalize auxDef_13656 g = β₁ at h_step_19164 h_step_31285 h_step_41482
  generalize logDef_55 g n = β₀ at hframe h_step_31285 h_step_44231 ⊢
  generalize aux_decl_128 g = a₂ at h_step_34063 h_step_18945 h_step_17358 h_step_41482 h_step_52239 ⊢
  generalize auxDef_14163 g = N₁ at hN ⊢
  by_cases hx : aux_sym_6190 (e g β₀ (finrank ℚ F) + size (a₂ + aux_sym_4185 a₂ 3)) (P.aux_sym_42 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have h_step_11257 : aux_sym_4185 a₂ 0 ≤ aux_sym_4185 a₂ 3 := aux_le_lem_2441 _ (by norm_num)
  have h_step_47914 : g ≤ size (g + 1) := (Nat.le_succ g).trans (aux_le_lem_131 _)
  obtain ⟨h_step_25701, aux_sym_1508, aux_sym_2511⟩ := h_step_35767 k V 𝒜.τ 𝒜.independent
  have hτ := aux_lem_31877 𝒜.independent h_step_25701
  obtain ⟨z, aux_sym_6080, h_step_19002, h_step_14741, h_step_12750⟩ := hLP k V F P
  have h_step_42559 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_step_19002 _).2 (((𝒜.aux_sym_9165 i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := numberFieldDerivationSubfieldDef 𝒜 aux_sym_1508 aux_sym_2511 hτ z h_step_14741 h_step_12750 fun i => h_step_42559 0 (𝒜.base i)
  have aux_sym_1515 : z.val ∘ 𝒢.T = P.aux_sym_42 ∘ 𝒜.τ := by
    rw [aux_sym_6080]
    rfl
  have h_step_51701 : ¬ aux_sym_6190 (size (a₂ + aux_sym_4185 a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (aux_lem_7501 (by omega) (aux_sym_1515 ▸ h'))
  have h_step_39329 : ¬ aux_sym_6190 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (aux_lem_7501 (by omega) (aux_sym_1515 ▸ h'))
  have h_step_14730 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + aux_sym_4185 a' k' ≤ a₂ + aux_sym_4185 a₂ 3 →
      𝒢.AuxNs1374 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_step_51701 ⟨H, hH,
      ⟨(of_mvpoly_lem_13 hs).1.trans (aux_sym_7553 h3), (of_mvpoly_lem_13 hs).2.trans
        (Nat.pow_le_pow_right two_pos (aux_sym_7553 h3))⟩, h0⟩⟩
  have h_step_12408 : ∀ k', k' ≤ 4 → 𝒢.AuxNs1374 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_step_14730 _ _ _ (by omega) le_rfl (by have := aux_le_lem_2441 (g + 1) hk'; omega)
  have h_step_24145 : 𝒢.AuxNs1374 (g + 1) 2 L₁ 3 := h_step_14730 _ _ _ (by omega) (by omega) (by omega)
  have h_step_38731 : 𝒢.AuxNs1374 a₂ 2 a₂ 3 := h_step_14730 _ _ _ (by omega) le_rfl le_rfl
  have h_step_21030 : 𝒢.AuxNs1374 a₂ 2 a₂ 0 := h_step_14730 _ _ _ (by omega) le_rfl (by omega)
  have aux_sym_2965 : ∀ f, aux_sym_9536 g 𝒜.τ f → AuxNs302 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, aux_lem_2953 h_step_47914 hb, h0⟩
  have h_step_40682 : ∀ i j, 𝒢.aux_sym_8954 2 (g + 1) (𝒜.t i j) := fun i j => ⟨h_step_42559 i j, aux_sym_2965 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, aux_sym_9536 g 𝒜.τ f → 𝒢.aux_sym_8954 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (h_step_12408 3 (by norm_num)) (h_step_40682 0) 𝒜.aux_sym_9916 f (aux_sym_2965 f hf)
  have aux_sym_8159 := fun L => (h_step_18731 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have aux_sym_2075 : ∀ x y : V.K, 𝒢.aux_sym_8954 2 (g + 1) x → 𝒢.aux_sym_8954 2 (g + 1) y → y ≠ 0 →
      𝒢.aux_sym_8954 2 (g + 2 + aux_sym_4185 (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨aux_sym_8036, hyi⟩ := (h_step_18731 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (h_step_12408 0 (by norm_num)) hy
    have hx2 : 𝒢.aux_sym_8954 2 (g + 2) x := 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) hx'
    have hmul := aux_lem_30819 𝒢 (aux_sym_8159 (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (aux_lem_585 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := aux_lem_319 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, aux_sym_8036 hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := aux_lem_585 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have aux_sym_3753 : ∀ i j, 𝒢.aux_sym_8954 2 (g + 1 + aux_sym_4185 (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
    have h1 := (aux_sym_8159 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_step_40682 i j)
      (of_mvpoly_lem_289 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (aux_lem_7021 le_rfl 1 (by norm_num)) (mvpoly_lem_35 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | aux_sym_9536 (size L₁) 𝒜.τ f} with hΦ
  have aux_sym_4296 := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := aux_sym_4296.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact h_step_19164 V.dim (by omega)))
  have h_step_16668 : ∀ f, aux_sym_9536 g 𝒜.τ f → f ∈ Φ := fun f hf => aux_lem_7501 h_step_2469 hf
  have h_step_12345 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := aux_sym_3753 i j
    exact aux_lem_7501 (aux_sym_7553 h_step_21305) ⟨H, hH, of_mvpoly_lem_13 hs, h0⟩
  have h_step_53094 : ∀ u ∈ Φ, 𝒢.aux_sym_8954 2 L₁ u := fun u hu => by
    have hu' : aux_sym_9536 (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) h_step_24145
      (fun l => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_40682 0 l)) 𝒜.aux_sym_9916 u
      ⟨H, hH, aux_lem_2953 le_rfl hb, h0⟩
  rcases h_step_52251 F 𝒢 g (g + 1) L₁ β₀ aux_sym_4296.1.toFinset (show V.dim ≤ g by omega) h_step_24145 hframe
      ((Set.ncard_eq_toFinset_card Φ aux_sym_4296.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos h_step_31285)))
      (fun u hu => h_step_53094 u (aux_sym_4296.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex h_step_39329
  have h_step_53696 := h_step_1720 k V q s 𝒜 aux_sym_1508 aux_sym_2511
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (h_step_12408 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_step_40682 i j⟩) h_step_53696.1
  rw [hN] at hbc
  have hb1 : ∀ (w : aux_sym_9762 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_step_6270 : ∀ (w : aux_sym_9762 F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← aux_sym_6080]
      exact hi j
    rw [aux_sym_6080]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have h_step_51646 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_step_28942 := h_step_14151 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (h_step_12408 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_step_40682 i j) (fun i => ⟨aux_ne_zero_lem_90 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_step_51646
    (fun i O hO l => (h_step_53696.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    h_step_6270
  rw [← aux_sym_6080]
  have h_step_1004 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_step_18868 : ∀ i, κ i ≠ 0 := fun i => aux_ne_zero_lem_90 ⟨P.pt, hP i⟩ (hκ i).1
  have h_step_49562 : ∀ f : V.K, aux_sym_9536 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf aux_sym_706 =>
    ((h_step_18731 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (h_step_12408 0 (by norm_num)) (hreg f hf)).1 aux_sym_706
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.aux_sym_4393 with h_step_5469
  obtain ⟨hfin, h_step_36914⟩ := norm_log_of_finset_lem hPL (fun i => z.val (κ i)) (fun i => h_step_49562 _ (hκ i).2 (h_step_18868 i))
    (z.val φ) (h_step_49562 _ hφ h_step_1004) b T x
  have key := hgf (aux_sym_7170 N₁ (size (a₂ + aux_sym_4185 a₂ 4)) *
      (N₁ ^ (g + 1) * aux_sym_7170 N₁ (size (a₂ + aux_sym_4185 a₂ 5))))
    (normLogFinsetDef_2 (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine of_number_field_lem_56 (Φ := Φ) (fun u hu => aux_sym_4296.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := aux_sym_2075 (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_step_1004
      by_cases hw : w ∈ T
      · have h_step_10580 := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 aux_sym_1508 K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ aux_sym_2511 hK hφ (hκ _) h_step_10580.1 h_step_10580.2.1 h_step_10580.2.2.1 h_step_10580.2.2.2.1 h_step_10580.2.2.2.2
        have aux_sym_8343 := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ h_step_21030 aux_sym_4296.1 (h_step_41482 _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_53094 u hu))
          (fun i => h_step_16668 _ (h𝒜.2 _ i)) (h_step_16668 _ hφ) (h_step_16668 _ (hκ _).2)
          (fun i => ⟨h_step_16668 _ (h_step_10580.2.2.2.2 i).1, h_step_16668 _ (h_step_10580.2.2.2.2 i).2⟩) hpf (h_step_6270 w)
        have h_step_12338 : normLogFinsetDef_2 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.aux_sym_4393) := by
          simp only [normLogFinsetDef_2, hw, ↓reduceDIte, h_step_5469]
        rw [h_step_12338]
        exact aux_lem_29005 hPL (dvd_mul_right _ _) aux_sym_8343
      · have aux_sym_8343 := (h_step_21776 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ h_step_38731
          (fun j => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_40682 _ j))
          (𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) hq) (h_step_6270 w)).2
          (h_step_52239 s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((h_step_53696.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have h_step_12338 : normLogFinsetDef_2 (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [normLogFinsetDef_2, hw, ↓reduceDIte, hqv, add_zero]
        rw [h_step_12338]
        refine aux_lem_29005 hPL ?_ (of_number_field_lem_56 (fun u hu => ?_) aux_sym_8343)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact h_step_16668 _ (h𝒜.2 _ i)
          · exact h_step_12345 _ i)
  have h_step_8519 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := aux_lt_lem_477 (g + 1 + aux_sym_4185 (g + 1) 3)
  have hSB := h_step_44231
  generalize size (g + 1 + aux_sym_4185 (g + 1) 3) = S at h_step_28942 hS hSB
  generalize aux_sym_7170 N₁ (size (g + 1 + aux_sym_4185 (g + 1) 5)) = N₃ at h_step_28942 ⊢
  generalize aux_sym_7170 N₁ (size (a₂ + aux_sym_4185 a₂ 4)) *
      (N₁ ^ (g + 1) * aux_sym_7170 N₁ (size (a₂ + aux_sym_4185 a₂ 5))) = N₂ at key ⊢
  have aux_sym_9197 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact aux_le_lem_8524 h_step_36914 key h_step_28942 h_step_8519 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC aux_sym_9197

end aux_sym_5167.AuxNs2703
