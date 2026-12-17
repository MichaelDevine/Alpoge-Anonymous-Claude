import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.NumberField.NumberFieldFinrankNorm

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs4190
open NumberField Module Height MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_4157 (aux_sym_8097)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)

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

def numberFieldDerivationSubfieldDef {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s)
    (aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : aux_sym_5167.V.AuxStruct13 V.K F) (hloc : aux_sym_5167.V.AuxNs1934.AuxNs245 z)
    (h_step_43002 : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑aux_sym_1508
  dual i j := by
    rw [aux_sym_2511 j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  aux_sym_4111 := h_step_43002
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def logDef_105 {ι : Type} (κ : ι → F) (φ : F) (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (h : T → F)
    (w : aux_sym_9762 F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.aux_sym_4393 else 0

private theorem norm_log_of_finset_lem_2 (hPL : AuxNs1230) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : aux_sym_9762 F → ι) (T : Finset (aux_sym_9762 F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (logDef_105 κ φ c T h).support.Finite ∧ ∑ᶠ w, logDef_105 κ φ c T h w =
      (∑ᶠ w : aux_sym_9762 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.aux_sym_4393) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : aux_sym_9762 F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : aux_sym_9762 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : aux_sym_9762 F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.aux_sym_4393 else 0 with hC
  have aux_sym_2202 : ∀ w, logDef_105 κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [logDef_105, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [logDef_105, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have h_step_24152 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have h_step_275 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_24152 w (Finset.mem_coe.not.mp hT))
  have h_step_11925 : (Function.support fun w => -A w).Finite :=
    h_step_275.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (h_step_11925.union hBf).subset (Function.support_add _ _)
  have heq : logDef_105 κ φ c T h = fun w => -A w + B w - C w := funext aux_sym_2202
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib h_step_11925 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.aux_sym_4393) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_24152 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have h_step_53037 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.aux_sym_4393) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.aux_sym_4393) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, h_step_53037]
  ring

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

structure AuxNs4519 (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  aux_sym_7565 : aux_sym_7170 1 (size (g + 1 + aux_sym_4185 (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + aux_sym_4185 (g + 1) 4)
  size_le : size (L + aux_sym_4185 a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (aux_sym_4185 g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + aux_sym_4185 (g + 1) 4 + aux_sym_4185 (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + aux_sym_4185 (g + 1) 3) ≤ 2 ^ β
  aux_sym_1586 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * aux_sym_7170 N (size (L + aux_sym_4185 a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (aux_sym_7170 N (size (g + 1 + aux_sym_4185 (g + 1) 5)) : ℕ)) ≤ C

theorem aux_lem_18327 (hPL : AuxNs1230) (h_step_35767 : auxDef_13547) (h_step_18731 : derivationMvpolyLogDef) (hLP : AuxNs2760) (h_step_1720 : numberFieldDerivationDef_6)
    (hSR : intermediateFieldDef_73) (hCe : auxDef_3752) (h_step_25299 : auxDef_6119) (hBC : numberFieldNormDef_4) (h_step_21776 : numberFieldNormLogDef_10)
    (h_step_14151 : numberFieldFinrankNormDef) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h_step_52251 : numberFieldFinrankLogDef_77 e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, AuxNs4519 g j (β g j) (Z g) (B g) a L N) :
    AuxNs4761 (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, aux_sym_9303⟩ : ∃ L₁, L₁ = g + 1 + aux_sym_4185 (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : aux_sym_6190 (e g β₀ (finrank ℚ F) + Z₀) (P.aux_sym_42 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := aux_lt_lem_312 (g + 1) 1
  have h_step_50904 : 2 * aux_sym_4185 (g + 1) 1 ≤ aux_sym_4185 (g + 1) 2 := aux_le_lem_4508 (g + 1) 1
  have h_step_27012 : 2 * aux_sym_4185 (g + 1) 2 ≤ aux_sym_4185 (g + 1) 3 := aux_le_lem_4508 (g + 1) 2
  have h_step_43373 : 2 * aux_sym_4185 (g + 1) 3 ≤ aux_sym_4185 (g + 1) 4 := aux_le_lem_4508 (g + 1) 3
  have hrank := hn.rank
  have h_step_54811 := aux_le_lem_9842 3 hrank
  have hL2 := hn.level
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
  have h_step_51701 : ¬ aux_sym_6190 Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (aux_lem_7501 (by omega) (aux_sym_1515 ▸ h'))
  have h_step_39329 : ¬ aux_sym_6190 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (aux_lem_7501 (by omega) (aux_sym_1515 ▸ h'))
  have h_step_14730 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + aux_sym_4185 a' k' ≤ L₂ + aux_sym_4185 a₂ 3 → 𝒢.AuxNs1374 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_step_51701 ⟨H, hH,
      ⟨(of_mvpoly_lem_13 hs).1.trans ((aux_sym_7553 h3).trans hn.size_le), (of_mvpoly_lem_13 hs).2.trans
        (Nat.pow_le_pow_right two_pos ((aux_sym_7553 h3).trans hn.size_le))⟩, h0⟩⟩
  have h_step_12408 : ∀ k', k' ≤ 4 → 𝒢.AuxNs1374 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_step_14730 _ _ _ (by omega) le_rfl (by have := aux_le_lem_2441 (g + 1) hk'; omega)
  have hR1 : 𝒢.AuxNs1374 (g + 1) 2 L₁ 3 := h_step_14730 _ _ _ (by omega) (by omega) (by omega)
  have h_step_2433 : 𝒢.AuxNs1374 a₂ 2 L₂ 3 :=
    h_step_14730 _ _ _ (by omega) (by omega) (by omega)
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
  have h_step_47335 : ∀ x y : V.K, 𝒢.aux_sym_8954 2 (g + 2 + aux_sym_4185 (g + 1) 1) x → 𝒢.aux_sym_8954 2 (g + 1) y →
      𝒢.aux_sym_8954 2 (g + 2 + aux_sym_4185 (g + 1) 1 + aux_sym_4185 (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.aux_sym_8954 2 (g + 2 + aux_sym_4185 (g + 1) 1) y := 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) hy
    exact ⟨aux_lem_30819 𝒢 (aux_sym_8159 _) (by omega) (by omega) (by omega) le_rfl hx' hy2, aux_lem_585 z hx'.1 hy.1⟩
  have aux_sym_3753 : ∀ i j, 𝒢.aux_sym_8954 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
    have h1 := (aux_sym_8159 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_step_40682 i j)
      (of_mvpoly_lem_289 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (aux_lem_7021 le_rfl 1 (by norm_num)) (mvpoly_lem_35 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) h1
  have h_step_53696 := h_step_1720 k V q s 𝒜 aux_sym_1508 aux_sym_2511
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (h_step_12408 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_step_40682 i j⟩) h_step_53696.1
  rw [hn.aux_sym_7565] at hbc
  have hb1 : ∀ (w : aux_sym_9762 F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_step_6270 : ∀ (w : aux_sym_9762 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← aux_sym_6080]
      exact hi j
    rw [aux_sym_6080]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have h_step_51646 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_step_28942 := h_step_14151 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (h_step_12408 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_step_40682 i j) (fun i => ⟨aux_ne_zero_lem_90 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_step_51646
    (fun i O hO l => (h_step_53696.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ h_step_6270
  have aux_sym_4296 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have aux_sym_6822 : ∀ i f, aux_sym_9536 g 𝒜.τ f → (listDef_81 (⇑aux_sym_1508) (𝒜.t i) f).Finite ∧
      (listDef_81 (⇑aux_sym_1508) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ listDef_81 (⇑aux_sym_1508) (𝒜.t i) f, 𝒢.aux_sym_8954 2 L₁ u := fun i f hf =>
    aux_sym_9303 ▸ h_step_25299 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (h_step_12408 4 le_rfl) (by omega) (h_step_40682 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (listDef_81 (⇑aux_sym_1508) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ aux_sym_4296.1.toFinset.biUnion (fs i)
  have h_step_21371 : ∀ i f, aux_sym_9536 g 𝒜.τ f → ∀ u ∈ listDef_81 (⇑aux_sym_1508) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, aux_sym_4296.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (aux_sym_6822 i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have h_step_49995 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have h_step_35617 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have h_step_53094 : ∀ u ∈ Φ, 𝒢.aux_sym_8954 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_40682 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact aux_sym_3753 i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : aux_sym_9536 g 𝒜.τ f := aux_sym_4296.1.mem_toFinset.1 hf
      simp only [fs, (aux_sym_6822 i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (aux_sym_6822 i f hf').2.2 u hu
  have h_step_1457 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have aux_sym_11019 : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          aux_sym_4296.1.toFinset.biUnion (fs i)).card ≤ s + s + size (aux_sym_4185 g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : aux_sym_9536 g 𝒜.τ f := aux_sym_4296.1.mem_toFinset.1 hf
          simp only [fs, (aux_sym_6822 i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (aux_sym_6822 i f hf').1]
          exact (aux_sym_6822 i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ aux_sym_4296.1]
          exact Nat.mul_le_mul_right _ aux_sym_4296.2
    refine (Finset.sum_le_card_nsmul _ _ _ aux_sym_11019).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases h_step_52251 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [aux_sym_9303]; exact hn.frame) h_step_1457 h_step_53094 with hex | hgf
  · exact absurd hex h_step_39329
  rw [← aux_sym_6080]
  have h_step_1004 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_step_18868 : ∀ i, κ i ≠ 0 := fun i => aux_ne_zero_lem_90 ⟨P.pt, hP i⟩ (hκ i).1
  have aux_sym_8602 : ∀ w : T, h w ≠ 0 := fun w => aux_ne_zero_lem_90 ⟨P.pt, hP _⟩ (hD w).2.1
  have h_step_49562 : ∀ f : V.K, aux_sym_9536 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf aux_sym_706 =>
    ((h_step_18731 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (h_step_12408 0 (by norm_num)) (hreg f hf)).1 aux_sym_706
  obtain ⟨hfin, h_step_36914⟩ := norm_log_of_finset_lem_2 hPL (fun i => z.val (κ i)) (fun i => h_step_49562 _ (hκ i).2 (h_step_18868 i))
    (z.val φ) (h_step_49562 _ hφ h_step_1004) c T (fun w => z.val (h w)) (fun w => h_step_49562 _ (hD w).2.2 (aux_sym_8602 w))
  have aux_sym_9871 := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * aux_sym_7170 N₁ (size (L₂ + aux_sym_4185 a₂ 5)))
    (logDef_105 (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := aux_sym_2075 (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_step_1004
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := h_step_47335 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((h_step_53696.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := aux_sym_6822 (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have aux_sym_8343 := (h_step_21776 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ h_step_2433 (fun j => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_40682 _ j))
          (𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) hb) (h_step_6270 w)).1 _ hF.1 (aux_sym_9871 _ hF.2.1).1
          (fun u hu => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have h_step_12338 : logDef_105 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.aux_sym_4393 := by
          simp only [logDef_105, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [h_step_12338]
        exact of_number_field_lem_56 (fun u hu => h_step_21371 _ _ (hD ⟨w, hw⟩).2.2 u hu) aux_sym_8343
      · have aux_sym_8343 := (h_step_21776 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ h_step_2433 (fun j => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (h_step_40682 _ j))
          (𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) hq) (h_step_6270 w)).2 (aux_sym_9871 0 (Nat.zero_le _)).2
          ((h_step_53696.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have h_step_12338 : logDef_105 (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [logDef_105, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [h_step_12338]
        refine of_number_field_lem_56 (fun u hu => ?_) aux_sym_8343
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact h_step_49995 _ j
        · exact h_step_35617 _ j)
  have h_step_8519 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.aux_sym_1586 𝒢.s (show V.dim ≤ g by omega)
  have hS := aux_lt_lem_477 (g + 1 + aux_sym_4185 (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + aux_sym_4185 (g + 1) 3) = S at h_step_28942 hS hSB
  generalize aux_sym_7170 N₁ (size (g + 1 + aux_sym_4185 (g + 1) 5)) = N₃ at h_step_28942 hC
  generalize N₁ ^ (𝒢.s + 1) * aux_sym_7170 N₁ (size (L₂ + aux_sym_4185 a₂ 5)) = N₂ at key hC
  have aux_sym_9197 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact aux_le_lem_8524 h_step_36914 key h_step_28942 h_step_8519 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC aux_sym_9197

end aux_sym_5167.V.AuxNs1303.AuxNs4190
