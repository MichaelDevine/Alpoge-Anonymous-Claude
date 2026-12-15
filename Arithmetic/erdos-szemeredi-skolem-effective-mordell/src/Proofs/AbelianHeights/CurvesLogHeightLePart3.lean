module
public import Proofs.PolynomialRings.CurvesMatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

private lemma log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma artin_galois_prop_lem_2202 {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : DegreeLe P g₁)
    (hg : g₁ ≤ g₂) : DegreeLe P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma artin_galois_prop_lem_2054 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : CoreArithmeticNs42 F t y g₁ H f) (hg : g₁ ≤ g₂) : CoreArithmeticNs42 F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, artin_galois_prop_lem_2202 hA hg, h_step_hyp_16512.trans hg, h1, h2, h3⟩

private lemma core_arithmetic_le_lem_6308 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : CoreArithmeticNs62 L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : ConvexMeasurePermNs D z S Ξ E) (hE : E ≤ E') : ConvexMeasurePermNs D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma abelian_heights_le_lem_1040 {G : ℕ → ℕ} (h_step_hyp_30772 : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := h_step_hyp_30772 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (h_step_hyp_16020 i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma ncard_lt_lem_10 {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma log_height_finrank_sum_le_lem_12 {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have core_arithmetic_exists_lem_828 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have diff_on_diff_exists_lem_8 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [diff_on_diff_exists_lem_8, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem abelian_heights_eq_lem_172 : IsPolynomialRingsEqPred1336 := by
  intro h_step_hyp_30772 h_step_hyp_40166 h_step_hyp_30654 h_le_hyp_12802 h_step_hyp_3730 h_step_hyp_21892 h_subset_hyp_122 h_step_hyp_336 h_step_hyp_30488 G G' h_step_hyp_58680 h_step_hyp_21180
  obtain ⟨hG, hGG'⟩ := h_step_hyp_58680
  have hBS := h_step_hyp_3730 h_subset_hyp_122 h_step_hyp_30772 h_step_hyp_30488 h_le_hyp_12802 G hG h_step_hyp_21180
  have h_mem_hyp_672 := h_step_hyp_21892 h_subset_hyp_122 h_step_hyp_30772 G hG h_step_hyp_21180
  have h_eq_hyp_8168 := h_step_hyp_30654 h_step_hyp_40166
  intro N Q err h_step_hyp_48964 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T absDef_164 h_step_hyp_24056 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622 hq
    h_card_hyp_26 hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, h_step_hyp_48132, h_step_hyp_8382, h_step_hyp_14136, h_card_le_hyp_118, hB, h_step_hyp_20072⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S absDef_164 h_step_hyp_24056 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622 h_card_hyp_26 hΦ h𝒰 hS
  obtain ⟨h_eq_hyp_5498, h2, h_card_hyp_132⟩ := abelian_heights_le_lem_1040 h_step_hyp_30772 hG g (N g')
  have h_step_hyp_8576 : G^[40] g ≤ g' := h_eq_hyp_5498.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {coreArithmeticDef_584 | ∃ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ ArtinGaloisStruct94 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      IsMatrixLinearEqZeroPred40 ρ c coreArithmeticDef_584.1 coreArithmeticDef_584.2 ∧ (∀ i, coreArithmeticDef_584.1 (.inl i) = value_2 (x i) t) ∧
      (∀ u ∈ 𝒰, coreArithmeticDef_584.1 (.inr (co u)) = z.val u ∧
        ∀ s, coreArithmeticDef_584.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (coreArithmeticDef_584.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y)))}
  have h_step_hyp_10650 : ConvexMeasureNs58 (N g') T' := by
    intro R h_step_hyp_14068 h_deg_hyp_20
    have h_step_hyp_44922 : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      ncard_lt_lem_10 hT h_card_le_hyp_118 (h_card_hyp_132.trans (hGG' _))
    obtain ⟨x, h_step_hyp_16180, h_step_hyp_27572, hxR⟩ := h_mem_hyp_672 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) absDef_164
      (artin_galois_prop_lem_2202 IsPolyCoeffNatDegLePred6 (Nat.le_add_right _ _)) (by omega)
      (fun f => artin_galois_prop_lem_2054 (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(h_step_hyp_14136 h hh).1.trans (Nat.le_add_left _ _), (h_step_hyp_14136 h hh).2⟩) h_step_hyp_14068 h_deg_hyp_20 h_step_hyp_44922
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (h_step_hyp_16180 i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := h_step_hyp_336 F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨h_step_hyp_15888, p, v, hV, matrix_linear_exists_lem_288, h_step_hyp_45734, h_step_hyp_51170⟩ := h_step_hyp_20072 x z (fun i => (h_step_hyp_16180 i).2) hz h_step_hyp_27572
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(h_step_hyp_16180 i).1, (h_step_hyp_16180 i).2⟩, hz, h_step_hyp_15888, hV, matrix_linear_exists_lem_288, h_step_hyp_45734, h_step_hyp_51170⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => value_2 (x i) t := funext matrix_linear_exists_lem_288
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, h_step_hyp_25154, h_step_hyp_47216⟩ := h_step_hyp_48964 g' Z M ν ρ (hcard.trans h_step_hyp_8576)
    (fun i => (h_step_hyp_30488 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 h_step_hyp_8576 (hρ i)) F hQ c T'
    (fun coreArithmeticDef_584 h_step_hyp_45388 => by obtain ⟨x, z, -, -, -, hV, -⟩ := h_step_hyp_45388; exact hV) h_step_hyp_10650
  obtain ⟨x, z, h_step_hyp_52634, hz, h_step_hyp_15888, -, matrix_linear_exists_lem_288, h_step_hyp_45734, h_step_hyp_51170⟩ := h_step_hyp_25154
  refine ⟨x, z, fun i => ⟨(h_step_hyp_52634 i).1, (hB _ (h_step_hyp_52634 i).2).2.2.1, (hB _ (h_step_hyp_52634 i).2).2.2.2⟩, hz,
    fun u hu => (h_step_hyp_15888 u hu).2, ?_⟩
  intro Ξ h_eq_hyp_688 h_step_hyp_60028
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(h_step_hyp_15888 u hu).1, hz.inv u (h_step_hyp_15888 u hu).1 (h_step_hyp_15888 u hu).2, (h_step_hyp_15888 u hu).2, (h_step_hyp_45734 u hu).1,
      fun s => ⟨hz.schemes_curves_eq_lem_248 (.inr s) u (h_step_hyp_15888 u hu).1, (h_step_hyp_45734 u hu).2 s⟩⟩
  have h_nat_deg_hyp_62 : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _).trans h_eq_hyp_7622
  have hX : 0 ≤ ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (log_height_le_lem_88 _) (log_height_le_lem_88 _)
  refine core_arithmetic_le_lem_6308
    (h_eq_hyp_8168 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU h_nat_deg_hyp_62 h_eq_hyp_688 h_step_hyp_60028 h_step_hyp_47216) ?_
  refine log_height_finrank_sum_le_lem_12 c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (h_step_hyp_48132.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) h_step_hyp_51170

end Corollaries.Curves
