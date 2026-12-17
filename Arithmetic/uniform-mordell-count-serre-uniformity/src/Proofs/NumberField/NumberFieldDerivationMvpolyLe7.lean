module
public import Proofs.NumberField.NumberFieldDerivationMvpoly49

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

private lemma aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma of_poly_lem_206 {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : auxDef_682 P g₁)
    (hg : g₁ ≤ g₂) : auxDef_682 P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma aux_lem_21971 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : aux_sym_96 F t y g₁ H f) (hg : g₁ ≤ g₂) : aux_sym_96 F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, of_poly_lem_206 hA hg, h_step_14542.trans hg, h1, h2, h3⟩

private lemma aux_lem_30828 {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : AuxStruct13 L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : aux_sym_270 D z S Ξ E) (hE : E ≤ E') : aux_sym_270 D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma aux_le_lem_9349 {G : ℕ → ℕ} (h_step_27164 : auxDef_9374) (hG : aux_sym_8606 G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := h_step_27164 G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (h_step_14142 i b x y hx hy).1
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

private lemma aux_lt_lem_1212 {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma finrank_sum_le_of_number_field_lem_7 {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have aux_sym_5417 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [aux_sym_5417, ← Finset.mul_sum]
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

theorem aux_lem_2086 : auxDef_11306 := by
  intro h_step_27164 h_step_35461 h_step_27068 h_step_45991 h_step_3279 h_step_19355 h_step_22745 h_step_266 h_step_26909 G G' h_step_51950 h_step_18731
  obtain ⟨hG, hGG'⟩ := h_step_51950
  have hBS := h_step_3279 h_step_22745 h_step_27164 h_step_26909 h_step_45991 G hG h_step_18731
  have h_step_8167 := h_step_19355 h_step_22745 h_step_27164 G hG h_step_18731
  have h_step_46816 := h_step_27068 h_step_35461
  intro N Q err h_step_43326 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T aux_sym_3024 h_step_21322 aux_sym_8921 h_step_43670 hq
    h_step_12753 hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, h_step_42589, h_step_7374, h_step_12458, h_step_17621, hB, h_step_17762⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S aux_sym_3024 h_step_21322 aux_sym_8921 h_step_43670 h_step_12753 hΦ h𝒰 hS
  obtain ⟨h_step_31637, h2, h_step_40890⟩ := aux_le_lem_9349 h_step_27164 hG g (N g')
  have h_step_7553 : G^[40] g ≤ g' := h_step_31637.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {aux_sym_2167 | ∃ (x : M → aux_decl_252 F K) (z : AuxStruct13 P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ DerivationAlgHomStruct2 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      auxDef_11051 ρ c aux_sym_2167.1 aux_sym_2167.2 ∧ (∀ i, aux_sym_2167.1 (.inl i) = aux_sym_42 (x i) t) ∧
      (∀ u ∈ 𝒰, aux_sym_2167.1 (.inr (co u)) = z.val u ∧
        ∀ s, aux_sym_2167.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (aux_sym_2167.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y)))}
  have h_step_9363 : AuxNs235 (N g') T' := by
    intro R h_step_12408 h_step_51560
    have h_step_39657 : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      aux_lt_lem_1212 hT h_step_17621 (h_step_40890.trans (hGG' _))
    obtain ⟨x, h_step_14262, h_step_24389, hxR⟩ := h_step_8167 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) aux_sym_3024
      (of_poly_lem_206 aux_sym_8921 (Nat.le_add_right _ _)) (by omega)
      (fun f => aux_lem_21971 (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(h_step_12458 h hh).1.trans (Nat.le_add_left _ _), (h_step_12458 h hh).2⟩) h_step_12408 h_step_51560 h_step_39657
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (h_step_14262 i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := h_step_266 F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨h_step_14015, p, v, hV, aux_sym_2202, h_step_40381, h_step_45312⟩ := h_step_17762 x z (fun i => (h_step_14262 i).2) hz h_step_24389
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(h_step_14262 i).1, (h_step_14262 i).2⟩, hz, h_step_14015, hV, aux_sym_2202, h_step_40381, h_step_45312⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => aux_sym_42 (x i) t := funext aux_sym_2202
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, h_step_22258, h_step_41736⟩ := h_step_43326 g' Z M ν ρ (hcard.trans h_step_7553)
    (fun i => (h_step_26909 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 h_step_7553 (hρ i)) F hQ c T'
    (fun aux_sym_2167 h_step_40064 => by obtain ⟨x, z, -, -, -, hV, -⟩ := h_step_40064; exact hV) h_step_9363
  obtain ⟨x, z, h_step_46608, hz, h_step_14015, -, aux_sym_2202, h_step_40381, h_step_45312⟩ := h_step_22258
  refine ⟨x, z, fun i => ⟨(h_step_46608 i).1, (hB _ (h_step_46608 i).2).2.2.1, (hB _ (h_step_46608 i).2).2.2.2⟩, hz,
    fun u hu => (h_step_14015 u hu).2, ?_⟩
  intro Ξ h_step_4223 h_step_53136
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(h_step_14015 u hu).1, hz.inv u (h_step_14015 u hu).1 (h_step_14015 u hu).2, (h_step_14015 u hu).2, (h_step_40381 u hu).1,
      fun s => ⟨hz.aux_sym_940 (.inr s) u (h_step_14015 u hu).1, (h_step_40381 u hu).2 s⟩⟩
  have h_step_43592 : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _).trans h_step_43670
  have hX : 0 ≤ ∑ i, (ht (aux_sym_42 (x i) t) + ht (aux_sym_42 (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (aux_sym_6339 _) (aux_sym_6339 _)
  refine aux_lem_30828
    (h_step_46816 F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU h_step_43592 h_step_4223 h_step_53136 h_step_41736) ?_
  refine finrank_sum_le_of_number_field_lem_7 c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (h_step_42589.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) h_step_45312

end AuxNs3019.AuxNs6255
