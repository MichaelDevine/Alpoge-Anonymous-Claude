module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe44
import Proofs.IntermediateField.IntermediateFieldPolyMatrix17

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
open AuxNs3548

theorem aux_lem_3990 : AuxNs3548 := by
  intro aux_sym_1515 h_step_26873 G G' hlift hrep h_step_15124 hcover h_step_8435 N Q err h_step_23817 F K _ _ _ _ P t₀ y₀ g g' hK hgen aux_sym_3024 aux_sym_8921
    hgg' hQ
  classical
  have hG := hlift.1
  set H := aux_decl_136 P with h_step_41540
  have h_step_8519 : 0 ≤ H := aux_le_lem_986 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, aux_sym_2965, h_step_7714, h_step_53797⟩ := h_step_15124 F K P t₀ y₀ g H hK aux_sym_3024 aux_sym_8921 le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, h_step_53136, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ aux_sym_2965
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set aux_sym_9892 := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := aux_le_lem_3398 hH₁ (aux_le_lem_5785 hG g₁)
  have h_step_21115 : H₂ ≤ H₃ := aux_le_lem_3398 (hH₁.trans hH₂) (aux_le_lem_5785 hG g₂)
  have h_step_29696 : H₃ ≤ H₄ := aux_le_lem_3398 ((hH₁.trans hH₂).trans h_step_21115) (aux_le_lem_5785 hG g₃)
  have h_step_9991 : g₁ ≤ g₂ := aux_le_lem_22 hG g₁
  have h_step_20188 : g₂ ≤ g₃ := aux_le_lem_22 hG g₂
  have h_step_4675 : g₃ ≤ g₄ := aux_le_lem_22 hG g₃
  have h_step_10834 := aux_sym_2965.model
  have h_step_21322 : 𝓑.D 𝓑.t = 1 := 𝓑.fld_969
  obtain ⟨-, h_step_44110⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ h_step_10834 h_step_21322 (of_poly_lem_206 aux_sym_2965.degree h_step_9991)
    (aux_sym_2965.height_le.trans hH₂)
  obtain ⟨-, h_step_30603⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ h_step_10834 h_step_21322
    (of_poly_lem_206 aux_sym_2965.degree (h_step_9991.trans h_step_20188)) ((aux_sym_2965.height_le.trans hH₂).trans h_step_21115)
  obtain ⟨h_step_32786, h_step_23879⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ h_step_10834 h_step_21322
    (of_poly_lem_206 aux_sym_2965.degree ((h_step_9991.trans h_step_20188).trans h_step_4675)) (((aux_sym_2965.height_le.trans hH₂).trans h_step_21115).trans h_step_29696)
  obtain ⟨hli, -, h_step_2978, -, -⟩ := h_step_26873 F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans h_step_2978))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have h_step_16192 : 𝓑.D r ≠ 0 := ne_zero_of_derivation_lem_21 hK 𝓑.D h_step_21322 (of_lin_indep_lem_5 hK hli ha)
  have h_step_50129 : 2 * g₁ ≤ g₂ := (aux_le_lem_1970 hG g₁).trans' (Nat.le_succ _)
  have h_step_24251 : ∀ a, aux_sym_96 F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := aux_sym_2965.aux_sym_1636 a.1
    have := aux_lem_21866 (hH₁) (aux_sym_2965.basis a.1).2 (a.2 : ℕ)
    exact aux_lem_21971 this (by omega) hH₂
  have h_step_4480 : aux_sym_96 F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (h_step_44110 s₀ s₀ (h_step_24251 a₀) (h_step_24251 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have h_step_43916 : aux_sym_96 F 𝓑.t y₁ g₄ H₄ r :=
    (h_step_30603 s₁ s₀⁻¹ (aux_lem_21971 (h_step_24251 a₁) h_step_20188 h_step_21115) h_step_4480).1 _ (Or.inr (Or.inl rfl))
  have h_step_47364 : 1 ≤ g₄ := aux_le_lem_5785 hG g₃
  have h_step_25029 : 0 ≤ H₄ := ((hH₁.trans hH₂).trans h_step_21115).trans h_step_29696
  have h_step_21305 : ∀ f, aux_sym_96 F 𝓑.t y₁ g₁ H₁ f → aux_sym_96 F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    aux_lem_21971 hf ((h_step_9991.trans h_step_20188).trans h_step_4675) ((hH₂.trans h_step_21115).trans h_step_29696)
  set aux_sym_8606 : Set (aux_decl_252 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, aux_sym_42 O (𝓑.ω l) ≠ 0 ∧ aux_sym_42 O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (aux_sym_42 O 𝓑.t) ≠ 0 ∧ aux_sym_42 O s₀ ≠ 0 ∧
    ht (aux_sym_42 O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (aux_sym_42 O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (aux_sym_42 O b) ≤ G g₄ * (1 + H₄ + ht (aux_sym_42 O 𝓑.t))} with h_step_48755
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have h_step_21078 : aux_sym_8606ᶜ.encard ≤ β := by
    have aux_sym_514 : ∀ a, aux_sym_96 F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : aux_decl_252 F K | aux_sym_42 O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_step_23879 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, aux_sym_96 F 𝓑.t y₁ g₄ H₄ a → aux_sym_96 F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : aux_decl_252 F K | (G g₄ : ℝ) * (1 + H₄ + ht (aux_sym_42 O a)) < ht (aux_sym_42 O b)}.encard ≤ G g₄ :=
      fun a b ha hb h_step_47264 => (h_step_23879 a b ha hb).2.2 h_step_47264
    have h_step_19985 : ∀ a, aux_sym_96 F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      aux_lem_21971 (h_step_24251 a) (h_step_20188.trans h_step_4675) (h_step_21115.trans h_step_29696)
    have aux_sym_1417 : aux_sym_96 F 𝓑.t y₁ g₄ H₄ 𝓑.t := aux_lem_16561 h_step_47364 h_step_25029
    have h_step_52497 : aux_sym_96 F 𝓑.t y₁ g₄ H₄ y₁ := aux_lem_4748 h_step_47364 h_step_25029
    have h_step_17201 : 𝓑.D 𝓑.t ≠ 0 := by rw [h_step_21322]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← h_step_10834.natDegree_eq]
      exact aux_sym_2965.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := matrix_det_ne_zero_lem_34 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (aux_sym_5167.aux_sym_9420.AuxNs3900.poly_det_le_lem _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact aux_sym_5167.aux_sym_9420.AuxNs3900.poly_le_lem_75 𝓑 aux_sym_2965.aux_sym_1636 l l' 0
    have hroots : {O : aux_decl_252 F K | p.eval (aux_sym_42 O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : aux_decl_252 F K | p.eval (aux_sym_42 O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (aux_sym_1515 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, aux_sym_96 F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ aux_sym_96 F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨h_step_21305 _ (aux_sym_2965.basis l).1, h_step_21305 _ (aux_sym_2965.basis l).2⟩
    have h_step_2164 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have h_step_27412 : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.aux_sym_1202 l l
      simp [h] at this
    have aux_sym_8118 : (⋃ l, {O : aux_decl_252 F K | aux_sym_42 O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => aux_sym_514 _ (hbasis l).1 (h_step_2164 l)).trans ?_
      simp
    have aux_sym_3777 : (⋃ l, {O : aux_decl_252 F K | aux_sym_42 O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => aux_sym_514 _ (hbasis l).2 (h_step_27412 l)).trans ?_
      simp
    set aux_sym_10729 := {O : aux_decl_252 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set aux_sym_1455 := {O : aux_decl_252 F K | p.eval (aux_sym_42 O 𝓑.t) = 0}
    set aux_sym_6115 := {O : aux_decl_252 F K | aux_sym_42 O s₀ = 0}
    set aux_sym_6350 := {O : aux_decl_252 F K | (G g₄ : ℝ) * (1 + H₄ + ht (aux_sym_42 O r)) < ht (aux_sym_42 O 𝓑.t)}
    set C : K → Set (aux_decl_252 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (aux_sym_42 O 𝓑.t)) < ht (aux_sym_42 O b)}
    have hsub : aux_sym_8606ᶜ ⊆ aux_sym_10729 ∪ (⋃ l, {O : aux_decl_252 F K | aux_sym_42 O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : aux_decl_252 F K | aux_sym_42 O (𝓑.dual l) = 0}) ∪ aux_sym_1455 ∪ aux_sym_6115 ∪ aux_sym_6350 ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, aux_sym_10106⟩, h7⟩, h_step_21241⟩, h_step_256⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 aux_sym_10106, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 h_step_21241
      · exact not_lt.1 h_step_256
    have key : ∀ (s t : Set (aux_decl_252 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have aux_sym_755 := aux_sym_514 s₀ (h_step_19985 a₀) hs₀
    have aux_sym_6595 := hc3 r 𝓑.t h_step_43916 aux_sym_1417 h_step_16192
    have h_step_33036 := hc3 𝓑.t y₁ aux_sym_1417 h_step_52497 h_step_17201
    have aux_sym_8291 := hc3 𝓑.t t₀ aux_sym_1417 (h_step_21305 _ h_step_7714) h_step_17201
    have aux_sym_1340 := hc3 𝓑.t y₀ aux_sym_1417 (h_step_21305 _ h_step_53797) h_step_17201
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ h_step_32786 aux_sym_8118) aux_sym_3777) hroots) aux_sym_755) aux_sym_6595) h_step_33036) aux_sym_8291) aux_sym_1340).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have h_step_11541 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, h_step_11541]
      omega
    exact_mod_cast hβ'
  set AuxNs6177 : Set (aux_decl_252 F K) := {O | G' g * (1 + H + e) < ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀)} with h_step_1583
  by_contra h_step_34892
  rw [not_le] at h_step_34892
  set T := AuxNs6177 ∩ aux_sym_8606 with hT
  have h_step_40890 : G (aux_sym_9892 + N g') + β ≤ G' (g + N g') ∧ G aux_sym_9892 ≤ g' ∧ 64 * (1 + G (g₄ + aux_sym_9892)) ^ 8 ≤ G' g := by
    have hle := aux_le_lem_22 hG
    have h2 := aux_le_lem_1970 hG
    have hmono := hG.1
    have aux_sym_755 : g₄ = G^[4] g := rfl
    have hgB : aux_sym_9892 ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have aux_sym_10106 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have h_step_256 : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have h_step_42554 := Nat.le_mul_self g₃
        rw [h_step_256]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have h_step_1289 : G (g₄ + aux_sym_9892) ≤ G^[6] g := by
      have : g₄ + aux_sym_9892 ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + aux_sym_9892) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have h_step_43791 : 9 ≤ G (g₄ + aux_sym_9892) := by
      have := aux_le_lem_5981 hG (b := g₄ + aux_sym_9892) (by omega)
      omega
    have h_step_46925 : ∀ b, G^[7] b ≤ G' b := fun b => (aux_le_lem_5421 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have aux_sym_8786 : g ≤ c := Nat.le_add_right _ _
      have aux_sym_5852 : aux_sym_9892 ≤ G^[4] c := hgB.trans ((hmono.iterate 4) aux_sym_8786)
      have aux_sym_9796 : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (aux_le_lem_5421 hG c (Nat.zero_le 4))
      have hs : aux_sym_9892 + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have aux_sym_9153 : G (aux_sym_9892 + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have aux_sym_1654 : 27 ≤ G g₄ := aux_le_lem_5981 hG (by have := aux_le_lem_5981 hG (b := g₃ + 1) (by omega); omega)
        have h_step_51062 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have h_step_32201 := aux_le_lem_1064 (G g₄) (by omega)
        have aux_sym_6163 := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left h_step_51062 3
          have h_step_21241 : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ h_step_51062
          have h_step_256 : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have h_step_42554 : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have h_step_11541 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [h_step_11541]
          linarith
        have aux_sym_10106 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) aux_sym_8786
        exact hb.trans (h_step_32201.trans (aux_sym_6163.trans aux_sym_10106))
      have h7 := h2 (G^[6] c)
      have h_step_21241 : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := h_step_46925 c
      omega
    · have : G aux_sym_9892 ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := aux_le_lem_5421 hG g (by norm_num)
      have := h_step_46925 g
      omega
    · have h1 := aux_le_lem_8521 _ h_step_43791
      have h3 := hG.2 (G (g₄ + aux_sym_9892))
      have h4 : G (G (g₄ + aux_sym_9892)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono h_step_1289
      have := h_step_46925 g
      omega
  have hTcard : (G (aux_sym_9892 + N g') : ℕ∞) < T.encard := by
    have h1 : AuxNs6177.encard ≤ T.encard + aux_sym_8606ᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ aux_sym_8606
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (aux_sym_9892 + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast h_step_40890.1
    exact absurd ((h_step_34892.trans_le h1).trans_le ((add_le_add hle h_step_21078).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with h_step_9339
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ aux_sym_96 F 𝓑.t y₁ aux_sym_9892 H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (h_step_53136 u hu).1 (by rw [h0, map_zero]), aux_lem_21971 (h_step_53136 u hu).2 (by omega) h_step_21115⟩
    · obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(h_step_53136 v aux_sym_6589).1, aux_lem_21971 ((h_step_44110 v v (h_step_53136 v aux_sym_6589).2 (h_step_53136 v aux_sym_6589).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have h_step_43346 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have h_step_21567 : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ aux_sym_9892 := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, aux_sym_398, hz, aux_sym_4595⟩ := h_step_8435 N Q err h_step_23817 F K P₁ 𝓑.t y₁ 𝓑.D aux_sym_9892 g' H₃ Empty Unit 𝒰
    (auxDef_2787 𝓑.D) Empty.elim Subtype.val 𝒰 S T h_step_10834 h_step_21322 (of_poly_lem_206 aux_sym_2965.degree (by omega))
    ((aux_sym_2965.height_le.trans hH₂).trans h_step_21115) (fun j => j.elim) h_step_21567
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, aux_lem_3612 (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans h_step_21115⟩) h_step_40890.2.1 hQ hTcard
  obtain ⟨⟨h_step_43160, h_step_19267⟩, hΦ, -⟩ := hx ()
  set O := x () with h_step_47297
  obtain ⟨⟨h_step_38711, h_step_33697, h_step_9757⟩, h_step_6962, h_step_6762, h_step_2919, hτ, hb⟩ := h_step_19267
  obtain ⟨h_step_32393, h_step_40608, h_step_37176, h_step_30905⟩ := (aux_sym_1515 F K).1 O
  have h_step_40380 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have h_step_1400 : ∀ f ∈ O.1, z.val f = aux_sym_42 O f := fun f hf => (aux_sym_398.mem (Sum.inr ()) f hf).2
  have h_step_17888 : ∀ u ∈ Ξ, aux_sym_42 O u ≠ 0 ∧ aux_sym_42 O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨h_step_1400 u (h_step_40380 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      h_step_1400 _ (h_step_40380 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have h_step_42281 : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨aux_mem_lem_1080 (h_step_6962 l).1, aux_mem_lem_1080 (h_step_6962 l).2⟩
  have h_step_39554 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_step_38711 _) (h_step_42281 a.1).2
  have h_step_47772 := h_step_39554 a₀
  have h_step_29508 : s₀⁻¹ ∈ O.1 := h_step_30905 s₀ h_step_2919
  have h_step_45181 : aux_sym_42 O r = aux_sym_42 O s₁ / aux_sym_42 O s₀ := by
    rw [hr, aux_eq_lem_8021 h_step_40608 (h_step_39554 a₁) h_step_29508, aux_eq_lem_4629 h_step_40608 h_step_47772 h_step_29508 hs₀, div_eq_mul_inv]
  have h_step_52855 : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ aux_sym_42 O (𝓑.D u / u) = aux_sym_42 O (𝓑.D u) / aux_sym_42 O u := by
    intro u hu
    have h_step_11422 := h_step_40380 u (Finset.mem_union_left _ hu)
    have h_step_7830 := h_step_40380 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have h_step_25764 := h_step_30905 u (h_step_17888 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (h_step_53136 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem h_step_7830 h_step_25764, ?_⟩
    rw [div_eq_mul_inv, aux_eq_lem_8021 h_step_40608 h_step_7830 h_step_25764, aux_eq_lem_4629 h_step_40608 h_step_11422 h_step_25764 hu0, div_eq_mul_inv]
  set H' := ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y₁) + ∑ l, (ht (aux_sym_42 O (𝓑.ω l)) + ht (aux_sym_42 O (𝓑.dual l)))
  have h_step_17462 : ∀ l, ht (aux_sym_42 O (𝓑.ω l)) + ht (aux_sym_42 O (𝓑.dual l)) ≤
      ∑ l, (ht (aux_sym_42 O (𝓑.ω l)) + ht (aux_sym_42 O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (aux_sym_42 O (𝓑.ω l)) + ht (aux_sym_42 O (𝓑.dual l)))
      (fun _ _ => add_nonneg (le_of_number_field_lem_5 _) (le_of_number_field_lem_5 _)) (Finset.mem_univ l)
  have h_step_22911 : AuxNs5089 𝓑 y₁ H' O := by
    refine ⟨h_step_9757, h_step_6762, fun f hf => ?_⟩
    have h0 := le_of_number_field_lem_5 (aux_sym_42 O 𝓑.t)
    have h1 := le_of_number_field_lem_5 (aux_sym_42 O y₁)
    have h2 : 0 ≤ ∑ l, (ht (aux_sym_42 O (𝓑.ω l)) + ht (aux_sym_42 O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (le_of_number_field_lem_5 _) (le_of_number_field_lem_5 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨h_step_38711, by linarith⟩
    · exact ⟨h_step_33697, by linarith⟩
    · have := h_step_17462 l
      have := le_of_number_field_lem_5 (aux_sym_42 O (𝓑.dual l))
      exact ⟨(h_step_42281 l).1, by linarith⟩
    · have := h_step_17462 l
      have := le_of_number_field_lem_5 (aux_sym_42 O (𝓑.ω l))
      exact ⟨(h_step_42281 l).2, by linarith⟩
  have hcov := hloc O H' h_step_22911 fun u hu => (h_step_17888 u hu).1
  set E := (G aux_sym_9892 : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁))) / (g' + 1) + e
    with hE
  have h_step_27032 := aux_sym_4595 (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(h_step_53136 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have h_step_20283 := log_sum_le_of_number_field_lem_12 Ξ (aux_sym_42 O) (fun k => aux_sym_42 O (𝓑.D k)) S (G g₁) E (x₁ := aux_sym_42 O s₁)
    (x₂ := aux_sym_42 O s₀) h_step_2919 h_step_17888
    (fun w ν hν h_step_44530 => by
      obtain ⟨u, hu, aux_sym_7917⟩ := (hcov w).1 ν hν h_step_44530
      exact ⟨u, hu, by rw [← (h_step_52855 u hu).2]; exact aux_sym_7917 a₁, by rw [← (h_step_52855 u hu).2]; exact aux_sym_7917 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, aux_sym_7917⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (aux_sym_7917 a₁ a₁).1, (aux_sym_7917 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := h_step_27032 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (aux_sym_398.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [h_step_1400 _ (h_step_40380 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = aux_sym_42 O (𝓑.D k) / aux_sym_42 O k := fun k hk => by
        rw [← (h_step_52855 k hk).2]
        exact h_step_1400 _ (h_step_52855 k hk).1
      have ha' : (fun v => aux_sym_42 O (𝓑.D (a v)) / aux_sym_42 O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => aux_sym_42 O (𝓑.D (b w)) / aux_sym_42 O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← h_step_45181] at h_step_20283
  have hunit : ∑ i : Unit, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁)) = ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y₁) := by
    simp [h_step_47297]
  rw [hE, hunit] at h_step_20283
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + aux_sym_9892) with h_step_20107
  have h_step_16576 := hG.1
  have h_step_56129 : ∀ b, b ≤ g₄ + aux_sym_9892 → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast h_step_16576 hb
  have h_step_10637 : g ≤ g₁ := aux_le_lem_22 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := h_step_40890.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast h_step_40890.2.2
  exact of_log_lem_13 (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (aux_sym_2985 := G g₄) (aux_sym_10787 := G aux_sym_9892)
    (Nat.cast_nonneg _) h_step_8519 he0
    ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_step_56129 _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => le_of_number_field_lem_5 _) (le_of_number_field_lem_5 _) (le_of_number_field_lem_5 _) (le_of_number_field_lem_5 _) h_step_20283 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) h_step_43160

end AuxNs3019.AuxNs6255
