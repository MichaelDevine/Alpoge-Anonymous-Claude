module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation30

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs5539
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255 Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem card_ne_zero_of_number_field_poly_lem (hbl : auxDef_9374) (h_step_28260 : AuxNs3435) (h_step_13826 : auxDef_5929) {G G' : ℕ → ℕ}
    (aux_sym_5952 : AuxNs156 1 G G') (hrep : auxDef_8623 G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : AuxNs143 F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (aux_sym_2965 : AuxNs302 𝓑 P₀ y g H₀)
    (h_step_45267 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (h_step_265 : 0 ≤ H₀) (hH : 0 ≤ H) (h_step_47354 : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {h_step_2485 : Finset P.L} {B₁ : Set (aux_decl_252 F K)} (hn₁ : n₁ + h_step_2485.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, aux_sym_96 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (h_step_52115 : ∀ u ∈ h_step_2485, u ≠ 0 ∧ AuxNs6360 (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {h_step_1661 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (aux_decl_252 F K)} (hn₂ : n₂ + h_step_1661.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, aux_sym_96 F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (h_step_36391 : Λ.card ≤ G^[99] g)
    (h_step_39830 : ∀ u ∈ h_step_1661, u ≠ 0 ∧ AuxNs6360 (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (h_step_25045 : Sc.card ≤ G^[99] g) (h_step_22481 : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (aux_sym_6804 : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {h_step_25781 : Finset K} {S₀ : Finset F} {B₃ : Set (aux_decl_252 F K)} (h_step_51972 : h_step_25781.card + S₀.card ≤ G^[99] g)
    (h_step_52352 : ∀ u ∈ h_step_25781, 𝓑.D u ≠ 0 ∧ aux_sym_96 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (h_step_11691 : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (h_step_1611 : B₃.encard ≤ G^[99] g)
    {h_step_20159 : Finset K} {aux_sym_8288 : Finset F} (h_step_3575 : h_step_20159.card + aux_sym_8288.card ≤ G g)
    (h_step_149 : ∀ u ∈ h_step_20159, 𝓑.D u ≠ 0 ∧ aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (h_step_54617 : ∀ c ∈ aux_sym_8288, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {h_step_14424 : K → Set (aux_decl_252 F K)} (h_step_29741 : ∀ f ∈ Λ, (h_step_14424 f).encard ≤ G (G^[99] g))
    {Ξ h_step_14826 : M → Finset P.L} (hT : AuxNs6727 (P.pd ∘ Sum.inr) Ξ) (hT' : AuxNs6727 (P.pd ∘ Sum.inr) h_step_14826)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_14826 i)
    (h_step_17131 Ψ : Finset K) (h_step_44832 : h_step_17131 = (h_step_25781 ∪ insert 𝓑.t h_step_20159) ∪ (h_step_25781 ∪ insert 𝓑.t h_step_20159).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_step_17131)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (h_step_7447 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (h_step_30061 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (h_step_39500 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (h_step_12350 : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (aux_decl_252 F K))
    (hU : U = ((Finset.univ ×ˢ h_step_17131).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => aux_sym_177 P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => AuxNs336 P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.AuxNs73 × M =>
        aux_sym_5765 P j p.1 p.2))
    (h𝒰 : 𝒰 = h_step_2485 ∪ h_step_1661 ∪ U) (hS : S = Sc ∪ aux_sym_8288 ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_step_14424 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, aux_sym_96 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ AuxNs6360 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set h_step_54160 : Finset K := insert 𝓑.t h_step_20159 with h_step_8064
  set dt : P.L := (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det with hdt
  have h_step_11904 : ∀ u ∈ h_step_54160, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.fld_969]; exact one_ne_zero
    · exact (h_step_149 u hu).1
  obtain ⟨hTi, h_step_46131, h_step_12864, h_step_30009, h_step_13633, h2g, h_step_53901, h_step_8450⟩ := aux_le_lem_9859 hbl aux_sym_5952 g k
  obtain ⟨hlt, -, -, -, h_step_14142, -⟩ := hbl G aux_sym_5952.1
  have h_step_252 : G g ≤ G^[110] g := h_step_46131 1 (by norm_num) g le_rfl
  have h_step_3694 : G (G g) ≤ G^[110] g := h_step_46131 2 (by norm_num) g le_rfl
  have h_step_29545 : G^[99] g ≤ G^[110] g := h_step_46131 99 (by norm_num) g le_rfl
  have h_step_56171 : G (G^[99] g) ≤ G^[110] g := by
    have := h_step_46131 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have h_step_174 : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have h_step_41763 : g + 1 ≤ G^[110] g := by omega
  have aux_sym_9572 : 1 ≤ G^[110] (g + k) := by omega
  have h_step_55984 : 1 ≤ G^[110] g := by omega
  have h_step_38920 : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (h_step_14142 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have h_step_48458 : Fintype.card 𝓑.AuxNs73 ≤ g := aux_sym_2965.card_le
  have hMg : Fintype.card M ≤ g := hM
  have h_step_36326 : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have h_step_24123 : Fintype.card 𝓑.AuxNs73 + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have aux_sym_10464 : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right aux_sym_9572 (by norm_num)
  have h_step_31682 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_step_36746 : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right h_step_55984 (by norm_num)
  have h_step_45352 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have h_step_157 : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have h_step_981 : auxDef_3738 (Fintype.card 𝓑.AuxNs73) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left h_step_24123 10
    unfold auxDef_3738
    linarith
  have h_step_19766 : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast aux_sym_9572
  have h_step_30735 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_252.trans h_step_12864
  have h_step_7774 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_3694.trans h_step_12864
  have h_step_29374 : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_29545.trans h_step_12864
  have h_step_37445 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_56171.trans h_step_12864
  have h_step_43140 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_174
  have h_step_34774 : g ≤ G g := (hlt g).le
  have aux_sym_4939 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have h_step_26169 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_step_30289 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have h_step_40762 : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have h_step_39156 := of_poly_lem_126 hrep hlt aux_sym_2965 hg2
  have h_step_8243 : ∀ f ∈ Ψ, aux_sym_96 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, aux_sym_96 F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          aux_sym_96 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => of_number_field_lem_12 h ha hb h_step_45352 hH
    simp only [hΨ, h_step_44832, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (h_step_39156.2 a).1 (h_step_252.trans h_step_12864)
        (aux_le_lem_8022 (by positivity) h_step_30735 h_step_19766 h_step_265 h_step_45267)
    · exact up (h_step_39156.2 a).2 (h_step_3694.trans h_step_12864)
        (aux_le_lem_7063 (by positivity) h_step_7774 (by positivity) h_step_30735 h_step_265 h_step_45267)
    · exact up (h_step_52352 f hu).2 (h_step_29545.trans h_step_12864)
        (aux_le_lem_8022 (by positivity) h_step_29374 h_step_19766 h_step_265 h_step_45267)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up h_step_39156.1 (by omega)
          (le_trans (by linarith) (aux_le_lem_8022 zero_le_one h_step_19766 h_step_19766 h_step_265 h_step_45267))
      · exact up (h_step_149 f hu).2 (h_step_252.trans h_step_12864)
          (aux_le_lem_8022 (by positivity) h_step_30735 h_step_19766 h_step_265 h_step_45267)
    · rcases hu with hu | hu
      · exact up (le_of_number_field_poly_lem_9 hrep aux_sym_2965 h_step_47354 h_step_40762 (h_step_52352 u hu).2).1 (h_step_56171.trans h_step_12864)
          (aux_le_lem_7063 (by positivity) h_step_37445 (by positivity) h_step_29374 h_step_265 h_step_45267)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (le_of_number_field_poly_lem_9 hrep aux_sym_2965 le_rfl le_rfl h_step_39156.1).1 (h_step_252.trans h_step_12864)
            (aux_le_lem_8022 (by positivity) h_step_30735 h_step_19766 h_step_265 h_step_45267)
        · exact up (le_of_number_field_poly_lem_9 hrep aux_sym_2965 h_step_34774 h_step_30289 (h_step_149 u hu).2).1 (h_step_3694.trans h_step_12864)
            (aux_le_lem_7063 (by positivity) h_step_7774 (by positivity) h_step_30735 h_step_265 h_step_45267)
  have h_step_39098 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have h_step_28067 : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have h_step_30071 : ∀ f ∈ h_step_17131, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have h_step_603 : 𝓑.t ∈ Ψ := h_step_30071 _ (by
    rw [h_step_44832]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_step_40051 : ∀ f ∈ h_step_17131, f ≠ 0 := by
    intro f hf
    rw [h_step_44832] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (h_step_52352 f hf).1 (by rw [h0, map_zero])
      · exact h_step_11904 f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (h_step_52352 u hu).1
      · exact h_step_11904 u hu
  have hq : ∀ {u : P.L}, AuxNs6360 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      AuxNs6360 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => aux_sym_3880 h_step_28260 (by omega) _ h
  have h_step_54786 : ∀ i f (hf : f ∈ Ψ),
      AuxNs6360 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (aux_lem_30668 h_step_28260 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [h_step_39500] at h
    exact h
  have hqt : ∀ i l, AuxNs6360 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (aux_lem_30668 h_step_28260 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_603⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_603⟩))).2.1
    simp only [h_step_39500] at h
    exact h
  have h_step_27268 := h_step_13826 F K aux_sym_2965.aux_sym_5632 𝓑 M P j
  have h_step_25103 : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply h_step_27268.1 a₀ o ho
    simp only [aux_sym_5765, matrixDef_7, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have h_step_35169 := matrix_det_lem_17 h_step_28260 P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_39098 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_28067 b⟩)) (fun b => h_step_39500 _ _) (fun b => h_step_39500 _ _) ho h_step_25103
    h_step_27268.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have h_step_19616 : h_step_54160.card ≤ h_step_20159.card + 1 := Finset.card_insert_le _ _
    have h_step_7088 : h_step_17131.card ≤ 2 * (h_step_25781.card + h_step_54160.card) := by
      rw [h_step_44832]
      have h1 := Finset.card_union_le h_step_25781 h_step_54160
      have h2 : ((h_step_25781 ∪ h_step_54160).image 𝓑.D).card ≤ (h_step_25781 ∪ h_step_54160).card := Finset.card_image_le
      have h3 := Finset.card_union_le (h_step_25781 ∪ h_step_54160) ((h_step_25781 ∪ h_step_54160).image 𝓑.D)
      omega
    have h_step_19498 : Ψ.card ≤ 2 * Fintype.card 𝓑.AuxNs73 + h_step_17131.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.AuxNs73 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.AuxNs73 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) h_step_17131
      omega
    have hUc : U.card ≤ Fintype.card M * h_step_17131.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.AuxNs73 * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ h_step_17131).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * h_step_17131.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have aux_sym_10146 : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have aux_sym_10046 : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have aux_sym_6317 : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.AuxNs73 × M => aux_sym_5765 P j p.1 p.2).card ≤ Fintype.card 𝓑.AuxNs73 * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ aux_sym_6317)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (aux_sym_10046 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (aux_sym_10046 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (aux_sym_10046 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ aux_sym_10146)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have h_step_3757 : 𝒰.card ≤ h_step_2485.card + h_step_1661.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + aux_sym_8288.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h_step_1289 : Fintype.card M * h_step_17131.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h_step_24407 : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.AuxNs73 * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [h_step_7447]
        exact of_number_field_lem_12 (hΦ₁ f₁) (h_step_29545.trans h_step_12864) (aux_le_lem_8022 (by positivity) h_step_29374 h_step_19766 h_step_265 h_step_45267) h_step_45352 hH
      | right f₂ =>
        rw [h_step_30061]
        exact of_number_field_lem_12 (hΦ₂ f₂) h_step_174 (aux_le_lem_8022 (by positivity) h_step_43140 h_step_19766 hH le_rfl) h_step_45352 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := h_step_12350 f₃
      rw [e]
      exact h_step_8243 _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(h_step_52115 u hu).1, aux_sym_3880 h_step_28260 (show G^[99] g ≤ G' (g + k) by omega) _
          (aux_lem_14597 h_step_28260 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [h_step_7447]) (h_step_52115 u hu).2)⟩
      · refine ⟨(h_step_39830 u hu).1, aux_sym_3880 h_step_28260 (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (aux_lem_14597 h_step_28260 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [h_step_30061]) (h_step_39830 u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : AuxNs6360 (auxDef_3738 (Fintype.card 𝓑.AuxNs73))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        aux_sym_3880 h_step_28260 h_step_981 _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | aux_sym_10106
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (h_step_40051 f hf), hq (h_step_54786 i f (h_step_30071 f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have aux_sym_5033 : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm aux_sym_5033)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (aux_lem_30668 h_step_28260 _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, h_step_603⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_603⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨h_step_25103, hqf h_step_35169.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (h_step_35169.2.2 i hi').1⟩
              simp only [aux_sym_177]
              exact div_ne_zero (div_ne_zero (h_step_27268.1 _ _ (hnr i hi')) (h_step_27268.1 _ _ ho))
                (div_ne_zero (h_step_27268.1 _ _ (hnr i hi')) (h_step_27268.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (h_step_35169.2.2 i hi').2.1⟩
            apply (h_step_27268.2 o ho a₀ a₁ ha i hi').1
            simp only [AuxNs336, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 aux_sym_10106
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(h_step_27268.2 o ho a₀ a₁ ha i hi').1, hqf (h_step_35169.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨h_step_27268.1 a i hi', hqf (h_step_35169.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have h_step_38463 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast h_step_157
    have h_step_21721 : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(h_step_22481 c hc).1, (h_step_22481 c hc).2.trans
            (mul_le_mul_of_nonneg_right (h_step_29374.trans h_step_38463) (by linarith))⟩
        · exact ⟨(h_step_54617 c hc).1, (h_step_54617 c hc).2.trans
            (mul_le_mul (h_step_30735.trans h_step_38463) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(h_step_11691 c hc).1, (h_step_11691 c hc).2.trans
          (mul_le_mul (h_step_29374.trans h_step_38463) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (aux_le_lem_4975 N).trans ?_⟩
      have aux_sym_3331 : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast h_step_38920.trans h_step_157
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have aux_sym_1276 : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) h_step_56171
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have h_step_7674 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) h_step_1611)) ?_)
      refine (Finset.set_encard_biUnion_le Λ h_step_14424).trans ?_
      refine (Finset.sum_le_sum fun f hf => h_step_29741 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast aux_sym_1276)

end AuxNs3019.AuxNs6255.AuxNs5539
