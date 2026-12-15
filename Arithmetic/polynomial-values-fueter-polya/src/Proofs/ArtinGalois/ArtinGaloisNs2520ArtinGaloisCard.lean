module
public import Proofs.ArtinGalois.ArtinGaloisNs2520WittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2520
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Corollaries.Curves Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem artin_galois_prop_of_card_lem_74 (hbl : IsPolynomialRingsLePred138) (h_step_hyp_32040 : CombinatoricsGraphNs518) (h_step_hyp_15664 : WittSubspaceStruct124) {G G' : ℕ → ℕ}
    (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hrep : IsConvexMeasureExistsPred98 G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (log_height_finrank_log_le_lem_8 : Sized2 𝓑 P₀ y g H₀)
    (h_iff_hyp_86 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (h_step_hyp_334 : 0 ≤ H₀) (hH : 0 ≤ H) (h_le_hyp_13138 : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {h_step_hyp_2886 : Finset P.L} {B₁ : Set (points_2 F K)} (hn₁ : n₁ + h_step_hyp_2886.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, CoreArithmeticNs42 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (h_ne_zero_hyp_1946 : ∀ u ∈ h_step_hyp_2886, u ≠ 0 ∧ QuotOfSize (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {h_step_hyp_1914 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (points_2 F K)} (hn₂ : n₂ + h_step_hyp_1914.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, CoreArithmeticNs42 F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (h_cont_hyp_170 : Λ.card ≤ G^[99] g)
    (h_ne_zero_hyp_1436 : ∀ u ∈ h_step_hyp_1914, u ≠ 0 ∧ QuotOfSize (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (h_card_le_hyp_200 : Sc.card ≤ G^[99] g) (h_le_hyp_6244 : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (val_fld_4070 : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {h_step_hyp_29174 : Finset K} {S₀ : Finset F} {B₃ : Set (points_2 F K)} (h_card_le_hyp_392 : h_step_hyp_29174.card + S₀.card ≤ G^[99] g)
    (h_mem_hyp_4072 : ∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (h_eq_hyp_2056 : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (h_not_hyp_12 : B₃.encard ≤ G^[99] g)
    {h_step_hyp_22786 : Finset K} {LinearRecurrenceNs128 : Finset F} (h_card_le_hyp_22 : h_step_hyp_22786.card + LinearRecurrenceNs128.card ≤ G g)
    (h_nonempty_hyp : ∀ u ∈ h_step_hyp_22786, 𝓑.D u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (h_eq_hyp_9568 : ∀ c ∈ LinearRecurrenceNs128, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {h_step_hyp_16380 : K → Set (points_2 F K)} (h_mem_hyp_2286 : ∀ f ∈ Λ, (h_step_hyp_16380 f).encard ≤ G (G^[99] g))
    {Ξ h_step_hyp_16826 : M → Finset P.L} (hT : CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ) (hT' : CoreArithmeticNs3920 (P.pd ∘ Sum.inr) h_step_hyp_16826)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_hyp_16826 i)
    (h_step_hyp_19362 Ψ : Finset K) (h_le_hyp_12496 : h_step_hyp_19362 = (h_step_hyp_29174 ∪ insert 𝓑.t h_step_hyp_22786) ∪ (h_step_hyp_29174 ∪ insert 𝓑.t h_step_hyp_22786).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_step_hyp_19362)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (h_le_hyp_2018 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (h_eq_hyp_5178 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (h_step_hyp_44742 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (h_step_hyp_14000 : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (points_2 F K))
    (hU : U = ((Finset.univ ×ˢ h_step_hyp_19362).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => artin_galois_eq_lem_56 P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => MatrixLinearNs108 P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.WittSubspaceNs16 × M =>
        combinatoricsGraphDef_376 P j p.1 p.2))
    (h𝒰 : 𝒰 = h_step_hyp_2886 ∪ h_step_hyp_1914 ∪ U) (hS : S = Sc ∪ LinearRecurrenceNs128 ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_step_hyp_16380 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, CoreArithmeticNs42 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set h_step_hyp_61210 : Finset K := insert 𝓑.t h_step_hyp_22786 with h_step_hyp_9166
  set dt : P.L := (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det with hdt
  have h_ne_zero_hyp_402 : ∀ u ∈ h_step_hyp_61210, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.prop_fld_716]; exact one_ne_zero
    · exact (h_nonempty_hyp u hu).1
  obtain ⟨hTi, h_step_hyp_52098, h_step_hyp_14594, h_step_hyp_34052, h_step_hyp_15440, h2g, h_ne_zero_hyp_2010, h_step_hyp_9606⟩ := artin_galois_le_lem_3464 hbl matrix_eq_zero_lem_168 g k
  obtain ⟨hlt, -, -, -, h_step_hyp_16020, -⟩ := hbl G matrix_eq_zero_lem_168.1
  have h_le_hyp_52 : G g ≤ G^[110] g := h_step_hyp_52098 1 (by norm_num) g le_rfl
  have h_step_hyp_4196 : G (G g) ≤ G^[110] g := h_step_hyp_52098 2 (by norm_num) g le_rfl
  have h_step_hyp_33558 : G^[99] g ≤ G^[110] g := h_step_hyp_52098 99 (by norm_num) g le_rfl
  have h_step_hyp_63434 : G (G^[99] g) ≤ G^[110] g := by
    have := h_step_hyp_52098 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have h_step_hyp_222 : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have h_le_hyp_11614 : g + 1 ≤ G^[110] g := by omega
  have val_fld_5822 : 1 ≤ G^[110] (g + k) := by omega
  have h_le_hyp_15424 : 1 ≤ G^[110] g := by omega
  have h_step_hyp_44056 : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (h_step_hyp_16020 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have h_integrable_hyp_158 : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := log_height_finrank_log_le_lem_8.card_le
  have hMg : Fintype.card M ≤ g := hM
  have h_lt_hyp_1506 : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have h_card_le_hyp_186 : Fintype.card 𝓑.WittSubspaceNs16 + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have val_fld_6406 : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right val_fld_5822 (by norm_num)
  have h_step_hyp_35912 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_step_hyp_41648 : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right h_le_hyp_15424 (by norm_num)
  have h_step_hyp_51212 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have h_step_hyp_206 : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have h_step_hyp_1164 : IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left h_card_le_hyp_186 10
    unfold IsWittSubspaceLePred62
    linarith
  have h_le_hyp_5486 : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast val_fld_5822
  have h_le_hyp_8570 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_le_hyp_52.trans h_step_hyp_14594
  have h_le_hyp_2110 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_hyp_4196.trans h_step_hyp_14594
  have h_le_hyp_8188 : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_hyp_33558.trans h_step_hyp_14594
  have h_le_hyp_10512 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_hyp_63434.trans h_step_hyp_14594
  have h_le_hyp_12006 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_hyp_222
  have h_le_hyp_9754 : g ≤ G g := (hlt g).le
  have val_fld_2938 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have h_le_hyp_7314 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_le_hyp_8454 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have h_le_hyp_11372 : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have h_step_hyp_44314 := matrix_linear_prop_lem_1020 hrep hlt log_height_finrank_log_le_lem_8 hg2
  have h_mem_hyp_676 : ∀ f ∈ Ψ, CoreArithmeticNs42 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, CoreArithmeticNs42 F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          CoreArithmeticNs42 F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => artin_galois_prop_lem_396 h ha hb h_step_hyp_51212 hH
    simp only [hΨ, h_le_hyp_12496, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (h_step_hyp_44314.2 a).1 (h_le_hyp_52.trans h_step_hyp_14594)
        (artin_galois_le_lem_2854 (by positivity) h_le_hyp_8570 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86)
    · exact up (h_step_hyp_44314.2 a).2 (h_step_hyp_4196.trans h_step_hyp_14594)
        (artin_galois_le_lem_2510 (by positivity) h_le_hyp_2110 (by positivity) h_le_hyp_8570 h_step_hyp_334 h_iff_hyp_86)
    · exact up (h_mem_hyp_4072 f hu).2 (h_step_hyp_33558.trans h_step_hyp_14594)
        (artin_galois_le_lem_2854 (by positivity) h_le_hyp_8188 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up h_step_hyp_44314.1 (by omega)
          (le_trans (by linarith) (artin_galois_le_lem_2854 zero_le_one h_le_hyp_5486 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86))
      · exact up (h_nonempty_hyp f hu).2 (h_le_hyp_52.trans h_step_hyp_14594)
          (artin_galois_le_lem_2854 (by positivity) h_le_hyp_8570 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86)
    · rcases hu with hu | hu
      · exact up (ncard_le_lem_54 hrep log_height_finrank_log_le_lem_8 h_le_hyp_13138 h_le_hyp_11372 (h_mem_hyp_4072 u hu).2).1 (h_step_hyp_63434.trans h_step_hyp_14594)
          (artin_galois_le_lem_2510 (by positivity) h_le_hyp_10512 (by positivity) h_le_hyp_8188 h_step_hyp_334 h_iff_hyp_86)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (ncard_le_lem_54 hrep log_height_finrank_log_le_lem_8 le_rfl le_rfl h_step_hyp_44314.1).1 (h_le_hyp_52.trans h_step_hyp_14594)
            (artin_galois_le_lem_2854 (by positivity) h_le_hyp_8570 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86)
        · exact up (ncard_le_lem_54 hrep log_height_finrank_log_le_lem_8 h_le_hyp_9754 h_le_hyp_8454 (h_nonempty_hyp u hu).2).1 (h_step_hyp_4196.trans h_step_hyp_14594)
            (artin_galois_le_lem_2510 (by positivity) h_le_hyp_2110 (by positivity) h_le_hyp_8570 h_step_hyp_334 h_iff_hyp_86)
  have h_mem_hyp_3032 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have h_step_hyp_31822 : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have h_mem_hyp_2316 : ∀ f ∈ h_step_hyp_19362, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have h_mem_hyp_62 : 𝓑.t ∈ Ψ := h_mem_hyp_2316 _ (by
    rw [h_le_hyp_12496]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_ne_zero_hyp_1442 : ∀ f ∈ h_step_hyp_19362, f ≠ 0 := by
    intro f hf
    rw [h_le_hyp_12496] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (h_mem_hyp_4072 f hf).1 (by rw [h0, map_zero])
      · exact h_ne_zero_hyp_402 f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (h_mem_hyp_4072 u hu).1
      · exact h_ne_zero_hyp_402 u hu
  have hq : ∀ {u : P.L}, QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      QuotOfSize (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => artin_galois_prop_lem_1126 h_step_hyp_32040 (by omega) _ h
  have h_step_hyp_61880 : ∀ i f (hf : f ∈ Ψ),
      QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (artin_galois_prop_lem_2864 h_step_hyp_32040 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [h_step_hyp_44742] at h
    exact h
  have hqt : ∀ i l, QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (artin_galois_prop_lem_2864 h_step_hyp_32040 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_hyp_62⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_hyp_62⟩))).2.1
    simp only [h_step_hyp_44742] at h
    exact h
  have h_le_hyp_7624 := h_step_hyp_15664 F K log_height_finrank_log_le_lem_8.polynomial_rings_mem_of_has_deriv_deriv_lem 𝓑 M P j
  have h_deriv_coeff_eq_hyp : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => suppCoeffDef P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply h_le_hyp_7624.1 a₀ o ho
    simp only [combinatoricsGraphDef_376, matrixDef_28, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have h_step_hyp_39834 := artin_galois_prop_of_matrix_det_lem_12 h_step_hyp_32040 P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_hyp_3032 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_step_hyp_31822 b⟩)) (fun b => h_step_hyp_44742 _ _) (fun b => h_step_hyp_44742 _ _) ho h_deriv_coeff_eq_hyp
    h_le_hyp_7624.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have h_card_le_hyp_138 : h_step_hyp_61210.card ≤ h_step_hyp_22786.card + 1 := Finset.card_insert_le _ _
    have h_card_le_hyp_40 : h_step_hyp_19362.card ≤ 2 * (h_step_hyp_29174.card + h_step_hyp_61210.card) := by
      rw [h_le_hyp_12496]
      have h1 := Finset.card_union_le h_step_hyp_29174 h_step_hyp_61210
      have h2 : ((h_step_hyp_29174 ∪ h_step_hyp_61210).image 𝓑.D).card ≤ (h_step_hyp_29174 ∪ h_step_hyp_61210).card := Finset.card_image_le
      have h3 := Finset.card_union_le (h_step_hyp_29174 ∪ h_step_hyp_61210) ((h_step_hyp_29174 ∪ h_step_hyp_61210).image 𝓑.D)
      omega
    have h_step_hyp_22054 : Ψ.card ≤ 2 * Fintype.card 𝓑.WittSubspaceNs16 + h_step_hyp_19362.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.WittSubspaceNs16 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.WittSubspaceNs16 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) h_step_hyp_19362
      omega
    have hUc : U.card ≤ Fintype.card M * h_step_hyp_19362.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.WittSubspaceNs16 * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ h_step_hyp_19362).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * h_step_hyp_19362.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have matrix_linear_eq_lem_12938 : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have combinatoricsGraphDef_634 : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have matrix_linear_prop_lem_1382 : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.WittSubspaceNs16 × M => combinatoricsGraphDef_376 P j p.1 p.2).card ≤ Fintype.card 𝓑.WittSubspaceNs16 * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ matrix_linear_prop_lem_1382)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (combinatoricsGraphDef_634 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (combinatoricsGraphDef_634 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (combinatoricsGraphDef_634 _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ matrix_linear_eq_lem_12938)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have h_card_le_hyp_26 : 𝒰.card ≤ h_step_hyp_2886.card + h_step_hyp_1914.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + LinearRecurrenceNs128.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h_eq_hyp_192 : Fintype.card M * h_step_hyp_19362.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h_le_hyp_6800 : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.WittSubspaceNs16 * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [h_le_hyp_2018]
        exact artin_galois_prop_lem_396 (hΦ₁ f₁) (h_step_hyp_33558.trans h_step_hyp_14594) (artin_galois_le_lem_2854 (by positivity) h_le_hyp_8188 h_le_hyp_5486 h_step_hyp_334 h_iff_hyp_86) h_step_hyp_51212 hH
      | right f₂ =>
        rw [h_eq_hyp_5178]
        exact artin_galois_prop_lem_396 (hΦ₂ f₂) h_step_hyp_222 (artin_galois_le_lem_2854 (by positivity) h_le_hyp_12006 h_le_hyp_5486 hH le_rfl) h_step_hyp_51212 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := h_step_hyp_14000 f₃
      rw [e]
      exact h_mem_hyp_676 _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(h_ne_zero_hyp_1946 u hu).1, artin_galois_prop_lem_1126 h_step_hyp_32040 (show G^[99] g ≤ G' (g + k) by omega) _
          (artin_galois_prop_lem_1408 h_step_hyp_32040 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [h_le_hyp_2018]) (h_ne_zero_hyp_1946 u hu).2)⟩
      · refine ⟨(h_ne_zero_hyp_1436 u hu).1, artin_galois_prop_lem_1126 h_step_hyp_32040 (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (artin_galois_prop_lem_1408 h_step_hyp_32040 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [h_eq_hyp_5178]) (h_ne_zero_hyp_1436 u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : QuotOfSize (IsWittSubspaceLePred62 (Fintype.card 𝓑.WittSubspaceNs16))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        artin_galois_prop_lem_1126 h_step_hyp_32040 h_step_hyp_1164 _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | core_arithmetic_eq_lem_23628
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (h_ne_zero_hyp_1442 f hf), hq (h_step_hyp_61880 i f (h_mem_hyp_2316 f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have artin_galois_eq_lem_4524 : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm artin_galois_eq_lem_4524)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (artin_galois_prop_lem_2864 h_step_hyp_32040 _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, h_mem_hyp_62⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_hyp_62⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨h_deriv_coeff_eq_hyp, hqf h_step_hyp_39834.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (h_step_hyp_39834.2.2 i hi').1⟩
              simp only [artin_galois_eq_lem_56]
              exact div_ne_zero (div_ne_zero (h_le_hyp_7624.1 _ _ (hnr i hi')) (h_le_hyp_7624.1 _ _ ho))
                (div_ne_zero (h_le_hyp_7624.1 _ _ (hnr i hi')) (h_le_hyp_7624.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (h_step_hyp_39834.2.2 i hi').2.1⟩
            apply (h_le_hyp_7624.2 o ho a₀ a₁ ha i hi').1
            simp only [MatrixLinearNs108, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_23628
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(h_le_hyp_7624.2 o ho a₀ a₁ ha i hi').1, hqf (h_step_hyp_39834.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨h_le_hyp_7624.1 a i hi', hqf (h_step_hyp_39834.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have h_le_hyp_10766 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast h_step_hyp_206
    have h_mem_hyp_1742 : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(h_le_hyp_6244 c hc).1, (h_le_hyp_6244 c hc).2.trans
            (mul_le_mul_of_nonneg_right (h_le_hyp_8188.trans h_le_hyp_10766) (by linarith))⟩
        · exact ⟨(h_eq_hyp_9568 c hc).1, (h_eq_hyp_9568 c hc).2.trans
            (mul_le_mul (h_le_hyp_8570.trans h_le_hyp_10766) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(h_eq_hyp_2056 c hc).1, (h_eq_hyp_2056 c hc).2.trans
          (mul_le_mul (h_le_hyp_8188.trans h_le_hyp_10766) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (log_le_lem_758 N).trans ?_⟩
      have log_le_fld_16 : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast h_step_hyp_44056.trans h_step_hyp_206
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have log_height_abs_le_lem : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) h_step_hyp_63434
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have h_step_hyp_8734 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) h_not_hyp_12)) ?_)
      refine (Finset.set_encard_biUnion_le Λ h_step_hyp_16380).trans ?_
      refine (Finset.sum_le_sum fun f hf => h_mem_hyp_2286 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast log_height_abs_le_lem)

end Corollaries.Curves.ArtinGaloisNs2520
