import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe2
import Proofs.Polynomial.PolyMatrixSubmoduleEq2
import Proofs.Matrix.MatrixTraceSubmodule

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 IntermediateField
variable {g : ℕ}

open aux_sym_9078.aux_sym_7320.T in
theorem aux_sym_1746 (h2 : AuxNs459) (d1 : auxDef_7556) (f1 : aux_sym_2859.aux_sym_5369) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) (S : Finset (aux_sym_3628 g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, aux_sym_34 k σ → ∃ (τ' : aux_sym_3628 g) (u : _) (γ : aux_sym_5458 g), AuxNs1714 σ τ τ' u ∧ aux_sym_47 γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ AuxStruct101 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have aux_sym_6446 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (aux_sym_6119 g M → aux_sym_6119 g M)) ×ˢ
    Fintype.piFinset fun _ : aux_sym_6119 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, aux_sym_6438⟩ := f1 k (aux_sym_6119 g M × aux_sym_6119 g M) (fun p => aux_sym_177 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * aux_sym_9136 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * aux_sym_9136 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_step_15108, v⟩ := m.val
      obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := aux_sym_619 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff aux_sym_6446.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 aux_sym_9368 using fun c : aux_sym_6119 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (aux_sym_9136 M τ c) = κ / s * (ξ c / ζ (f c) * aux_sym_9136 M (aux_sym_47 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using aux_sym_7014 (f c)
        rw [aux_sym_9368] at this
        rw [s2, show σ (aux_sym_9136 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), aux_sym_47 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset aux_sym_6446 _).2 (by rw [div_pow, x1, aux_sym_7014, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [aux_sym_177, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_step_15108 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => aux_sym_6438 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open aux_sym_2859 in
theorem aux_sym_10082 (aux_sym_1247 : AuxNs459) (base : aux_sym_9078.auxDef_369) (a1 : auxDef_7294) (aux_sym_6438 : ringHomComplexDef_24) (d : auxDef_7556) (c2 : auxDef_11752) (g : ℕ) :
    AuxNs1460 fun M => ∀ (τ : aux_sym_3628 g) k σ, AuxStruct101 M k τ → aux_sym_34 k σ → ∃ u, AuxNs1714 σ τ τ u ∧ aux_sym_9078.AuxNs1940 M (u M) 1 := by
  refine aux_lem_6749 (aux_lem_9112 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨aux_sym_3185, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast aux_lem_30912 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aux_lem_14276 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), eq_of_complex_lem_463] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : aux_sym_9078.AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_step_15108, h⟩ := mk.val
  replace h : ∀ c, σ (aux_sym_9136 M τ c) = κ * aux_sym_9136 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [aux_eq_lem_9178] at p
    rw [aux_eq_lem_16537 d hk.1, aux_eq_lem_16537 d mk.tgt, ← aux_eq_lem_11814 d hk.1, h M _ (by positivity) dvd_rfl, aux_eq_lem_11814 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_27, aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 aux_sym_8380 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * aux_sym_9136 M τ c₀ / σ (aux_sym_9136 M τ c₀), div_ne_zero (mul_ne_zero h_step_15108 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [aux_sym_177, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_step_30728 := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (aux_sym_3185.mul_left 2)) (aux_sym_7137 (aux_sym_3185.mul_left 2))
  have aux_sym_5663 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (aux_iff_lem_503.1 (mk.aux_sym_6375 M _ (by positivity) aux_sym_5663)).trans (aux_iff_lem_503.1 (aux_sym_7137 aux_sym_5663 u1))
  have m1 := (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk ((aux_sym_6438 g).2 γ τ' mk.tgt h_step_30728)
  obtain e | e := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (Dvd.intro_left 2 rfl)) (aux_sym_7137 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [aux_iff_lem_503, map_mul, u4, map_one, mul_one] using e⟩
  · have aux_sym_1112 := (aux_sym_6438 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (aux_iff_lem_503.2 rfl))
    rw [(aux_sym_1247 g).1 (Subtype.val (⟨-1, _⟩ : aux_sym_5458 g)), show aux_sym_345 (-1 : AuxNs196 g ℤ) = -1 from (eq_of_matrix_lem_561 _).trans (congrArg _ matrix_eq_lem_14),
      ((aux_sym_1247 g).2.2.1 _).2] at aux_sym_1112
    exact ⟨_, (aux_sym_6438 g).1 σ _ _ _ _ _ _ m1 aux_sym_1112, by
      simp only [aux_iff_lem_503, map_mul, u4, aux_iff_lem_503.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem finrank_ring_hom_le_lem_4 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (base : aux_sym_9078.auxDef_369) (a1 : auxDef_7294) (aux_sym_3338 : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : AuxStruct297) (τ : aux_sym_3628 g) (S : Finset (aux_sym_3628 g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : aux_sym_3628 g) (u : _) (γ : aux_sym_5458 g), AuxNs1714 σ τ τ' u ∧ aux_sym_47 γ.1 τ' ∈ S) →
        ∃ k' : AuxStruct297, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := aux_lem_9112 (base g 1 one_pos) (aux_sym_10082 aux_sym_1247 base a1 (AuxNs6879.aux_sym_1992 l1 aux_sym_1247) aux_sym_3338 c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, aux_sym_8244⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, aux_sym_8421⟩ := aux_sym_1746 aux_sym_1247 aux_sym_3338 f1 b hM
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := aux_sym_8244 τ k₁ σ b s
    exact ⟨v, x, aux_iff_lem_503.2 ((aux_iff_lem_503.1 (x.aux_sym_6375 3 M hM d3)).trans (aux_iff_lem_503.1 (aux_sym_7137 d3 y)))⟩

end aux_sym_6671.aux_sym_4958
