module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace67
public import Proofs.NumberField.NumberFieldPlaceFinrankEq21
public import Proofs.NumberField.NumberFieldPlaceFinrankIff4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {ψ φ : Type}

namespace AuxNs3311.AuxNs6

variable {C : AuxNs3311 la X e} {c : AuxNs4972 s ψ φ} {f : auxDef_13761 s.σ.g → X.K} {lam : auxDef_13761 s.σ.g → ℝ}
  {B Q : ℝ} {hT : AuxStruct81} (F : C.AuxNs6870 c lam B) {t : AuxNs4206 s ψ φ X.F} (h : C.AuxNs6 c f F.U F.q t)
  (hc : ∀ i, c.lines i = auxDef_6876 (c.fld_391 i))
  (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
    ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem aux_le_lem_2754 {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : aux_sym_10194 w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.fld_1917 g i j) ≤ 1 := by
  rw [h.fld_1912, h.aux_sym_760, hu]
  by_cases hij : i = j
  · subst hij
    simp [auxDef_12258]
  · exact hs i j hij

include hc hf in
theorem place_le_lem_3 (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.aux_sym_69 c (F.fld_1175 l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, h_step_16059⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl h_step_16059
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.aux_sym_8494 l hl
  rw [hg]
  have h_step_41736 : t.small c g = (F.U : X.F) := by simp [AuxNs4206.small, hε, h.U_eq]
  have hpc := fun i j => aux_le_lem_2754 F h (w := (FinitePlace.mk l).1) h_step_41736 hsplit i j
  intro z hz
  simp only [AuxNs4206.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨aux_sym_9412, rfl⟩) | ⟨aux_sym_9412, rfl⟩)
  · rw [h_step_41736, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [aux_sym_10522.aux_sym_69, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have h_step_37759 : η ∈ auxDef_6876 (C.placeDef_8 l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).aux_lem_507 (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.aux_decl_524 f η (.inl i) ∈ (C.aux_sym_288 η).aux_decl_438 l := by
          have hb := AuxNs6782.aux_iff_lem_59.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [AuxNs3311.aux_sym_2690, hl, ↓reduceIte]; exact h_step_37759)
        simp only [AuxNs4972.aux_sym_226, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [AuxNs4972.aux_sym_226, zero_smul]
        exact zero_mem _
      · simp only [AuxNs4972.aux_sym_226, one_smul, AuxNs3311.aux_decl_524]
        exact C.aux_mem_lem_1046 h_step_37759
  · have hq'' : q' ∈ C.placeDef_8 l := hq ▸ hq'
    rw [h.aux_sym_4495.aux_lem_14704 hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem le_of_place_lem_64 (v : InfinitePlace X.F) :
    ∀ z ∈ t.aux_sym_69 c (.inr (F.place_fld_3 v)), v z ≤ s.cardDef_140 := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.place_fld_3 v
  have h_step_41736 : t.small c g = (F.U : X.F)⁻¹ := by simp [AuxNs4206.small, hε, h.fld_1335]
  have hpc := fun i j => aux_le_lem_2754 F h (w := v.1) h_step_41736 hsplit i j
  have aux_sym_2439 : (0 : ℝ) < F.q := by have := F.aux_sym_2305; positivity
  have h_step_508 : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have h_step_12144 : (0 : ℝ) ≤ normFinsetCoeffDef s.aux_sym_4591 * 2 ^ (s.σ.auxDef_1669 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (aux_le_lem_6199 _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.cardDef_140 := by
    unfold AuxNs1294.cardDef_140
    linarith
  have aux_sym_4352 : (s.β.r : ℝ) + 2 ≤ s.cardDef_140 := by
    unfold AuxNs1294.cardDef_140
    linarith
  intro z hz
  simp only [AuxNs4206.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨aux_sym_9412, rfl⟩) | ⟨aux_sym_9412, rfl⟩)
  · rw [h_step_41736, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.aux_sym_8324; omega : 1 ≤ F.U))).trans h1
  · simp only [aux_sym_10522.aux_sym_69, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.fld_2010, map_inv₀, h_step_508]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.aux_sym_2305; omega : 1 ≤ F.q))).trans h1
    · have h_step_1516 : η ∈ auxDef_6876 (C.placeCardDef v) := by rw [← hq, ← hc]; exact hη
      have h_step_50033 : η ∈ (C.aux_sym_2690 hT).place_fld_2 v := h_step_1516
      have h_step_42312 : ∀ i, f i ∈ X.aux_sym_4787 i.1.1 := fun i => AuxNs6782.aux_mem_lem_1398 ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (auxDef_12251 s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).card_le_of_place_lem (B := s.aux_sym_4591) (D := (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836)
        (n := s.σ.auxDef_1669 * s.β.d) (fun j => (C.aux_lem_7610 h_step_42312 η j).smul _) (C.aux_le_lem_10172 η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold AuxNs1294.aux_sym_4591
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.aux_eq_lem_4080]
        rcases j with i | (_ | _)
        · have hn : (C.aux_sym_288 η).aux_sym_109 v s.aux_sym_4591 ((C.aux_sym_288 η).triv i.1.1 (f i)) ≤ lam i :=
            (AuxNs6782.norm_le_lem_48 h_step_50033 _).trans ((hf i.1).norm_le v i.2)
          have aux_sym_1930 := Frame.aux_le_lem_63 (η := C.aux_sym_288 η) (v := v) (B := s.aux_sym_4591)
            ((C.aux_sym_288 η).triv i.1.1 (f i))
          simp only [AuxNs4972.aux_sym_226, hε, mul_one, AuxNs3311.aux_decl_524]
          split_ifs with hi
          · subst hi
            rw [map_pow, h_step_508]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.exp_fld_18) aux_sym_1930 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, h_step_508]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.aux_sym_1290 i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ aux_sym_2439.ne', one_pow]
              _ ≤ _ := hM
        · simp only [AuxNs4972.aux_sym_226, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [AuxNs4972.aux_sym_226, map_one, one_mul, AuxNs3311.aux_decl_524]
          exact C.le_of_place_lem_66 h_step_1516 _
  · have hq'' : q' ∈ C.placeCardDef v := hq ▸ hq'
    rw [h.aux_sym_4495.aux_lem_14704 hq''.1]
    refine hq''.2.trans (le_trans ?_ aux_sym_4352)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem log_eq_lem_93 : numberFieldPlaceLogDef_2 (t.aux_sym_199 c) (fun v => .inr (F.place_fld_3 v))
    (fun w => F.fld_1175 w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.aux_sym_8324; omega
  have hq : (0 : ℝ) < F.q := by have := F.aux_sym_2305; positivity
  have hfin : ∀ w : FinitePlace X.F, t.aux_sym_199 c (F.fld_1175 w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.aux_sym_8494 _ hl
      rw [hg]
      simp [AuxNs4206.aux_sym_199, AuxNs4206.auxDef_5467, hε, h.fld_1335]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [AuxNs4206.aux_sym_199, h.fld_1335]
  have hinf : ∀ v : InfinitePlace X.F, t.aux_sym_199 c (.inr (F.place_fld_3 v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [AuxNs4206.aux_sym_199, AuxNs4206.auxDef_5467, (F.infinite v).1, h.U_eq, h.fld_2010, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.aux_sym_2305; omega
  rw [finrank_log_eq_of_number_field_lem_6 hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end AuxNs3311.AuxNs6

end aux_sym_5167.aux_sym_3096
