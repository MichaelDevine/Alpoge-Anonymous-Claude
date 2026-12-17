import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix26
import Proofs.Galois.GaloisIntermediateFieldNumberField64
import Proofs.General.AuxDefs62

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs236
open Matrix Module aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 aux_sym_7418 complexDef_221 aux_sym_10314 auxDef_6)
open aux_sym_6501 (aux_le_lem_4116 aux_le_lem_1669)

open IntermediateField in
theorem aux_sym_4763 : complexDef_428 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, aux_sym_3759, h⟩ := aux_sym_2832.aux_sym_7288.AuxNs444.aux_sym_4763 ℚ⟮ζ⟯
  exact ⟨N, aux_sym_3759, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem aux_lem_15574 (wt : aux_sym_10314) (h0 : auxDef_6) (f1 : aux_sym_2859.aux_sym_5369) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) : auxDef_13664 := by
  intro re aux_sym_2767 aux_sym_4629 m0 hK pt t1 t2 aux_sym_9222 aux_sym_8421 _ _ aux_sym_5630 aux_sym_9439 S aux_sym_6549 sz D
  obtain ⟨κ, R, hR, aux_sym_2030⟩ := aux_sym_6069 re aux_sym_2767 m0 pt t1 t2 aux_sym_9222 (S.C D)
  obtain ⟨c₁, aux_sym_6549⟩ := aux_sym_6549 D
  obtain ⟨W, la⟩ := aux_decl_348 wt h0 f1 aux_sym_4763 aux_sym_4629 m0 hK aux_sym_5630 aux_sym_9439 sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k],
      (S.C D).AuxStruct101 k₀ y → k₀ ≤ k → (S.C D).AuxStruct101 k y' → ∀ b (N : ℕ), D.AuxNs458 b y → b ≤ D.aux_decl_364 y → D.AuxNs313 b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (aux_sym_3583 D.n ℚ) < finrank ℚ b + j → aux_sym_2733 D (A ^ c) y y' ∨
        aux_sym_7418 k (complexDef_221 (aux_sym_638 ((S.C D).θ 3 y)) (aux_sym_638 ((S.C D).θ 3 y'))) (finrankLogDef_3 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ aux_sym_2730 i' b N tb lb aux_sym_3338 hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, aux_sym_5078, hQ⟩ := aux_sym_2030 y hy b N tb aux_sym_3338
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases aux_sym_10448 : H.aux_sym_270 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_step_23122, h_step_731, aux_sym_1596, hN'⟩ := aux_sym_10448
        obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_302 aux_sym_10256 aux_sym_5655 aux_sym_9828 tb lb w p h_step_23122 h_step_731 ne aux_sym_3338 aux_sym_1596
        refine (ih A A2 y hy y' k₀ k i₀ aux_sym_2730 i' _ _ s1 s2 aux_sym_9858 ?_ (by have := Submodule.finrank_lt_finrank_of_lt aux_sym_7098; omega)).imp
          (fun ⟨V, M, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨V, M, a1, a2, a3, aux_sym_6438.trans (pow_le_pow_right₀ A1 (by omega)), aux_sym_6135⟩)
          fun h => aux_lem_11278 h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_step_20475 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ aux_sym_2730 i' (((aux_sym_5655 D b y).2 tb).1 x w)
        (aux_sym_122.aux_eq_lem_15017 w.2 ▸ aux_sym_122.aux_mem_lem_1481 tb.1.1) hQ (fun x' E _ ξ h h' => (aux_sym_6549 _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left aux_sym_10448)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, aux_sym_3338, hN.trans (pow_le_pow_right₀ A1 (by omega)), aux_sym_122.aux_eq_lem_15017 w.2 ▸ h⟩)
          fun h => aux_lem_11278 h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ aux_le_lem_4116 A2 (le_trans (by exact_mod_cast aux_sym_5078) (aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_step_20475 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_step_20475 _ p2) (by gcongr) (by positivity) (by positivity)) (aux_le_lem_4116 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (aux_le_lem_1669 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (aux_sym_3583 D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ aux_sym_2730 i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (aux_sym_8421 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ aux_sym_2730 i' ⊥ 1 ⟨aux_sym_122.aux_lem_18342 i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(aux_iff_lem_145 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := aux_lem_16043 lv aux_sym_6849 (inv_mem hγ) h
  rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at this

theorem aux_lem_10 (a : AuxStruct182) : intermediateFieldNumberFieldFinrankDef_61 := aux_sym_5156 a.G.f.fld_1436
theorem aux_sym_3105 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (f1 : aux_sym_2859.aux_sym_5369) : auxDef_13664 := aux_lem_15574 a.wt a.h0 f1 x.lv x.aux_sym_10256 x.aux_sym_5655 x.aux_sym_6849 y.aux_sym_9828
end AuxNs1671.AuxNs236
