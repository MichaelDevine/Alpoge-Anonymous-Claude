module
public import Proofs.Galois.GaloisNumberFieldAlgHomLe57
public import Proofs.Galois.GaloisNumberFieldAlgHomLe55
public import Proofs.Galois.GaloisNumberFieldDistEq12
public import Proofs.Galois.GaloisNumberFieldAlgHom32
public import Proofs.Measure.MeasureNumberFieldIdealLe
public import Proofs.Galois.GaloisNumberFieldAlgHom41
public import Proofs.Galois.GaloisNumberFieldAlgHomLe65
public import Proofs.General.LogLe69
public import Proofs.Metric.ZmodDistExpEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem log_le_lem_582 (hR : aux_sym_9833.Field.AuxNs305.zmodDistExpDef L) : ∃ c : ℕ, ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc sc' : AuxStruct286)
    (g : aux_sym_6503) (p₀ : aux_sym_360 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxNs1035 w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.aux_sym_10933 k) sc'.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀)
      (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.M k) sc'.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : aux_sym_1797 → aux_sym_8728 w.D (G.aux_sym_10933 k)), AuxNs2909 X → aux_sym_2804 ((aux_sym_6957 r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.aux_sym_9065 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
        ((aux_sym_5531 (G.n - k) k τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M k) (G.aux_sym_7269 k o))) →
    aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
             (aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, h_step_34892⟩ := dist_le_lem_331 hR
  obtain ⟨c₂, h_step_45126⟩ := dist_le_lem_109 hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ aux_sym_7719 aux_sym_1930 aux_sym_7333 aux_sym_6957 aux_sym_5531 aux_sym_5952 N₀ _ hN₀ h_step_32787 hA κ hκ h_step_30688 hpos
  obtain ⟨A, h_step_37854, h_step_9887, h_step_32240⟩ := hA
  have hF₁ : G.AuxNs1035 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.of_alg_hom_lem_2 (by omega)
  have hF₂ : G.AuxNs1035 w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.of_alg_hom_lem_2 (by omega)
  have h_step_50360 : G.AuxNs1035 w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.of_alg_hom_lem_2 (by omega)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_51409 : (100 : ℝ) ≤ sc'.T := sc'.aux_sym_5686
  have h_step_45916 : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [hd, w.finrank_card_eq_lem]
    exact_mod_cast Module.finrank_pos
  have h_step_53568 : d ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ sc'.T := hF.aux_sym_7415.2.2.2
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := le_trans aux_sym_1538 h_step_53568
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact h_step_49661
  have h_step_52935 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.finrank_card_eq_lem]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have h_step_14865 : sc'.T ^ 4 ≤ (G.u : ℝ) := h_step_50360.fld_2973
  have h_step_4220 : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) h_step_14865
  have h_step_41824 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have h_step_13830 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_step_4220]
    have h_step_31637 : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans h_step_41824 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := h_step_31637.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left h_step_14865 (by positivity)
  have h_step_44784 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have h_step_21014 : (G.N : ℝ) * w.aux_sym_9065 ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_step_44784, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_step_32240
  set h_step_28 : ℝ := (G.n : ℝ) / G.u + G.N * w.aux_sym_9065 ^ 2 * A * N₀ / G.M 0 with h_step_13612
  have h_step_8159 : 0 ≤ h_step_28 := by positivity
  have h_step_37143 : h_step_28 ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have h_step_26069 : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans h_step_49552 (le_self_pow₀ aux_sym_9572 (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : h_step_28 ≤ 1 / 2 := le_trans h_step_37143 h_step_26069
  obtain ⟨gc, aux_sym_5372, aux_sym_8786, h_step_21911, h_step_43800⟩ := G.aux_lem_8330 hN₀ h_step_37854 h_step_9887
  have hB := h_step_34892 w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ aux_sym_6957 aux_sym_5531
  have hsplit := dist_le_of_alg_hom_lem_2 w G C hF aux_sym_1930 aux_sym_5531
  have hB' : dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂
        G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂
        G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)))
        ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.aux_sym_195 p₀).dist_nnreal_eq_zero_lem _ _).1.trans (aux_sym_6440.dist_le_lem_184 (w.aux_sym_195 p₀).aux_sym_1852 _ _)).trans ?_
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ h_step_45916, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit h_step_45916
    have h2 := dist_triangle ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂
        G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957))
    linarith
  have hS : ∀ j < G.N, dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (gc j • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    h_step_45126 w sc' g p₀ τ₀ τ₁ (G.aux_decl_747 j hj) C G₀ e₀ ε₀ (hF₂.aux_decl_747 j hj) aux_sym_6957 (gc j) (fun k hk => (aux_sym_8786 j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    nlinarith
  have h_step_13241 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := le_of_dist_log_lem w sc' g p₀ G C aux_sym_6957 aux_sym_5531 aux_sym_1930 N₀ gc aux_sym_5372 h_step_43800 (fun j hj => h_step_21911.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos h_step_13241 hu
  have hvol := ((w.aux_sym_195 p₀).dist_nnreal_eq_zero_lem
    (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) 0).2.1
  have h_step_31006 : Real.log (Fintype.card (aux_sym_8728 w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_step_32787
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have aux_sym_3785 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have hsum := aux_sym_9833.Field.AuxNs305.dist_log_le_of_card_lem w p₀ _ hvol (fun (j : Fin G.N) => aux_sym_5372 j) h_step_21911 aux_sym_4786.le h_step_31006 hε aux_sym_3785 (fun j => hcop j j.2)
  have hX : aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold AuxNs6046.aux_sym_6969
    have h0 := aux_sym_9833.eq_zero_of_finset_lem_48 (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc aux_sym_2804 (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 => (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (G.X h_step_11866.1))
        = dist (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 => (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (G.X h_step_11866.1))
            (aux_sym_4518 (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ h_step_11866 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (G.X h_step_11866.1)) 0 :=
          dist_sum_le_of_finset_lem_2 _ _ _
      _ ≤ ∑ h_step_28790 ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun h_step_11866 h_step_36527 => aux_sym_5952 _ _ _ _
            (G.aux_lem_26877 (Finset.mem_range.1 (Finset.mem_product.1 h_step_36527).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [h_step_52935]
  have hD : dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) AuxNs423.o ≤
      g.β * aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) := by
    rw [(w.aux_sym_195 p₀).dist_eq_lem_21]
    calc aux_sym_2804 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957).aux_sym_2728
        ≤ aux_sym_2804 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) :=
          aux_sym_6440.aux_le_lem_2853 (w.aux_sym_195 p₀).aux_sym_1852 _
      _ = g.β * aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) := by
          rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ h_step_45916]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos aux_sym_4786 a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ aux_sym_9572 hab
  have h_step_54068 : aux_sym_2300 h_step_28 sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : h_step_28 ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans h_step_37143 (key _ _ (by norm_num))
    have h_step_14262 : h_step_28 * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc h_step_28 * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right h_step_37143 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := GaloisNumberFieldNs40.aux_le_lem_5282 h_step_8159 hε.le hu hx h_step_14262
    linarith
  have hF0 : 0 ≤ aux_sym_2300 h_step_28 sc'.T := Real.sqrt_nonneg _
  have h_step_43530 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have h_step_12595 : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_step_14865
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) h_step_51409
    linarith
  have h_step_19339 : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [AuxNs6046.M, AuxNs6046.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have h_step_14570 : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) h_step_19339
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  have h_step_8984 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have h_step_25893 : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg h_step_8984 aux_sym_6653) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left h_step_14570 aux_sym_6653
    have aux_sym_755 : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right h_step_8984 aux_sym_1538
  have h_step_51629 : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact h_step_30688
  have h_step_54353 : 0 ≤ aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957) := dist_nonneg
  exact LogNs3.le_of_log_lem_41 (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := aux_sym_2300 h_step_28 sc'.T)
    (X := aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957))
    (D := dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) AuxNs423.o)
    (h_step_22525 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (h_step_17793 := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.aux_sym_9065) h_step_49552 hT' hN1 hN2 hβ aux_sym_7719 h_step_8984 hnm h_step_25893 hκ h_step_51629 hF0 h_step_54068 h_step_54353 hX
    dist_nonneg hD le_rfl le_rfl (by linarith) h_step_14040 hsum

end aux_sym_9833.Field.AuxNs6046
