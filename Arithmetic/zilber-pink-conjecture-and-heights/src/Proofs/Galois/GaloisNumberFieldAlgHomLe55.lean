module
public import Proofs.Galois.GaloisNumberFieldAlgHom32
public import Proofs.Metric.ZmodDistLogLe18
import Proofs.Galois.GaloisNumberFieldFinrankEq11
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_dist_log_lem_2 (w : AuxNs1686 L) (p : aux_sym_360 L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : aux_sym_1797 → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : auxDef_4947) (pB aux_sym_861 J₀ : w.W.M.F) (β : ℝ≥0) {T τ h_step_22525 h_step_17793 K : ℝ}
    (hτ : aux_sym_297 (fun o => aux_decl_574 γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (aux_sym_5952 : (β : ℝ) * aux_sym_6129 (aux_sym_9505 w.W V) J₀ - K ≤ aux_sym_6129 (aux_sym_9505 w.W V) (β • pB))
    (h_step_34892 : dist ((w.aux_sym_195 p).aux_sym_344 (β • pB)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) ≤ h_step_22525)
    (hshift : dist ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) ≤ h_step_17793) :
    (β : ℝ) * aux_sym_6129 (aux_sym_9505 w.W V) J₀ - (K + √T * (h_step_22525 + h_step_17793) + 2 * aux_sym_2300 τ T * (β * aux_sym_2804 aux_sym_861)) ≤
      (w.aux_sym_195 p).b (aux_sym_9505 w.W Y') ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) := by
  have hm : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans w.W.mass
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_47938 : ∀ {Z : aux_sym_1797 → Γ}, Loc Z → (aux_sym_9505 w.W Z).aux_sym_181 = 0 := fun aux_sym_5944 => (w.W.aux_eq_zero_lem_665 (aux_lem_15041 aux_sym_5944)).1
  have h_step_14260 : ∀ {Z : aux_sym_1797 → Γ}, Loc Z → aux_sym_2804 (aux_sym_9505 w.W Z).aux_sym_2728 ≤ √T := by
    intro Z aux_sym_5944
    have h1 : aux_sym_2804 (aux_sym_9505 w.W Z).aux_sym_2728 ^ 2 = H Z := by rw [aux_sym_6440.aux_eq_lem_10909 hm, h_step_47938 aux_sym_5944, aux_eq_lem_12804 aux_sym_5944]; ring
    have h2 := aux_sym_9833.AuxNs1641.log_card_le_lem_107 aux_sym_5944
    rw [← Real.sqrt_sq (aux_sym_6881 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.aux_sym_195 p).aux_sym_10069 ((w.aux_sym_195 p).aux_sym_344 (β • pB)) = 0 := ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (β • pB) 0).2.1
  have aux_sym_3543 : (w.aux_sym_195 p).aux_sym_10069 ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) = 0 := ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (β • aux_sym_861) 0).2.1
  have h_step_38136 : (w.aux_sym_195 p).aux_sym_10069 ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) = 0 :=
    ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (β • (γ • aux_sym_861)) 0).2.1
  have s2 : aux_sym_6129 (aux_sym_9505 w.W V) (β • pB) ≤ (w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • pB)) := by
    have h := ((w.aux_sym_195 p).dist_eq_zero_lem_4 (aux_sym_9505 w.W V) (β • pB)).1
    rw [aux_sym_6440.aux_eq_lem_6867 hm, h_step_47938 hV, zero_mul, sub_zero] at h
    exact h
  have aux_sym_7098 : (w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • pB)) ≤
      (w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) + √T * h_step_22525 := by
    have h := aux_sym_9833.AuxNs1641.dist_le_lem_220 (w.aux_sym_195 p) (aux_sym_9505 w.W V) hv1 aux_sym_3543
    have h' : aux_sym_2804 (aux_sym_9505 w.W V).aux_sym_2728 * dist ((w.aux_sym_195 p).aux_sym_344 (β • pB)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) ≤ √T * h_step_22525 :=
      mul_le_mul (h_step_14260 hV) h_step_34892 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • pB)) -
      (w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)))]
  have aux_sym_9858 : (w.aux_sym_195 p).b (aux_sym_9505 w.W V) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) =
      (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) := by
    have e2 : w.W.aux_sym_192 γ (aux_sym_9505 w.W V) = aux_sym_9505 w.W (aux_decl_574 γ V) := by rw [← AuxStruct53.aux_eq_lem_22]; exact aux_sym_7913 γ hV
    have aux_sym_7858 : (w.aux_sym_2198 p).aux_decl_812 γ ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) = (w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861)) := by
      rw [← w.toAuxStruct6.aux_sym_3378 p γ, w.W.eq_of_nnreal_lem_290, ← AuxStruct53.aux_eq_lem_22]
    rw [← w.toAuxStruct6.aux_sym_1591 p γ (aux_sym_9505 w.W V), e2, aux_sym_7858]
  have aux_sym_4813 : (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) ≤
      (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) + √T * h_step_17793 := by
    have h := aux_sym_9833.AuxNs1641.dist_le_lem_220 (w.aux_sym_195 p) (aux_sym_9505 w.W (aux_decl_574 γ V)) h_step_38136 aux_sym_3543
    have h' : aux_sym_2804 (aux_sym_9505 w.W (aux_decl_574 γ V)).aux_sym_2728 * dist ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) ≤
        √T * h_step_17793 := mul_le_mul (h_step_14260 (hV.aux_decl_574 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • (γ • aux_sym_861))) -
      (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)))]
  have aux_sym_2697 : (w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) ≤
      (w.aux_sym_195 p).b (aux_sym_9505 w.W Y') ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) + 2 * aux_sym_2300 τ T * (β * aux_sym_2804 aux_sym_861) := by
    have h := aux_sym_9833.AuxNs1641.dist_le_lem_108 (w.aux_sym_195 p) (aux_sym_9505 w.W (aux_decl_574 γ V)) (aux_sym_9505 w.W Y') aux_sym_3543
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (aux_sym_9505 w.W (aux_decl_574 γ V)).aux_sym_2728 (aux_sym_9505 w.W Y').aux_sym_2728 ≤ 2 * aux_sym_2300 τ T :=
      le_trans (aux_sym_6440.dist_le_lem_184 hm _ _) (dist_le_of_log_card_lem_3 w.W (hV.aux_decl_574 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) AuxNs423.o ≤ β * aux_sym_2804 aux_sym_861 := by
      rw [(w.aux_sym_195 p).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871]
      have h1 := aux_sym_6440.aux_eq_lem_10909 hm aux_sym_861
      have h2 : aux_sym_2804 aux_sym_861.aux_sym_2728 ≤ aux_sym_2804 aux_sym_861 :=
        (sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [h1]; nlinarith [sq_nonneg aux_sym_861.aux_sym_181])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * aux_sym_2300 τ T := by unfold aux_sym_2300; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.aux_sym_195 p).b (aux_sym_9505 w.W (aux_decl_574 γ V)) ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)) -
      (w.aux_sym_195 p).b (aux_sym_9505 w.W Y') ((w.aux_sym_195 p).aux_sym_344 (β • aux_sym_861)))]
  have hB : 0 ≤ h_step_22525 := le_trans dist_nonneg h_step_34892
  linarith

end aux_sym_9833.Field.AuxNs305

namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem aux_lem_29160 (G : AuxNs6046 b c) (aux_sym_1930 : 0 < G.n) (j : ℕ) :
    auxDef_10189 (G.auxDef_10203 j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.aux_sym_491 i o, G.aux_sym_1100 i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have aux_sym_5944 : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [auxDef_10203, aux_sym_5944]
  | succ j ih => simp only [auxDef_10203, hX (G.n - (j + 1)) (by omega), ih]

theorem le_of_dist_log_lem (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (p₀ : aux_sym_360 L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (aux_sym_1930 : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {h_step_28 : ℝ} (gc : ℕ → auxDef_4947) (aux_sym_5372 : ℕ → aux_sym_1797 → aux_sym_8728 w.D N₀)
    (h_step_43800 : ∀ j < G.N, aux_sym_297 (fun o => aux_decl_574 (gc j) (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o)) o ≠ aux_sym_5372 j o) ≤ h_step_28)
    (h_step_36842 : ∀ j < G.N, Loc (aux_sym_5372 j))
    {h_step_22525 h_step_17793 κ : ℝ} (hκ : 0 ≤ κ)
    (h_step_34892 : dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂
        G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)))
      ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤ h_step_22525)
    (hshift : ∀ j < G.N,
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • (gc j • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)))
        ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤ h_step_17793)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
        ((aux_sym_5531 (G.n - k) k τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M k) (G.aux_sym_7269 k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : h_step_28 ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
          (aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (h_step_22525 + h_step_17793) +
          2 * aux_sym_2300 h_step_28 sc.T * g.β *
            aux_sym_2804 (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) ≤
      (w.aux_sym_195 p₀).b (aux_sym_9505 w.W (aux_sym_5372 j))
        ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.fld_2271.le
  have hloc : Loc (G.aux_sym_7269 0) := Loc.aux_decl_1006 G.aux_sym_4795.1 (G.aux_lem_29160 aux_sym_1930 (G.n - 0))
  have hV : Loc (fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o)) := hloc.comp (zmodDef_268 (w.aux_decl_33 1) N₀)
  have h_step_48054 : Real.log 2 + Real.log (Fintype.card (aux_sym_8728 w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (aux_sym_8728 w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [aux_sym_8728, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have h_step_43967 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [AuxStruct6.finrank_card_eq_lem_3 w.toAuxStruct6, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, h_step_43967]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have aux_sym_5952 : ((g.β.toNNReal : ℝ≥0) : ℝ) * aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
      (aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
        (g.β.toNNReal • (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂
          G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)) := by
    rw [aux_sym_10020.eq_of_nnreal_lem_359, hβ]
    have h1 := aux_lem_27896 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
      (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) (G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)
    have h2 : ∑ h_step_11866 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
          ((aux_sym_5531 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M h_step_11866.1) (G.aux_sym_7269 h_step_11866.1 o)) ≤
        aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o)) (G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) :=
      sum_lem_175 _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun h_step_11866 => aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
        ((aux_sym_5531 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M h_step_11866.1) (G.aux_sym_7269 h_step_11866.1 o))) (-κ)
      (fun h_step_11866 hk => by
        obtain ⟨aux_sym_6640, -⟩ := Finset.mem_product.1 hk
        obtain ⟨aux_sym_11025, aux_sym_6142⟩ := Finset.mem_sdiff.1 aux_sym_6640
        exact hpos h_step_11866.1 (Nat.pos_of_ne_zero (by simpa using aux_sym_6142)) (Finset.mem_range.1 aux_sym_11025) h_step_11866.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 =
        aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o) := rfl
    rw [htop] at h1
    have h_step_7688 : aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
        (aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        aux_sym_6129 (aux_sym_9505 w.W fun o => zmodDef_268 (w.aux_decl_33 1) N₀ (G.aux_sym_7269 0 o))
          ((aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) ⊞₂
            G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left h_step_7688 g.fld_2271.le
    rw [mul_sub] at this
    linarith
  have key := aux_sym_9833.Field.AuxNs305.le_of_dist_log_lem_2 w p₀ hV (h_step_36842 j hj) (gc j)
    (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂ G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)
    (G.aux_sym_6969 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_6957)
    (aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o))
    g.β.toNNReal (h_step_43800 j hj) hu h_step_48054 aux_sym_5952 h_step_34892 (hshift j hj)
  rw [hβ] at key
  linarith

end aux_sym_9833.Field.AuxNs6046
