import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_lem_1750 {σ : Type} [Finite σ] (Z : σ → auxDef_263) (aux_sym_5944 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp f

private theorem aux_eq_lem_16069 {σ τ : Type} (g : aux_sym_4202) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263) :
    auxDef_1178 g (aux_sym_387 φ Z) = aux_sym_387 φ (auxDef_1178 g Z) :=
  rfl

theorem aux_lem_9562 : auxDef_343 := by
  intro h_step_45265 h_step_14868 h_step_25942 h_step_4834 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_step_23605, -, -, -, -, h_step_54579, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_34248,
    h_step_47995, -, -, -, -, -⟩ := aux_sym_5167.E.aux_lem_24737
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨aux_sym_8722, h_step_37022, h_step_30822⟩, h_step_16045, -⟩ := h_step_4834 K dep τ hN hS R q m hG
  have h_step_18731 := h_step_45265 K dep τ hN hS
  have aux_sym_9614 := h_step_14868 K dep τ hN hS
  have aux_sym_5944 : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have hπ := hN.aux_sym_10912.1
  have h_step_7988 : AuxNs163 (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_15592 : ∀ (β : aux_sym_788 dep) (I : K.C), |((y (G.aux_sym_788.aux_sym_73 β) I : ℤ) : ℝ)| *
      Real.exp (aux_decl_53 K dep (.inr (β, true)) + 2 * K.x * K.r + K.aux_sym_10236) ≤
        Real.exp (aux_decl_53 K dep (.inr (β, false))) := by
    intro β I
    simp only [aux_decl_53]
    calc |((y (G.aux_sym_788.aux_sym_73 β) I : ℤ) : ℝ)| * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.aux_sym_10236 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.aux_sym_1296 := Real.exp_le_exp.2 (by linarith [hN.aux_sym_9445.1, hN.aux_sym_9445.2.2.2.1])
  obtain ⟨aux_sym_3884, h_step_46954⟩ := ((h_step_25942 K hN).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 h_step_18731.card.1).2.2
    (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.aux_sym_788.aux_sym_73 β)) h_step_7988 h_step_15592
  have hW : aux_sym_10349 (auxDef_1178 aux_sym_3884 R.Z) (aux_sym_387 (auxDef_13614 K dep y) R.Z) (K.π / 4) := h_step_46954
  have h_step_1476 : aux_sym_10349 (auxDef_1178 aux_sym_3884 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : aux_sym_404 K dep × K.C) (ω : aux_sym_1797) => aux_sym_387 (auxDef_13614 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_step_23605 _ _ _ hW fun (x : aux_sym_404 K dep × K.C) v => v (.inl x.1, x.2)
  have h_step_46409 : (fun (x : aux_sym_404 K dep × K.C) (ω : aux_sym_1797) => aux_sym_387 (auxDef_13614 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact aux_sym_9614.fld_2439 y _ x.1 x.2
  rw [h_step_46409] at h_step_1476
  have h_step_2235 : dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) ≤ m * (3 * K.aux_sym_5656 60) :=
    h_step_16045 aux_sym_3884 (le_trans h_step_1476 (by linarith))
  refine ⟨aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722, ?_, ?_⟩
  ·
    have hdist : dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m) ≤
        2 * dist (aux_sym_8722 • R.aux_sym_283 q m) (R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
      calc dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m)
          = dist (aux_sym_3884 • aux_sym_8722 • R.aux_sym_283 q m) (aux_sym_8722 • R.aux_sym_283 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul aux_sym_8722, smul_inv_smul]
        _ ≤ dist (aux_sym_3884 • aux_sym_8722 • R.aux_sym_283 q m) (aux_sym_3884 • R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) +
            dist (R.aux_sym_283 q m) (aux_sym_8722 • R.aux_sym_283 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (aux_sym_8722 • R.aux_sym_283 q m) (R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
            rw [_root_.dist_smul, dist_comm (R.aux_sym_283 q m)]; ring
    have aux_sym_5417 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_step_23570 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.aux_sym_9445.1])
    have aux_sym_5952 := hN.aux_lt_lem_956
    have h_step_19138 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.aux_sym_5656 11 * K.J := by
      have h1 : K.L * K.aux_sym_5656 0 = K.aux_sym_5656 13 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 0
      have h2 : (K.Q : ℝ) ^ 2 * K.aux_sym_5656 13 = K.aux_sym_5656 11 := hN.aux_eq_lem_9808 rfl
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.aux_sym_5656 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_step_43772 : K.L * K.aux_sym_5656 60 = K.aux_sym_5656 73 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 60
    have h_step_8553 : K.aux_sym_5656 73 ≤ K.aux_sym_5656 11 := hN.aux_le_lem_9100 (by norm_num)
    have h_step_11541 : 100 * K.aux_sym_5656 11 ≤ K.aux_sym_5656 10 := hN.aux_le_lem_760 (by norm_num)
    have h_step_48702 := hN.aux_lt_lem_457 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.aux_lt_lem_1298.le 2) hN.aux_sym_9855.le))
        (mul_nonneg (by norm_num) (hN.aux_lt_lem_457 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.aux_sym_5656 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) aux_sym_5417
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60) := mul_le_mul_of_nonneg_right h_step_23570 hB
      _ = (4 * K.aux_sym_5656 11 + 3 * K.aux_sym_5656 73) * K.J := by
          linear_combination 4 * h_step_19138 + 3 * h_step_43772
      _ ≤ K.aux_sym_5656 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) aux_sym_5952.le
  ·
    have aux_sym_10280 : aux_sym_10349 (auxDef_1178 aux_sym_8722 R.F) (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2))
        (K.π / 4) :=
      h_step_23605 _ _ _ h_step_37022 fun (x : AuxStruct196 dep × K.C) v => v (aux_sym_363 K dep τ x.1, x.2)
    have h_step_1337 : ∀ x, Loc (auxDef_1178 aux_sym_8722 R.F x) := fun x => (aux_sym_5944 _).aux_decl_574 aux_sym_8722
    have h_step_55310 : ∀ x : AuxStruct196 dep × K.C, Loc (fun ω : aux_sym_1797 =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)) :=
      fun x => aux_lem_1750 R.Z aux_sym_5944 fun v =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) v (aux_sym_363 K dep τ x.1, x.2)
    have E2 := h_step_54579 _ _ _ aux_sym_3884 h_step_1337 h_step_55310 aux_sym_10280
    have aux_sym_6929 : aux_sym_10349 (auxDef_1178 aux_sym_3884 (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)))
        (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (auxDef_13614 K dep y fun α => R.Z α ω)
            (aux_sym_363 K dep τ x.1, x.2)) (K.π / 4) :=
      h_step_23605 _ _ _ hW fun (x : AuxStruct196 dep × K.C) v =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) v (aux_sym_363 K dep τ x.1, x.2)
    have aux_sym_3065 : (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (auxDef_13614 K dep y fun α => R.Z α ω)
            (aux_sym_363 K dep τ x.1, x.2)) =
        aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l))
          (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
            aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (aux_sym_9614.fld_1804 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [aux_sym_3065] at aux_sym_6929
    have E6 := h_step_23605 _ _ _ (h_step_34248 _ _ _ aux_sym_10280) fun (x : AuxStruct196 dep × K.C) v =>
      auxDef_1630 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) v x
    have T : aux_sym_10349 (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F))
        (aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) (auxDef_1178 aux_sym_8722 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_step_47995 _ _ _ _ _ (h_step_47995 _ _ _ _ _ E2 aux_sym_6929) E6
    have h_step_14732 : ∀ x, Loc (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F) x) := fun x => ((aux_sym_5944 _).aux_decl_574 aux_sym_8722).aux_decl_574 aux_sym_3884
    have h_step_45424 : ∀ x, Loc (aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l))
        (auxDef_1178 aux_sym_8722 R.F) x) := fun x =>
      aux_lem_1750 (auxDef_1178 aux_sym_8722 R.F) h_step_1337 fun v =>
        auxDef_1630 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) v x
    have E7 := h_step_54579 _ _ _ aux_sym_8722⁻¹ h_step_14732 h_step_45424 T
    have hInv : auxDef_1178 aux_sym_8722⁻¹ (auxDef_1178 aux_sym_8722 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : auxDef_1178 (aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) R.F = auxDef_1178 aux_sym_8722⁻¹ (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F)) := by
      rw [hComp, hComp]
    rw [aux_eq_lem_16069, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
