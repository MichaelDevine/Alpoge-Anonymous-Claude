module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodFilterLe13
public import Proofs.Measure.MeasureLogSqrtLe13
public import Proofs.Measure.MeasureMatrixZmodLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs74

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

open aux_sym_10207.AuxNs5630

section AuxNs5259

variable {w : aux_sym_9833.AuxNs1686} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem dist_finset_eq_zero_of_zmod_lem {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (Q i) a) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} (hB : AuxNs2909 B) {K : ℝ} (hK : 0 < K)
    (hF : AuxNs3837 K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, AuxNs2068 τ' (E' α) (aux_sym_1850 fun o => aux_decl_229 b (B o) α)) →
        dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => aux_decl_229 b (B o) α)))
          (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.aux_decl_194 P sc.n a (E' α)) ≤ err)
    (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.auxDef_6224 P ((nnrealDef_22 (κ := κ) J (some b)).Y B))
        ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun k : Fin κ =>
          zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (aux_sym_4518 Finset.univ fun k : Fin κ =>
          zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).aux_sym_181 = 0 := by
  classical
  have h_step_44198 : AuxNs2909 fun o α =>
      aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    aux_sym_1069.aux_lem_17925 hE.1 (Equiv.ofBijective _ (aux_bijective_lem_53 (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have h_step_24901 : ∀ α : AuxStruct196 κ m, AuxNs2068 τ' (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (aux_sym_1850 fun o => aux_decl_229 b (B o) α) := fun α =>
    ⟨(aux_iff_lem_1763.1 h_step_44198).1 α, (le_of_zmod_lem_76 hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ h_step_24901
  obtain ⟨𝒦, h_step_40407, hmem, hIn⟩ := aux_lem_6258 (w := w) h7 (J 0).aux_sym_3831 h_step_44198
  have aux_sym_8526 := nnreal_finset_of_zmod_lem_5 h7 (J 0).aux_sym_3831 b E h_step_44198 h_step_40407 hmem
  have hcone : (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.aux_decl_194 P sc.n a
      (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        zmodPrimeNnrealDef_6 (w.sys P h7) sc.n a
          (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.eq_of_finset_lem_235]
    refine aux_eq_lem_11186 fun α _ => ?_
    rw [Core.eq_of_nnreal_lem_250]
    simp only [AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [aux_sym_8526, ← hcone]
    exact hd
  · rw [aux_sym_8526]
    exact AuxNs3846.aux_sym_181 (hIn _ (h_step_40407.aux_mem_lem_868 fun α _ => h_step_40407.smul _ _ (hmem α)))

private theorem dist_finset_eq_zero_of_zmod_lem_2 {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (Q i) a) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, AuxNs2068 τ' (E' α) (aux_sym_1850 fun o => zmodDef_267 (B o) α)) →
        dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => zmodDef_267 (B o) α)))
          (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.aux_decl_194 P sc.n a (E' α)) ≤ err)
    (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.auxDef_6224 P ((nnrealDef_22 (κ := κ) J none).Y B))
        ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun k : Fin κ =>
          zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (aux_sym_4518 Finset.univ fun k : Fin κ =>
          zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).aux_sym_181 = 0 := by
  classical
  set σ : AuxStruct196 κ m ≃ AuxStruct196 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have h_step_44198 : AuxNs2909 fun o (α : AuxStruct196 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := aux_sym_1069.aux_lem_17925 hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have h_step_50981 : ∀ α, AuxNs2909 (E α) := fun α => (aux_iff_lem_1763.1 hE.1).1 α
  have h_step_24901 : ∀ α : AuxStruct196 κ m, AuxNs2068 τ' (E (α.1, Fin.rev α.2)) (aux_sym_1850 fun o => zmodDef_267 (B o) α) := fun α =>
    ⟨h_step_50981 _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ h_step_24901
  obtain ⟨𝒦, h_step_40407, hmem, hIn⟩ := aux_lem_6258 (w := w) h7 (J 0).aux_sym_3831 h_step_44198
  have aux_sym_8526 := nnreal_finset_of_zmod_lem_6 h7 (J 0).aux_sym_3831 E h_step_50981 h_step_40407 hmem
  have hcone : (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.aux_decl_194 P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        zmodPrimeNnrealDef_6 (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.eq_of_finset_lem_235]
    refine aux_eq_lem_11186 fun α _ => ?_
    rw [Core.eq_of_nnreal_lem_250]
    simp only [AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [aux_sym_8526, ← hcone]
    exact hd
  · rw [aux_sym_8526]
    exact AuxNs3846.aux_sym_181 (hIn _ (h_step_40407.aux_mem_lem_868 fun α _ => h_step_40407.smul _ _ (hmem α)))

end AuxNs5259

private theorem aux_le_lem_8799 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h1 := (sc.aux_sym_7862 P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P₀ hP₀
  linarith


theorem zmod_dist_eq_zero_lem : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q), AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
        AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.auxDef_6224 P ((nnrealDef_22 (κ := κ) J (aux_sym_115 v)).Y B))
            ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun k : Fin κ =>
              zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (aux_sym_115 v))) ≤ aux_sym_7357.aux_decl_302 sc 2 ∧
          (aux_sym_4518 Finset.univ fun k : Fin κ =>
              zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (aux_sym_115 v)).aux_sym_181 = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g h_step_31412 Θ hΘ h_step_41210 κ m hm1 h_step_22233 h_step_14765 Q _ hF _ a J B hB
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have h_step_50953 : sc.e ≤ (sc.T ^ 20)⁻¹ := h_step_31412.aux_sym_7415.1.1
  have h_step_37521 : g.β⁻¹ ≤ sc.τ := h_step_31412.aux_sym_7415.1.2
  have h_step_31128 := sc.aux_sym_3445
  have h_step_45916 := g.fld_2271
  have aux_sym_7601 : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans h_step_41210
  have h_step_25893 : (m : ℝ) ≤ sc.T := h_step_22233.trans aux_sym_7601
  have h_step_30688 : (κ : ℝ) ≤ sc.T := h_step_14765.trans aux_sym_7601
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by simp [AuxStruct196]
  have h_step_18868 : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul h_step_30688 this (by positivity) aux_sym_4786.le
    nlinarith
  have aux_sym_4271 : (Fintype.card (AuxStruct196 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
    nlinarith
  have h_step_43070 : (m : ℝ) ≤ sc.G := h_step_25893.trans h_step_41943
  have h_step_44386 : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h_step_2717 : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul h_step_25893 h_step_50953 he0.le aux_sym_4786.le).trans h_step_44386
  have h_step_12318 := aux_le_lem_1943 hT he0.le h_step_50953 h_step_31128.le sc.fld_2523 h_step_25893
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with h_step_6619
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [h_step_6619]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with h_step_23840
  have hK0 : 0 < K := by positivity
  have h_step_39663 : sc.τ ≤ 1 := by linarith
  have h_step_54709 : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ h_step_45916 h_step_31128).1 h_step_37521
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ h_step_31128).2 h_step_39663
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_step_45916.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 h_step_31128).2 (by linarith)
  have hY := aux_le_lem_8799 sc
  have h_step_9247 : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have h_step_26913 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := h_step_9247 i
    nlinarith
  have hwt : ∀ α : AuxStruct196 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have h_step_18364 : ∀ b : ℤ, ∀ α : AuxStruct196 κ m, AuxNs2909 fun o => aux_decl_229 b (B o) α := fun b α =>
    (aux_iff_lem_1763.1 (aux_sym_1069.aux_lem_17925 hB (Equiv.ofBijective _ (aux_bijective_lem_53 (κ := κ) (Q := Q) b)))).1 α
  have h_step_55049 : ∀ α : AuxStruct196 κ m, AuxNs2909 fun o => zmodDef_267 (B o) α := fun α =>
    (aux_iff_lem_1763.1 (aux_sym_1069.aux_lem_17925 hB (Equiv.ofBijective _ (aux_bijective_lem_32 (κ := κ) (Q := Q))))).1 α
  have M0 := zmod_dist_le_lem_13 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => aux_decl_229 (-1) (B o) α)
    (h_step_18364 (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 aux_sym_4271 h_step_43070 h_step_2717
  have aux_sym_1090 := zmod_dist_le_lem_13 (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => aux_decl_229 (-2) (B o) α)
    (h_step_18364 (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 aux_sym_4271 h_step_43070 h_step_2717
  have M2 := zmod_dist_le_lem_13 (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => zmodDef_267 (B o) α) h_step_55049 (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 aux_sym_4271 h_step_43070 h_step_2717
  have h_step_45126 : ((Fintype.card (AuxStruct196 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have h_step_36220 : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (AuxStruct196 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) h_step_50953 he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have aux_sym_6142 : 0 ≤ aux_sym_406 (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_step_1806 := aux_le_lem_3994 hT he0.le h_step_50953 hN2 hm0 h_step_25893 aux_sym_6142 (aux_le_lem_7232 hT)
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω M0 aux_sym_1090) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := dist_finset_eq_zero_of_zmod_lem (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) h_step_26913 h0 E hE
    exact ⟨h.1.trans h_step_1806, h.2⟩
  · have h := dist_finset_eq_zero_of_zmod_lem (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) h_step_26913 h1 E hE
    exact ⟨h.1.trans h_step_1806, h.2⟩
  · have h := dist_finset_eq_zero_of_zmod_lem_2 (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans h_step_1806, h.2⟩

end aux_sym_10207.Filter.MeasureZmodNs74
