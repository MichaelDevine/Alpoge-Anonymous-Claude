module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureGaloisNumberField22
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Galois.GaloisNumberFieldFinrankLt
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.General.LogEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1707

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs5072

theorem of_nnreal_lem_284 (v : aux_sym_9833.AuxNs1686) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (E : σ × τ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o) :
    v.aux_decl_413 P n a E =
      aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun β => v.aux_decl_194 P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have h_step_23314 := aux_lem_23252 hE
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_722 hE) (x := fun i => zmodPrimeNnrealDef_6 (v.sys P h7) n (a i) (E i))
    fun i => ⟨(aux_sym_9833.Cone.aux_sym_460 (v.sys P h7) (ha i)).aux_sym_3123 _ (h_step_23314 i),
      (aux_sym_9833.Cone.aux_sym_460 (v.sys P h7) (ha i)).eqv.aux_sym_35 (h_step_23314 i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      v.aux_decl_194 P n b F = (v.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (v.sys P h7) n b F) := fun b F => by
    rw [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
  have e1 := aux_sym_9833.Core.eq_of_finset_lem_235 (v.core P) Finset.univ (fun i => zmodPrimeNnrealDef_6 (v.sys P h7) n (a i) (E i))
  have aux_sym_7858 := aux_sym_9833.Core.eq_of_finset_lem_235 (v.core P) Finset.univ
    (fun α => aux_sym_4518 Finset.univ fun β => zmodPrimeNnrealDef_6 (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun β => zmodPrimeNnrealDef_6 (v.sys P h7) n (a (α, β)) (E (α, β))) =
      aux_sym_4518 Finset.univ fun β => v.aux_decl_194 P n (a (α, β)) (E (α, β)) := fun α => by
    rw [aux_sym_9833.Core.eq_of_finset_lem_235]; simp only [hc]
  calc v.aux_decl_413 P n a E = (v.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [aux_sym_9833.AuxNs1686.aux_decl_413, hc]
    _ = (v.core P).aux_decl_62 (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun β =>
          zmodPrimeNnrealDef_6 (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [AuxNs938.finset_eq_lem_2 hK (w := fun i => zmodPrimeNnrealDef_6 (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [aux_sym_7858]; simp only [e2]

end AuxNs5072

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_le_of_nnreal_lem_4 {w : AuxNs1686 L} {sc : AuxStruct286} {S G : ℝ} (hreg : w.AuxNs6363 sc.ω S G) (hc : w.aux_sym_9065 ≤ sc.T)
    (hST : S ≤ sc.T) (h_step_6125 : sc.e ≤ S⁻¹ ^ 14) (h_step_32063 : sc.τ ≤ aux_sym_358 S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3532 sc (q α) (a α))
    (h_step_23319 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α))
    (hX : AuxNs2909 (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.algHomNnrealFinsetDef J X) ≤ S⁻¹ ∧
      sc.ω.AuxNs6603 S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        w.algHomZmodDef_5 P sc.n sc.τ E (fun α => w.algHomDef_175 1 (X α)) →
          dist (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) (w.aux_sym_345.aux_decl_413 P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.AuxStruct101 sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.aux_sym_10381
  have he0 : 0 < sc.e := sc.aux_sym_1729
  obtain ⟨h_step_45997, -⟩ := (aux_iff_lem_1763 (E := X)).mp hX
  obtain ⟨N₁, h_step_1068⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, h_step_38169⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [h_step_1068]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [h_step_38169]; exact le_max_right _ _
  have h_step_6970 : Fintype.card σ ≤ N₂ := by rw [h_step_38169]; exact le_max_left _ _
  have h_step_27621 : Fintype.card w.D = N₁ := by
    rw [h_step_1068, w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_13127 : w.aux_sym_9065 ≤ S := (le_self_pow₀ (aux_sym_1538.trans hdc) (by norm_num)).trans hreg.2.2
  have h_step_17316 : (N₁ : ℝ) ≤ S := by rw [← h_step_27621]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [h_step_38169, h0]
      rw [this, Nat.cast_one, mul_one]; exact h_step_17316
    · have : N₂ = Fintype.card σ := by rw [h_step_38169]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at h_step_23319
      rw [this, h_step_1068, mul_comm]; exact h_step_23319
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := h_step_6125.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.aux_sym_9065 * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.aux_sym_9065 * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨h_step_23900, h_step_42910, h_step_47988, h_step_28603, h_step_20872, h_step_2709, hR, hB⟩ := LogNs8.aux_sym_3465 (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM h_step_13127 aux_sym_1538 hdc he0
    h_step_6125 sc.fld_1990 hS₁ hB₁ hS₂ he₂ hB₂
  have aux_sym_6716 : ∀ α, w.aux_sym_49 (w.aux_sym_8035 (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.AuxNs6603 (S⁻¹ ^ 3) fun P => dist (w.aux_sym_27 P (w.aux_sym_8035 (J α) (X α)))
        (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N₁) (by rw [h_step_1068]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').aux_sym_3123 _ (h_step_45997 α)).aux_sym_181)
      (fun τ' _ => aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w ((J α τ').approx _ (h_step_45997 α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ h_step_23900
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have aux_sym_4296 := aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_lem_27160 w J X h_step_45997
  obtain ⟨hA, hC⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N₂) (Finset.card_univ.le.trans h_step_6970) hN₂
    (fun α => w.aux_sym_8035 (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (aux_sym_4296.1 α).2.aux_sym_181) (fun α _ => (aux_sym_6716 α).1)
    (fun _ _ => le_rfl) h_step_28603 h_step_47988 h_step_20872 h_step_2709 (by positivity) hS₂ h_step_42910
  simp only [one_smul] at hA hC
  obtain ⟨hdist, h_step_29987, h_step_41736⟩ := LogNs8.aux_le_lem_8524 (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast h_step_6970) hM he0.le h_step_6125
  obtain ⟨y, hy, h_step_33282⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w hA hR hB h_step_41736
  refine ⟨y, hy, h_step_33282, ?_⟩
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (h_step_45997 i.1))
  have h_step_835 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (aux_sym_6716 α).2)
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_33781 h_step_835) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← h_step_1068]
    linarith
  rintro P hP ⟨⟨h_step_43576, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have aux_sym_4735 : AuxNs2909 (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.AuxNs4512 P sc.n sc.τ (E (α, τ')) (fun o => aux_sym_1850 (w.aux_decl_33 τ') (X α o)) := by
    intro α τ'
    refine ⟨(aux_iff_lem_1763.mp aux_sym_4735).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have h_step_55675 : (fun o => E (α, τ') o ≠ w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • w.algHomDef_175 1 (X α) o) := by
      funext o; rw [← w.eq_of_alg_hom_lem_149 τ' (X α) o]
    rw [h_step_55675]; exact h
  have aux_sym_10493 := AuxNs5072.of_nnreal_lem_284 w.aux_sym_345 h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).aux_sym_3831) E aux_sym_4735
  have aux_sym_5488 : dist (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P (w.aux_sym_8035 (J α) (X α)))
      (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have aux_sym_7472 : ∀ α, dist (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α)))
      (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      h_step_43576 (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_1068]
  have h_step_56180 : dist (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α)))
      (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ((Finset.sum_le_sum fun α _ => aux_sym_7472 α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [aux_sym_10493]
  calc dist (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X))
        (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.aux_sym_27 P (w.algHomNnrealFinsetDef J X)) (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P (w.aux_sym_8035 (J α) (X α))) +
          dist (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P (w.aux_sym_8035 (J α) (X α)))
            (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α))) +
          dist (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P ((J α τ').Y (X α)))
            (aux_sym_4518 Finset.univ fun α => aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc aux_sym_5488 h_step_56180
    _ ≤ S⁻¹ := hdist

end aux_sym_10207.AuxNs214.AuxNs1707
