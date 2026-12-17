module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasurableMeasureZmod47
public import Proofs.Measure.MeasureZmodNnreal24
public import Proofs.Measure.MeasureZmodPrimeLe43
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureMatrixDet21
public import Proofs.ZMod.ZmodNnreal9
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Finset.LogNnrealFinsetEq2
public import Proofs.Measure.MeasureZmodNnreal10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1255

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

private theorem zmod_finset_le_of_nnreal_lem_3 (w : aux_sym_9833.AuxNs1686) (e : aux_sym_6449 Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, AuxNs5949 n (st α)) (hs : AuxNs5949 n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) {Γ : Type} (V : aux_sym_1797 → Γ) (hV : Loc V) :
    aux_sym_6129 (w.aux_decl_194 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.aux_decl_194 P n (st (e.lo ())) (E (e.lo ()))) (aux_sym_9505 (w.A.res P) V) ≤
      aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n s (E α)) (aux_sym_9505 (w.A.res P) V) := by
  have aux_sym_8036 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [aux_sym_9833.AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
    rw [← aux_sym_4249.aux_sym_1256.Core.aux_eq_lem_1073, ← aux_sym_9833.Core.eq_of_finset_lem_235, ← aux_sym_4249.aux_sym_1256.Core.aux_eq_lem_12468 (w.core P) hV,
      ((w.core P).aux_eq_lem_14581 _ _).1, ((w.core P).aux_eq_lem_14581 _ _).1]
    have key := aux_sym_10207.AuxNs204.zmod_le_of_matrix_det_lem (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ aux_sym_8036]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [aux_sym_9833.Cone.aux_decl_413]
    rw [huniv, aux_sym_4249.aux_sym_1256.AuxNs2796.aux_eq_lem_14272 aux_sym_8036]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at aux_sym_8036 ⊢
      generalize e.lo () = b at aux_sym_8036 ⊢
      fin_cases a <;> fin_cases b <;> simp at aux_sym_8036 ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at aux_sym_8036 ⊢
      generalize e.lo () = b at aux_sym_8036 ⊢
      fin_cases a <;> fin_cases b <;> simp at aux_sym_8036 ⊢
  · simp only [aux_sym_9833.AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
    rw [huniv, aux_sym_4249.aux_sym_1256.AuxNs2796.aux_eq_lem_14272 aux_sym_8036]

private theorem aux_lem_2793 (g : aux_sym_6503) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    AuxNs5949 n (AuxNs4137.nnrealFinsetIUnionDef g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AuxNs4137.nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold AuxNs4137.nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold AuxNs4137.nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold AuxNs4137.nnrealFinsetIUnionDef    aux_sym_9833.aux_sym_55
    simp [hjm]

private theorem le_of_nnreal_lem_22 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Pl h_step_43816 σ : Type} [Fintype σ]
    {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : AuxNs5511 c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ AuxNs4137.nnrealFinsetIUnionDef g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.aux_sym_3831 α).2.2.2 j (by omega)]; rfl)
  unfold AuxNs4137.nnrealFinsetIUnionDef aux_sym_9833.aux_sym_55
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem aux_le_lem_3743 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : aux_sym_6449 Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
        aux_sym_6129 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)))
          (aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨aux_sym_1123, hK⟩ := AuxNs4137.zmod_prime_le_lem_3 hS (c₁ + 1)
  obtain ⟨aux_sym_2847, h_step_21885⟩ := MeasureZmodNs15.aux_le_lem_4032 (c₁ + 4)
  refine ⟨max aux_sym_1123 aux_sym_2847, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_10233
  have h_step_55273 : aux_sym_1123 ≤ c := le_trans (le_max_left _ _) hc
  have hcR : aux_sym_2847 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have hV : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) :=
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ h_step_10233
  have aux_sym_3898 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.fld_2502 ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) c
    have h_step_8519 : 0 ≤ H := le_trans zero_le_one hC.aux_sym_6723
    have h_step_17208 : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_step_8519) h_step_17208
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, h_step_49001⟩ := h_step_21885 c hcR e J hC.aux_sym_6723 hu aux_sym_3898 hR.1.1 _ hV
  have hB' : AuxNs2909 B' := (aux_sym_3104.1 h_step_10233).1
  have h_step_14260 : ∀ P : Nat.Primes, aux_sym_2804 (aux_sym_9505 (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : aux_sym_4249.aux_sym_1256.H B' ≤ sc.T ^ 2 := by
      rw [log_card_eq_lem_8 hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := aux_eq_lem_12804 (W := w.A.res P) hB'.1
    nlinarith [aux_sym_6881 (aux_sym_9505 (w.A.res P) B')]
  refine (hK c h_step_55273 w sc g hR hG m l L q₀ N Q hC.prime hC.aux_sym_8688 hC.aux_sym_6851 hC.aux_sym_8665 hC.depth hC.aux_sym_3267
    hC.fld_374 hC.log_fld_21 hC.fld_981 hcard B' Z h_step_10233 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine aux_sym_9833.AuxNs26.AuxNs6603.mono sc.ω h_step_49001 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := zmod_finset_le_of_nnreal_lem_3 w e P sc.n st (AuxNs4137.nnrealFinsetIUnionDef g m l L) (fun α => (J α).aux_sym_3831)
        (aux_lem_2793 g hC.depth l L) (le_of_nnreal_lem_22 hC) u E hE B' hB'.1
      set F := aux_sym_9505 (w.A.res P) B'
      set y := w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.aux_decl_194 P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y fun o => zmodDef_292 (B' o) (Z o))
      have hlip : aux_sym_6129 x F ≤ aux_sym_6129 y F + aux_sym_2804 F * dist x y := by
        have h := aux_le_lem_3977 F x y
        rw [aux_sym_876 F x, aux_sym_876 F y] at h
        linarith [(abs_le.1 h).2]
      have aux_sym_8200 : aux_sym_2804 F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (h_step_14260 P) hd dist_nonneg aux_sym_4786.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have aux_sym_10464 : 1 ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ aux_sym_10464) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ aux_sym_4786]; linarith
    nlinarith [inv_pos.2 hA]

theorem nnreal_le_lem_31 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
        aux_sym_6129 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)))
          (aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := aux_le_lem_3743 hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_5 hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_10233
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_25428 : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  rw [aux_sym_10207.MeasureZmodNs43.sum_of_zmod_lem e _ u B' Z h_step_10233]
  have hP : ∀ π : Pl, aux_sym_6129 ((zmodDef_145 AuxNs4137.auxDef_8470 (fun i => (J (AuxNs4137.auxDef_1851 e π i)).toAuxStruct96.toAuxStruct302) u).Y
          (fun o => zmodDef_292 (fun i => B' o (AuxNs4137.auxDef_1851 e π i)) (fun i => Z o (AuxNs4137.auxDef_1851 e π i))))
          (aux_sym_9505 w.A.toAuxStruct53 fun o i => B' o (AuxNs4137.auxDef_1851 e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG AuxNs4137.auxDef_8470 (fun i => st (AuxNs4137.auxDef_1851 e π i)) m l L q₀
      (fun i => N (AuxNs4137.auxDef_1851 e π i)) (fun i => Q (AuxNs4137.auxDef_1851 e π i)) H
      (AuxNs4137.of_nnreal_lem_155 e hC π) (fun i => J (AuxNs4137.auxDef_1851 e π i)) u hu _ _
      (AuxNs4137.aux_lem_33160 e h_step_10233 π)
  have hI : ∀ i : h_step_43816, aux_sym_6129 ((J (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_292 (B' o) (Z o) (e (Sum.inr i))))
          (aux_sym_9505 w.A.toAuxStruct53 fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact AuxNs207.aux_lem_24513 (AuxNs4137.aux_lem_9671 φ hφ) _ h_step_10233
    have h_step_33051 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.fld_374 α)
      gcongr
    have h_step_6634 : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.log_fld_21 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hR.2.2.2.1
    have h_step_32713 : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ aux_sym_9572) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.aux_sym_3267 α)
    have h := h₃ w sc g (AuxNs1240.mono hc₃ hR) h_step_32713 q₀ hC.prime hC.aux_sym_8688 l L hC.aux_sym_6851 hC.aux_sym_8665 (st α) m
      hC.depth (hC.aux_sym_3831 α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) h_step_33051 h_step_6634 (J α)
      (fun o => B' o α) (fun o => Z o α) h_step_16059
    have hY : (fun o => zmodDef_292 (B' o) (Z o) α) = aux_sym_76 (fun o => B' o α) (aux_sym_1850 fun o => Z o α) := by
      funext o
      simp [zmodDef_292, aux_sym_76, aux_sym_1850]
    rw [hY]
    exact h
  have h_step_2206 : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_step_43816 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have h_step_52889 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP h_step_52889
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP h_step_52889
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have h_step_35522 : (0 : ℝ) ≤ Fintype.card h_step_43816 := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card h_step_43816) ≤ sc.T := by linarith
  have h_step_23329 : ((Fintype.card Pl : ℝ) + Fintype.card h_step_43816) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card h_step_43816) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
    nlinarith
  nlinarith

end aux_sym_10207.AuxNs124.AuxNs1255
