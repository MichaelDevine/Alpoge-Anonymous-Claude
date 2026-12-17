module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Matrix.MatrixSubmoduleLinIndepEq6
public import Proofs.Measure.MeasureZmodPrimeLe36
public import Proofs.Measure.MeasureZmodPrimeLe64
public import Proofs.Measure.MeasureZmodPrimeLe67

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs88

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

private theorem zmod_of_prime_nnreal_lem_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (h : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (v : ℤ) :
    zmodNnrealDef_14 S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ := by
  rw [zmod_lem_153 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem zmod_prime_le_lem_6 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
            dist (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v) N).Y (aux_sym_352 B' Z)))
              ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
                (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ aux_sym_1143 : (w.core P).W'.M.F, AuxNs3134 aux_sym_1143 ∧
            dist (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')))
              ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
                (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ aux_sym_1143)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))))
              ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
                (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨aux_sym_10311, hA⟩ := aux_sym_10207.AuxNs124.MeasureZmodNs54.zmod_prime_le_lem_4 (c₁ + 2)
  obtain ⟨aux_sym_6792, hP⟩ := aux_sym_10207.AuxNs124.MeasureZmodNs115.zmod_prime_le_lem_5 (c₁ + 2)
  obtain ⟨aux_sym_2016, hI⟩ := aux_sym_10207.AuxNs124.MeasureZmodNs113.zmod_prime_le_lem (c₁ + 2)
  refine ⟨max aux_sym_10311 (max aux_sym_6792 aux_sym_2016), ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have h_step_54585 : aux_sym_10311 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_48520 : aux_sym_6792 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_51065 : aux_sym_2016 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_6070 : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) :=
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ hU
  have h_step_27821 : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c h_step_48520 w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c h_step_51065 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c h_step_54585 w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ h_step_6070).2
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω
    (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have aux_sym_4595 : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_step_33949 : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have aux_sym_969 : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right aux_sym_969 hy
    nlinarith
  rintro P - ⟨⟨aux_sym_6589, hi⟩, hh⟩ h_step_7542 _ E hE
  have := (w.core P).dense
  have aux_sym_9320 : ∀ (π : Pl) (t : ℤ),
      zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have aux_sym_8036 : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, AuxNs5949 sc.n (st α) := fun α =>
      ⟨(hCS.aux_sym_3831 α).1, (hCS.aux_sym_3831 α).2.1, (hCS.aux_sym_3831 α).2.2.1,
        fun j hj => (hCS.aux_sym_3831 α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact zmod_of_prime_nnreal_lem_2 (w.sys P h_step_7542) (hst _) (hst _) (fun j μ _ => (hCS.aux_sym_3472 π j μ).2.1)
      (aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_21941 (E := E) hE.1 aux_sym_8036) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨aux_sym_9505 (w.core P).W' B', aux_sym_34.aux_lem_32935 (aux_sym_9660 h_step_27821) h_step_27821, ?_⟩
    simp only [aux_sym_9320]
    exact (aux_sym_6589 v (Finset.mem_univ v) h_step_7542 E hE).trans aux_sym_4595
  · obtain ⟨aux_sym_1143, aux_sym_5070, hd⟩ := hi h_step_7542 E hE
    exact ⟨aux_sym_1143, aux_sym_5070, hd.trans aux_sym_4595⟩
  · simp only [aux_sym_9320]
    exact (hh h_step_7542 E hE).trans aux_sym_4595

end aux_sym_10207.AuxNs124.MeasureZmodNs88
