module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureIntegralDistLe4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_4249.aux_sym_1256.aux_sym_1069

private theorem aux_eq_lem_1776 {w : aux_sym_9833.AuxNs1686} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, AuxStruct302 w (Γ p))
    (X : aux_sym_1797 → ∀ p, Γ p) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 F).Y X = (AuxStruct302.aux_decl_151 fun i => AuxStruct302.aux_decl_151 fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, AuxNs3846 ((F p).Y fun ω => X ω p) ∧ aux_sym_34 (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨aux_lem_25551 w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI hx
  exact hK.finset_eq_lem_2 hmem

private theorem aux_bijective_lem_11 {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [zmodDef_292] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [zmodDef_292]

private theorem sqrt_sum_le_lem_3 {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem log_sqrt_le_lem_4 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (N : ℕ) {ν : ℝ},
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      aux_sym_1607 s.y ≤ ν →
      ∃ s' : AuxStruct23 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = auxDef_7160 N s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 N ν hT hce hSup hP aux_sym_1439 hz aux_sym_10234 h_step_12873 hr hRS
    h_step_1078 h_step_48966 h_step_51167 hlo h_step_24323 hUT hN1 h_step_44574 h_step_22190 h_step_14946 h_step_12003 h_step_6917 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have hS : (100 : ℝ) ≤ S := hr.fld_1307
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have h_step_50180 := log_sqrt_lem_5 hr (by linarith) h_step_44574 (by linarith) s.rat hν h_step_14946 h_step_12003
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, auxDef_7160 N s.y, aux_lem_9576 (aux_lem_1225 N) h_step_50180, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have h_step_6333 := (aux_sym_7087.aux_decl_151 fun _ : Fin N => s.aux_sym_3679).aux_sym_254 (aux_lem_1225 N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (Box q) ∅
      exact le_trans dist_nonneg (s.aux_sym_3679 E hE)
    rw [aux_eq_lem_1776 (fun p : Fin N × σ => (s.ζ p.2).toAuxStruct302) X hX]
    refine le_trans h_step_6333 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_le_lem_3 hε ho₁
  · intro δ hA Q _ hQq hQb J
    have h_step_17527 : ∀ i : Fin N, Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J (i, α)).toAuxStruct96.toAuxStruct302) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((h_step_17527 ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have h_step_6333 := sqrt_sum_lem_2 (act := fun i => @zmodDef_292 σ (fun α => Q (i, α)) q)
      (F := fun i => AuxStruct302.aux_decl_151 fun α => (J (i, α)).toAuxStruct96.toAuxStruct302) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) h_step_17527
    refine ⟨fun d => aux_bijective_lem_11 d, fun A X h_step_34477 => ?_⟩
    have hA' : AuxNs2909 A := aux_sym_9113 (E := A) (E' := X) h_step_34477
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (zmodDef_292 c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [zmodDef_292]
        right_inv := fun c => by ext p <;> simp [zmodDef_292] }
    have hB : AuxNs2909 fun o => zmodDef_292 (A o) (X o) :=
      aux_sym_9113 (E := fun o => zmodDef_292 (A o) (X o)) (E' := X) (aux_lem_17925 h_step_34477 sh)
    let aux_sym_1945 : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), auxDef_2077 N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have h_step_37853 := aux_lem_17925 h_step_34477 aux_sym_1945
    have hn := h_step_6333.2 (fun o i α => A o (i, α)) (fun o => auxDef_2077 N (X o)) h_step_37853
    rw [aux_eq_lem_1776 (fun p : Fin N × σ => (J p).toAuxStruct96.toAuxStruct302) A hA',
      aux_eq_lem_1776 (fun p : Fin N × σ => (J p).toAuxStruct96.toAuxStruct302) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_le_lem_3 hδ ho₁

end aux_sym_10207.aux_sym_5838
