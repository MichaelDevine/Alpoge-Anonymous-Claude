module
public import Proofs.NumberField.NumberFieldMod51
public import Proofs.NumberField.NumberFieldZmodFinset2
public import Proofs.NumberField.NumberFieldCardLe
public import Proofs.Galois.GaloisNumberFieldMatrixEq13
public import Proofs.Measure.MeasureGaloisNumberFieldDefs3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs1233
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs6046 aux_sym_9833.Field.AuxNs6046.AuxNs4789 aux_sym_10207.AuxNs316

namespace AuxNs925

theorem aux_lem_2270 {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : aux_sym_1797 → ι → aux_sym_8728 D m} (hE : AuxNs2909 E) {f : σ → ι}
    (hf : Function.Injective f) : AuxNs2909 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → aux_sym_8728 D m) →+ (σ → aux_sym_8728 D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (aux_lem_30302 φ hφ)
  exact h

theorem aux_le_lem_621 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_16276 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_16276
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem aux_le_lem_8787 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_16276 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_16276
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_le_lem_3099 : (G.aux_sym_447 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.aux_sym_2665 := G.fld_2980
  have hq : (0 : ℝ) ≤ G.aux_sym_447 := Nat.cast_nonneg _
  calc (G.aux_sym_447 : ℝ) = 1 * 1 * G.aux_sym_447 := by ring
    _ ≤ c ^ 4 * G.aux_sym_2665 * G.aux_sym_447 := by gcongr
    _ ≤ G.B₀ := G.fld_2301

def auxDef_6414 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨aux_sym_204 G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [aux_sym_204, Sum.elim_inl]
      omega
    · have := j.2
      simp only [aux_sym_204, Sum.elim_inr]
      omega⟩

theorem aux_injective_lem_31 {k : ℕ} (hk : k < G.n) : Function.Injective (auxDef_6414 G hk) := by
  intro γ γ' h
  have h' : aux_sym_204 G k γ = aux_sym_204 G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [aux_sym_204, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [aux_sym_204, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [aux_sym_204, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [aux_sym_204, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem aux_ne_lem_194 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((auxDef_6414 G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [auxDef_6414, aux_sym_204, Sum.elim_inl]
    omega
  · simp only [auxDef_6414, aux_sym_204, Sum.elim_inr]
    omega

end AuxNs925

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065}
  {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {p₀ : aux_sym_360 L} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)}

theorem alg_hom_zmod_exists_lem_6 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (auxDef_832 G k γ)) := by
  classical
  have hP' : P ∈ w.aux_sym_5458 := hF.aux_sym_7415.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_step_35869, hpr⟩ := G.aux_le_lem_1849 hk.le ((P : ℕ) ^ sc.n)
  have hU := AuxNs925.aux_lem_2270 h_step_35869 (AuxNs925.aux_injective_lem_31 G hk)
  have aux_sym_9320 := alg_hom_of_ring_hom_zmod_lem (w.fld_1709 P hP') (w.ring_hom_zmod_fld P hP' sc.n) (w.aux_decl_33 1) hU
  refine ⟨fun p o => sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 (w.ring_hom_zmod_fld P hP' sc.n)) (E₀ o (AuxNs925.auxDef_6414 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert aux_sym_9320
  · intro α τ'
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho => ⟨AuxNs925.auxDef_6414 G hk α, AuxNs925.aux_ne_lem_194 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_step_16276 := AuxNs925.aux_le_lem_3099 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.aux_sym_447 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.aux_sym_1041 P hP
      have h2 := hF.fld_1346
      have hQ : (0 : ℝ) < G.aux_sym_447 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact AuxNs925.aux_le_lem_621 (by positivity) (by positivity) (by positivity) hQ hu h_step_16276 h1 h2
    · have hiv : w.algHomDef_175 1 (auxDef_832 G k α) o = G.auxDef_4538 k (aux_sym_204 G k α) o := congrFun (aux_eq_lem_15629 G hk α) o
      show sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 (w.ring_hom_zmod_fld P hP' sc.n)) (E₀ o (AuxNs925.auxDef_6414 G hk α)) τ' =
        w.aux_sym_3555 P sc.n (τ' • w.algHomDef_175 1 (auxDef_832 G k α) o)
      rw [heq, eq_of_ring_hom_zmod_lem_11, eq_of_ring_hom_alg_hom_lem_24, hiv]
      simp only [AuxNs1686.aux_sym_3555, dif_pos hP']
      rfl

theorem alg_hom_zmod_exists_lem_5 (hF : AlgHomLogCardStruct w G c sc g p₀ aux_sym_5829) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (auxDef_13575 G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.aux_sym_5458 := hF.aux_sym_7415.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_step_35869, hpr⟩ := G.aux_le_lem_3146 hc hk.le ((P : ℕ) ^ sc.n)
  have hU := AuxNs925.aux_lem_2270 h_step_35869 (AuxNs925.aux_injective_lem_31 G hk)
  have aux_sym_9320 := alg_hom_of_ring_hom_zmod_lem (w.fld_1709 P hP') (w.ring_hom_zmod_fld P hP' sc.n) (w.aux_decl_33 1) hU
  refine ⟨fun p o => sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 (w.ring_hom_zmod_fld P hP' sc.n)) (E₀ o (AuxNs925.auxDef_6414 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert aux_sym_9320
  · intro α τ'
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho => ⟨AuxNs925.auxDef_6414 G hk α, AuxNs925.aux_ne_lem_194 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_step_16276 := AuxNs925.aux_le_lem_3099 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.aux_sym_447 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.aux_sym_1041 P hP
      have h2 := hF.fld_1346
      have hQ : (0 : ℝ) < G.aux_sym_447 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact AuxNs925.aux_le_lem_8787 (by positivity) hN (by positivity) hQ hu h_step_16276 h1 h2
    · have hiv : w.algHomDef_175 1 (auxDef_13575 G c₀ k α) o = G.auxDef_2327 c₀ k (aux_sym_204 G k α) o :=
        congrFun (aux_eq_lem_15391 G hc hk α) o
      show sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 (w.ring_hom_zmod_fld P hP' sc.n)) (E₀ o (AuxNs925.auxDef_6414 G hk α)) τ' =
        w.aux_sym_3555 P sc.n (τ' • w.algHomDef_175 1 (auxDef_13575 G c₀ k α) o)
      rw [heq, eq_of_ring_hom_zmod_lem_11, eq_of_ring_hom_alg_hom_lem_24, hiv]
      simp only [AuxNs1686.aux_sym_3555, dif_pos hP']
      rfl

end aux_sym_10207.AuxNs316.AuxNs1233
