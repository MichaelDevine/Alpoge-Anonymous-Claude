module
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs4
public import Proofs.Galois.GaloisNumberFieldRingHomEq4
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureNnrealFinsetEq5
public import Proofs.Finset.FinsetSumProd15
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

theorem dist_card_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : distLogDef_4 L) :
    ∃ cS : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → AuxNs38 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831) (p : aux_sym_360 L) (s : σ → ℝ)
    (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS),
    (∀ α, (S α).AuxNs1162 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)),
      AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
      dist ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093))
        ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal)
            (fun α => w.auxDef_6287 aux_sym_5829 (U α) fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o)) ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := zmod_dist_lem_2 L hS
  refine ⟨c, ?_⟩
  intro w sc g aux_sym_5829 σ _ _ S hi q _ J p s ST h_step_26655 hf h_step_44540 hcard hs π aux_sym_5293 h_step_23098 h_step_16899 hπi U aux_sym_3093 hU
  obtain ⟨h_step_22505, hn', h_step_50089, hY', hT'⟩ := ST.aux_sym_8970
  have h_step_4520 : w.AuxNs3444 c ST.sc' g := ST.aux_sym_9102
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23329 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg aux_sym_4786.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_step_44204 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := h_step_4520.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_step_49283
  have h_step_37854 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_step_9506 : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_step_44540.trans h_step_23329
  have h_step_43235 : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact h_step_16899.trans h_step_23329
  have h_step_1420 : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans h_step_23329
  have hIn : w.AuxStruct101 ST.sc'.ω := h_step_4520.2.2.1.2.1
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact h_step_4520.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hd
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.aux_sym_9065 ^ 10 := pow_lt_pow_left₀ h aux_sym_4786.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    linarith
  have h_step_34428 : w.aux_sym_9065 ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.aux_sym_9065 ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.aux_sym_9065 ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) aux_sym_10160 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have h_step_24792 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans h_step_45000) (by linarith) (by positivity) aux_sym_4786.le
    nlinarith
  have h_step_12214 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.aux_sym_2186 α := by
    intro α
    have aux_sym_8602 : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 ≤ w.aux_sym_9065 ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 ≤ w.aux_sym_9065 * w.aux_sym_9065 ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.aux_sym_9065 ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans h_step_34428) h_step_16899 aux_sym_8602 (by positivity)
        _ = sc.T ^ 3 := by ring
    have aux_sym_2439 : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.aux_sym_9065 ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.aux_sym_2186 α := ST.fld_524 α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le aux_sym_4786 h_step_23329) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_step_23329 hβ.le)⟩
  obtain ⟨aux_sym_3568, h_step_43301⟩ : ∃ aux_sym_3568 : Finset σ → ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α), aux_sym_3568 = fun A α =>
      if α ∈ A then w.auxDef_6287 aux_sym_5829 (U α) (fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → aux_sym_1797 → 𝓞 L,
      V = fun A k => k.elim (fun α => w.algHomDef_175 1 (aux_sym_3568 A α)) (fun α => w.algHomDef_175 1 (aux_sym_3093 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => aux_sym_4518 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_2264 α).Y (aux_sym_3568 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_1681 α).Y (aux_sym_3093 α)) := ⟨_, rfl⟩
  have h_step_18257 : ∀ A : Finset σ, AuxNs2909 (fun ω α => (aux_sym_3568 A α ω, aux_sym_3093 α ω)) := by
    intro A
    let e : (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then auxDef_3892 (w.aux_decl_33 aux_sym_5829) (t α).1 (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (-(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, auxDef_3892]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, auxDef_3892] }
    have h := aux_sym_1069.aux_lem_17925 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_step_43301, e, hα, AuxNs1686.auxDef_6287, AuxNs1686.algHomDef_175]
  have h_step_16059 : ∀ A α, AuxNs2909 (aux_sym_3568 A α) ∧ AuxNs2909 (aux_sym_3093 α) ∧ Indep (aux_sym_3568 A α) (aux_sym_3093 α) := fun A α =>
    aux_sym_3104.1 ((aux_iff_lem_1763.1 (h_step_18257 A)).1 α)
  have aux_sym_6778 : ∀ A, w.AuxNs6522 ST.sc' (algHomNnrealDef_5 aux_sym_5829 fun k : σ ⊕ σ => k.elim
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.fld_2934 (aux_sym_3568 A) aux_sym_3093 (fun α => (h_step_16059 A α).1) (fun α => (h_step_16059 A α).2.1)
  have h_step_24901 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.algHomZmodDef_5 P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let aux_sym_8633 : σ ⊕ σ → ℕ := fun k => k.elim ST.aux_sym_2186 (fun α => ST.D α * ST.h ^ 2)
    haveI h_step_51432 : ∀ k, NeZero (aux_sym_8633 k) := fun k => by
      cases k with
      | inl α => exact ST.aux_sym_5743 α
      | inr α => exact ST.aux_sym_9025 α
    let X : (k : σ ⊕ σ) → aux_sym_1797 → aux_sym_8728 w.D (aux_sym_8633 k) := fun k => match k with
      | .inl α => aux_sym_3568 A α
      | .inr α => aux_sym_3093 α
    let e : (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, aux_sym_8728 w.D (aux_sym_8633 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : AuxNs2909 fun ω k => X k ω := by
      have h := aux_sym_1069.aux_lem_17925 (h_step_18257 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_step_32314 : P' ∈ w.aux_sym_5458 := hIn (Finset.mem_coe.2 hP')
    have h_step_43370 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.aux_sym_7862 P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have h_step_33655 : 0 < ST.sc'.Y := by linarith
    have h_step_50965 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) h_step_43370 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
    have h_step_31128 : 0 < ST.sc'.τ := ST.sc'.aux_sym_3445
    have h_step_34892 : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (aux_sym_8633 k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.aux_sym_9387 α
        have h2 := ST.fld_911 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.aux_sym_2186 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_step_44204)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 h_step_31128.le)
      | inr α => exact ST.aux_sym_9387 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with h_step_18648
    have hB0 : 0 < B := by positivity
    have h_step_49671 : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [h_step_18648, le_div_iff₀ h_step_31128]
      have h_step_29079 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (h_step_50965.trans h_step_49671).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ aux_sym_8633 k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ h_step_31128).2 (by linarith [h_step_34892 k]))
    obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 h_step_32314 ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have h_step_30814 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have h_step_17208 : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le h_step_30814
    have h_step_1806 : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ h_step_17208]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [h_step_18648]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left h_step_50965 (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h_step_30814 (by positivity)
    unfold AuxNs1686.algHomZmodDef_5 at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have h_step_43665 : V A k = w.algHomDef_175 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [h_step_43665]
    exact (hE.2 k τ').trans h_step_1806
  have key := hc w ST.sc' g h_step_4520 aux_sym_5829 p h_step_9506 π aux_sym_5293 h_step_23098 h_step_43235 h_step_1420 σ h_step_24792 S hi h_step_26655 hf' s hs' ST.aux_sym_2186
    (fun α => ST.D α * ST.h ^ 2) ST.fld_2319 ST.fld_911 h_step_12214 ST.log_sum_fld U aux_sym_3093 hU V
    (fun A α => by
      rw [hV, h_step_43301]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_step_24901 x aux_sym_6778
  haveI : w.W.IsDense := w.toAuxStruct6.toExt.aux_lem_6289
  have h_step_13446 : ∀ (t : ℝ≥0) (y : w.W.M.F), AuxNs3846 y → AuxNs3846 (t • y) := fun t y hy =>
    (w.toAuxStruct6.toExt.aux_lem_1820).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (aux_sym_3568 A) ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093 := by
    intro A
    have hI := aux_lem_31417 (Z := aux_sym_3568 A) (Z' := aux_sym_3093) (aux_iff_lem_1763.1 (h_step_18257 A)).2 fun α => (h_step_16059 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_2264 α).Y (aux_sym_3568 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.aux_sym_1681 α).Y (aux_sym_3093 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_step_16059 A α).1
        simp only [Sum.elim_inl]
        exact ⟨h_step_13446 _ _ ((ST.aux_sym_2264 α).aux_sym_3123 _ hu), (aux_lem_5172 (X := w.W.M.F) (aux_sym_3568 A α)).1.smul _ _ ((ST.aux_sym_2264 α).fix _ hu)⟩
      | inr α =>
        have hu := (h_step_16059 A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨h_step_13446 _ _ ((ST.aux_sym_1681 α).aux_sym_3123 _ hu), (aux_lem_5172 (X := w.W.M.F) (aux_sym_3093 α)).1.smul _ _ ((ST.aux_sym_1681 α).fix _ hu)⟩
    have h_step_36023 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_step_37854.le, mul_div_cancel₀ _ h_step_37854.ne']
    rw [hx]
    simp only []
    rw [finset_eq_lem_92 hK hmem, aux_sym_7451, aux_sym_670, aux_sym_670]
    simp only [AuxNs1686.nnrealFinsetDef_6, Sum.elim_inl, Sum.elim_inr, smul_smul, h_step_36023]
  have e0 : aux_sym_3568 ∅ = U := by
    funext α
    simp [h_step_43301]
  have e1 : aux_sym_3568 Finset.univ = fun α => w.auxDef_6287 aux_sym_5829 (U α) fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o) := by
    funext α
    simp [h_step_43301]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end aux_sym_9833.Field.AuxNs305
