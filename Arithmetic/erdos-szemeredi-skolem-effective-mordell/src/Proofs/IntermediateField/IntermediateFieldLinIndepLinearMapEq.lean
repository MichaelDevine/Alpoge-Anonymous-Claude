module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual

namespace AuxNs440

variable {F Φ Ω : Type} [Field F] [Algebra aux_sym_7787 F] [Field Φ] [Algebra aux_sym_7787 Φ] [Field Ω] [Algebra aux_sym_7787 Ω] {g : ℕ}

theorem aux_lem_3844 {K : Type} [Field K] [Algebra aux_sym_7787 K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    aux_sym_198 aux_sym_7787 (u * ψ) y = u • aux_sym_198 aux_sym_7787 ψ y :=
  mul_smul _ _ _

theorem aux_ne_zero_lem_216 (hB : AuxNs1400) {K : Type} [Field K] [Algebra aux_sym_7787 K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent aux_sym_7787 y) (hψ : ψ ≠ 0) : aux_sym_198 aux_sym_7787 ψ y ≠ 0 := by
  rw [← mul_one ψ, aux_lem_3844]
  exact smul_ne_zero hψ ((hB aux_sym_7787 K n y).2.1.1 hy)

theorem aux_lem_3786 (hM : AuxNs2730) (l : Φ →ₐ[aux_sym_7787] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : aux_sym_198 aux_sym_7787 ψ₁ y₁ = aux_sym_198 aux_sym_7787 ψ₂ y₂) : aux_sym_198 aux_sym_7787 (l ψ₁) (l ∘ y₁) = aux_sym_198 aux_sym_7787 (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, aux_sym_198 aux_sym_7787 ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change aux_sym_198 aux_sym_7787 ψ₁ y₁ + aux_sym_198 aux_sym_7787 (-ψ₂) y₂ = 0
    rw [h]
    unfold aux_sym_198
    rw [neg_smul, add_neg_cancel]
  have := (hM aux_sym_7787 Φ aux_sym_7787 Ω (RingHom.id aux_sym_7787) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change aux_sym_198 aux_sym_7787 (l ψ₁) (l ∘ y₁) + aux_sym_198 aux_sym_7787 (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold aux_sym_198 at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem alg_hom_eq_lem_299 (hM : AuxNs2730) (l : Φ →ₐ[aux_sym_7787] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : aux_sym_7787)
    (h : aux_sym_198 aux_sym_7787 ψ₁ y₁ = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 Φ c * ψ₂) y₂) :
    aux_sym_198 aux_sym_7787 (l ψ₁) (l ∘ y₁) = algebraMap aux_sym_7787 Ω c • aux_sym_198 aux_sym_7787 (l ψ₂) (l ∘ y₂) := by
  rw [aux_lem_3786 hM l h, map_mul, AlgHom.commutes, aux_lem_3844]

theorem eq_of_alg_hom_lem_222 (l : Φ →ₐ[aux_sym_7787] Ω) (a b : F →ₐ[aux_sym_7787] Φ) (φ : F) (x : Fin g → F) :
    auxDef_13617 (l.comp a) (l.comp b) φ x = aux_sym_198 aux_sym_7787 (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def auxDef_220 (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem of_alg_hom_lem_39 (a b : F →ₐ[aux_sym_7787] Φ) (u v : Fin g → F) :
    (fun n => (cond (auxDef_220 g n).1 b a) (cond (auxDef_220 g n).1 v u (auxDef_220 g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [auxDef_220, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [auxDef_220, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem eq_of_alg_hom_lem_46 (a b : F →ₐ[aux_sym_7787] Φ) (x : Fin g → F) :
    (fun n => (cond (auxDef_220 g n).1 b a) (x (auxDef_220 g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [auxDef_220, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [auxDef_220, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem of_alg_hom_lem_84 {a : F →ₐ[aux_sym_7787] Φ} {b : F →ₐ[aux_sym_7787] Φ} (ι : F →ₐ[aux_sym_7787] F) (h : AuxNs412 a b) :
    AuxNs412 (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem lin_indep_lem_4 {a b : F →ₐ[aux_sym_7787] Φ} (h : AuxNs412 a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent aux_sym_7787 y) :
    LinearIndependent (IntermediateField.adjoin aux_sym_7787 (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin aux_sym_7787 (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have aux_sym_706 := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (aux_sym_706 i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem aux_lem_282 (hPL : AuxNs4295) {a b : F →ₐ[aux_sym_7787] Φ} (h : ringHomAlgHomDef_68 a b) :
    AuxNs348 (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : AuxNs412 a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : AuxNs412 b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact lin_indep_lem_4 hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact lin_indep_lem_4 hd' hy

theorem aux_sym_5582 (hPL : AuxNs4295) {a b : F →ₐ[aux_sym_7787] Φ} (h : ringHomAlgHomDef_68 a b) :
    IntermediateField.adjoin aux_sym_7787 (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem of_alg_hom_lem_90 (hb : AuxNs6533) (ha : AuxNs2385) (hPL : AuxNs4295) {a b : F →ₐ[aux_sym_7787] Φ}
    (h : ringHomAlgHomDef_68 a b) {φ : F} {x : Fin g → F} (hr : AuxNs19 φ x) :
    AuxNs19 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : AuxNs146 aux_sym_7787 (fun n => (cond (auxDef_220 g n).1 b a) (x (auxDef_220 g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (auxDef_220 g) (fun _ => φ) (fun _ => x)
      (aux_lem_282 hPL h) (aux_sym_5582 hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : aux_sym_7787 →+* ℂ, (∀ _ : Bool, ringHomComplexEnnrealDef σ φ x < ⊤) →
      ringHomComplexEnnrealDef σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (auxDef_220 g n).1 b a) (x (auxDef_220 g n).2)) =
        ∏ _j : Bool, ringHomComplexEnnrealDef σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (auxDef_220 g) (fun _ => φ) (fun _ => x)
      (aux_lem_282 hPL h) (aux_sym_5582 hPL h) (fun _ => hx) (fun _ => hφ)
  rw [eq_of_alg_hom_lem_46] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem eq_of_alg_hom_lem_270 (h_step_10666 : AuxNs590) {φ : F} {x : Fin g → F} (hx : AuxNs146 aux_sym_7787 x) (hφ : φ ≠ 0)
    {ι : F →ₐ[aux_sym_7787] F} {k : F} (hk : aux_sym_198 aux_sym_7787 (ι φ) (ι ∘ x) = aux_sym_198 aux_sym_7787 k x) (α β : F →ₐ[aux_sym_7787] Φ) :
    auxDef_13617 α (β.comp ι) φ x = β (k / φ) • auxDef_13617 α β φ x := by
  have hP : aux_sym_198 aux_sym_7787 (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (auxDef_220 g n).1 β α) (x (auxDef_220 g n).2)) =
      aux_sym_198 aux_sym_7787 (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (auxDef_220 g n).1 β α) (cond (auxDef_220 g n).1 (ι ∘ x) x (auxDef_220 g n).2)) :=
    h_step_10666 Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (auxDef_220 g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [eq_of_alg_hom_lem_46, of_alg_hom_lem_39] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change aux_sym_198 aux_sym_7787 (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, auxDef_13617, ← aux_lem_3844]
  congr 1
  ring

end AuxNs440

open AuxNs440 in
public theorem aux_lem_17882 : auxDef_6161 := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr aux_sym_8200 hS
  have hx : AuxNs146 aux_sym_7787 x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.aux_sym_7109
  have hM := hF.aux_sym_2426
  obtain ⟨τ, -, hμ, h_step_49764⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id aux_sym_7787 F) hx aux_sym_8200
  rw [AlgHom.comp_id] at h_step_49764
  generalize (τ : Φ →ₐ[aux_sym_7787] Φ).comp i₁ = μ at hμ h_step_49764
  have R₁ := of_alg_hom_lem_90 hF.aux_sym_1659 hF.aux_sym_4515 hPL aux_sym_8200 hr
  have R₂ := of_alg_hom_lem_90 hF.aux_sym_1659 hF.aux_sym_4515 hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : aux_sym_198 aux_sym_7787 (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := aux_ne_zero_lem_216 hB R₁.1.1 R₁.2.1
  have h_step_18112 : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), aux_lem_3844 (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have h_step_29227 : aux_sym_198 aux_sym_7787 (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, aux_lem_3844 (algebraMap aux_sym_7787 Φ c₂), aux_lem_3844 (algebraMap aux_sym_7787 Φ (c₂ / c₁)), hc₁,
      aux_lem_3844 (algebraMap aux_sym_7787 Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ h_step_18112]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (a b c : F →ₐ[aux_sym_7787] Ω), AuxNs412 a b →
      G.pt c = G.pt a + G.pt b → auxDef_13617 c b φ x = algebraMap aux_sym_7787 Ω (c₂ / c₁) • auxDef_13617 a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ aux_sym_8200 hd
    have aux_sym_446 : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, h_step_49764, map_add])
    subst aux_sym_446
    rw [eq_of_alg_hom_lem_222 l μ i₂ φ x, eq_of_alg_hom_lem_222 l i₁ i₂ φ x]
    exact alg_hom_eq_lem_299 hM l _ h_step_29227
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB aux_sym_7787 F g x).2.2 hx).1 (aux_sym_198 aux_sym_7787 (ι φ) (ι ∘ x))
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), aux_lem_3844 (0 : F), zero_smul] at hk
    exact aux_ne_zero_lem_216 hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have h_step_1154 : AuxNs412 μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : AuxNs412 μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (of_alg_hom_lem_84 ι (((hPL F F).2 Φ μ i₂).1 h_step_1154))
  have h_step_32494 : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [h_step_49764, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id aux_sym_7787 F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' h_step_32494
  rw [eq_of_alg_hom_lem_270 hF.aux_sym_10189 hx hφ hk i₁ i₂, eq_of_alg_hom_lem_270 hF.aux_sym_10189 hx hφ hk μ i₂]
    at K
  have key₁ : auxDef_13617 μ i₂ φ x = algebraMap aux_sym_7787 Φ (c₂ / c₁) • auxDef_13617 i₁ i₂ φ x :=
    h_step_29227.trans (aux_lem_3844 _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero aux_sym_6142 hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap aux_sym_7787 Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap aux_sym_7787 Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show auxDef_13617 c b φ x = auxDef_13617 a b φ x ∨ auxDef_13617 c b φ x = -auxDef_13617 a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end aux_sym_5167.aux_sym_6953.AuxNs4104
