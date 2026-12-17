module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal3
public import Proofs.Measure.MeasureZmodDistLe45
public import Proofs.Measure.MeasureZmodDistLe43
public import Proofs.Measure.MeasureZmodLog12
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs6586

variable {w : aux_sym_9833.AuxNs1686}

open Classical in
private theorem finset_card_lem_2 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : AuxNs234 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem aux_lem_27395 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : AuxNs234 f) (hg : AuxNs234 g) : AuxNs234 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := finset_card_lem_2 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem aux_lem_13139 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ aux_sym_444 : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = aux_sym_444.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act aux_sym_444 y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_step_34477

private theorem of_nnreal_lem_106 {Γ Δ Θ aux_sym_2771 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype aux_sym_2771]
    {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → aux_sym_2771) (b : aux_sym_2771 → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (nnreal_aux ρ φ ξ) (nnreal_aux ρ ψ y) δ := by
  have h' := aux_lem_398 h (of_nnreal_lem_229 h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine aux_lem_13139 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [aux_sym_3680]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [aux_sym_3680]
    rfl

private theorem zmod_injective_lem_10 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zmodDef_292 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zmodDef_292] at h'
  exact add_right_cancel h'

private theorem zmod_bijective_lem_4 {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (zmod_injective_lem_10 d.1 h.1) (zmod_injective_lem_10 d.2 h.2)

theorem zmod_card_of_log_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (a α)) (y : AuxStruct302 w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zmodDef_292 b.1 d.1, zmodDef_292 b.2 d.2))
      (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ Q' (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)))))
      (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y))))
      (δ₁ + aux_decl_302 sc 1 * √(Fintype.card σ)) := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_31128 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 aux_sym_4786.le
        _ = sc.T ^ 4 := by ring
    have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ h_step_51316
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := aux_lem_28672 h (zmod_lem_119 (Q₀ := q) (Q := q'))
  have hj : AuxNs234 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => zmodDef_292 p.2.1 p.2.2) :=
    aux_lem_27395 (aux_lem_22134 (Φ := Unit)) (zmod_lem_119 (Q₀ := Q₀) (Q := Q'))
  have hn : aux_sym_7087 (nnreal_aux 1 Prod.fst (aux_sym_254 _ hj (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)))
      (nnreal_aux 1 Prod.fst (aux_sym_254 Prod.snd aux_lem_22134
        (aux_sym_254 _ (zmod_lem_119 (Q₀ := Q₀) (Q := Q')) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := MeasureZmodNs10.zmod_finset_le_lem_17 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') aux_sym_9572 hq hQ'
  have h2 := AuxNs207.aux_lem_32676 (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2))
    zmod_bijective_lem_4 hj 1 hn (card_of_log_nnreal_lem_12 hT hσ h_step_183 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) h_step_31128 hτ1
    (by convert hc using 4) h1
  have h3 := of_nnreal_lem_106 h2 θ Prod.snd Prod.snd (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_10 e)
    (fun _ _ => rfl)
  have h_step_54981 : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zmodDef_292 b.1 d.1, zmodDef_292 b.2 d.2))
      (zmodNnrealDef_21 θ Q' (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302)) (zmodNnrealDef_21 θ q' y) _ :=
    aux_lem_13139 h3 (fun A => rfl) (fun X => rfl)
  have h4 := of_nnreal_lem_106 h_step_54981 2 Prod.fst Prod.fst (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_10 e)
    (fun _ _ => rfl)
  have h5 := of_nnreal_lem_106 h4 2 Prod.snd Prod.snd (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_10 e)
    (fun _ _ => rfl)
  have aux_sym_10106 := of_nnreal_lem_453 h5 2
  have h7 := of_nnreal_lem_106 aux_sym_10106 θ Prod.fst Prod.fst (fun e x => zmodDef_292 x e) (fun e => zmod_injective_lem_10 e)
    (fun _ _ => rfl)
  have h_step_21241 := of_nnreal_lem_453 h7 θ
  refine aux_lem_29511 h_step_21241 ?_
  have hb := aux_sym_3816 hT aux_sym_7333 hσ h_step_31128 le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have hf1 : 0 ≤ aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * aux_sym_2300 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * aux_sym_2300 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end aux_sym_10207.AuxNs3428
