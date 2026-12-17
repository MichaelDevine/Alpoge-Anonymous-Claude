module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureLogNnreal6
public import Proofs.Measure.MeasureGaloisNumberField109
public import Proofs.Measure.MeasureGaloisNumberFieldLe252
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureZmodNnreal18
public import Proofs.Measure.MeasureZmodPrimeEq60
public import Proofs.Measure.MeasureGaloisNumberField213

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs15

theorem aux_lem_17925 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (e : Γ ≃ Δ) :
    AuxNs2909 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem zmod_le_lem_33 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → aux_sym_1797 → ZMod (q k)} (hX : AuxNs2909 fun o k => X k o) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → aux_sym_1797 → ZMod m, AuxNs2909 (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, aux_sym_297 (fun o => E k o ≠ aux_sym_4713 m (aux_sym_1850 (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, h_step_4984, hind, hpr⟩ := aux_sym_9833.zmod_le_lem_13 hX aux_sym_5944 hXZ hm
  refine ⟨E, aux_lem_19558 h_step_4984, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => le_of_zmod_lem_65 (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem alg_hom_zmod_exists_lem_3 (w : AuxNs1686 L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 fun o α => X α o) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.algHomDef_175 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let aux_sym_8633 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (aux_sym_8633 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_step_37953 : (k : ν × w.D) → aux_sym_1797 → ZMod (aux_sym_8633 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → aux_sym_8728 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (aux_sym_8633 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_step_18364 : AuxNs2909 fun o k => h_step_37953 k o := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX e
  have h_step_19950 : Indep (fun o k => h_step_37953 k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨aux_sym_3322, h_step_50981, h_step_53596, h_step_36968⟩ := zmod_le_lem_33 (q := aux_sym_8633) (X := h_step_37953) h_step_18364 aux_sym_5944 h_step_19950 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → aux_sym_8728 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : aux_sym_1797 → ν → aux_sym_8728 w.D m := fun o => e' fun k => aux_sym_3322 k o
  have hY : AuxNs2909 Y := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_50981 e'
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  refine ⟨fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hY
  · have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
    have hsub : ∀ o, sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o α) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o) →
        ∃ j : w.D, aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_21084 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_step_21084, hrd]
      simp only [sumDef_37, aux_sym_6104, AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (Y o α) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o))
        ≤ aux_sym_297 (fun o => ∃ j : w.D, aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, aux_sym_297 (fun o => aux_sym_3322 (α, j) o ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_sym_1850 (h_step_37953 (α, j))) o) :=
          MeasureGaloisNs73.sum_le_lem_240 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_step_36968 (α, j)).trans ?_
          have h_step_17208 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_step_17208 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine h_step_53596.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (e' (fun k => aux_sym_3322 k o) i.1) i.2 = sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (e' (fun k => aux_sym_3322 k o') i.1) i.2
    rw [h.2]

theorem of_nnreal_lem_218 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → aux_sym_1797 → 𝓞 L}
    (h : w.AuxNs5212 ω S n a V) (eq : ι ≃ κ) : w.AuxNs5212 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      AuxNs2909.aux_sym_89 hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem aux_le_lem_10392 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.AuxNs2627 ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_step_43576 := pow_pos hP0 n
  have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end MeasureGaloisNs15

open Classical in
theorem AuxNs6885.swap {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : AuxNs2219 ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : AuxNs6885 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    AuxNs6885 w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let aux_sym_2220 : ((γ : σ' ⊕ σ) → aux_sym_8728 w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → aux_sym_8728 w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → aux_sym_1797 → aux_sym_8728 w.D (Sum.elim q q' γ) := fun γ o => aux_sym_2220 (fun δ => X δ o) γ
  have hY : AuxNs2909 fun o γ => Y γ o := MeasureGaloisNs15.aux_lem_17925 hX aux_sym_2220
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := AuxNs1686.AuxNs3528.aux_sym_89 hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : auxDef_9001 w X = auxDef_9001 w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem AuxNs6885.drop {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : AuxNs2219 ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.AuxNs2627 ω S n (Sum.elim q q'))
    (h_step_34892 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : AuxNs6885 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    AuxNs6885 w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := aux_lem_9289 ((α : σ') → aux_sym_8728 w.D (q' α)) hX.1
  let Y' : (α : σ') → aux_sym_1797 → aux_sym_8728 w.D (q' α) := fun α o => Y o α
  let h_step_15101 : (γ : σ ⊕ σ') → aux_sym_1797 → aux_sym_8728 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => aux_sym_1797 → aux_sym_8728 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : AuxNs2909 fun o α => X α o := by convert hX
  have hU : AuxNs2909 fun o γ => h_step_15101 γ o := by
    have := aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => aux_sym_8728 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have h_step_8840 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := MeasureGaloisNs15.aux_le_lem_10392 hS1 hq
  have h_step_16873 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have h_step_18244 : AuxNs2219 ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      h_step_16873, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (auxDef_9001 w X) (auxDef_9001 w Y') = auxDef_9001 w h_step_15101 ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have aux_sym_5952 : w.AuxNs3528 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (auxDef_9001 w X) (auxDef_9001 w Y')) B e := by
    rw [e1, e2]; exact AuxNs1686.AuxNs3528.aux_sym_89 hs (h h_step_15101 (by convert hU)) eq
  have htJ : w.AuxNs5212 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (auxDef_9001 w X) (auxDef_9001 w Y')) := by
    rw [e1, e2]
    exact MeasureGaloisNs15.of_nnreal_lem_218 (AuxNs1078.of_alg_hom_nnreal_lem_12 hS1 hreg.2.1 hs h_step_8840 h_step_34892 (by convert hU)) eq
  have htA : w.AuxNs5212 ω S n a (auxDef_9001 w X) :=
    AuxNs1078.of_alg_hom_nnreal_lem_12 hS1 hreg.2.1 h_step_18244 (fun α => h_step_8840 (Sum.inl α)) (fun α => h_step_34892 (Sum.inl α)) hX
  refine AuxNs1686.AuxNs3528.drop hreg htJ htA ?_ hB he aux_sym_5952
  intro P hP
  have hSp : P ∈ w.aux_sym_5458 := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_step_49587
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (h_step_8840 γ P hP) (Nat.ceil_le.2 (h_step_34892 γ P hP))
  have h_step_17208 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_step_8207 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ aux_sym_358 S := by
    rw [div_le_iff₀ h_step_17208, aux_sym_9833.aux_sym_358, inv_pow]
    have h_step_14798 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_step_8207 (inv_nonneg.2 h_step_14798.le)
  obtain ⟨E, hE, hiX⟩ := MeasureGaloisNs15.alg_hom_zmod_exists_lem_3 w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', h_step_42058, h_step_35546⟩ := MeasureGaloisNs15.alg_hom_zmod_exists_lem_3 w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have h_step_40091 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    h_step_35546.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨of_zmod_lem_183 hE.1 h_step_42058.1 h_step_40091, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans h_step_1806
    · exact (h_step_42058.2 α τ).trans h_step_1806
  · refine h_step_35546.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => auxDef_9001 w X i o, fun i => E i o) = (fun i => auxDef_9001 w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • aux_sym_1850 (w.aux_decl_33 1) (X i.1 o) = i.2 • aux_sym_1850 (w.aux_decl_33 1) (X i.1 o')
    rw [hx]

end aux_sym_10207.AuxNs214
