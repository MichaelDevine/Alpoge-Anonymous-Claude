module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasureMatrixDet30
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5876

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

section Equivs

variable {R : Type*} [AddCommGroup R] {σ : Type*} [DecidableEq σ]

def finsetDef_53 (s : Finset σ) : (σ → R) × (σ → R) ≃ (σ ⊕ σ → R) where
  toFun q := Sum.elim (fun α => q.1 α + if α ∈ s then q.2 α else 0) q.2
  invFun f := (fun α => f (Sum.inl α) - if α ∈ s then f (Sum.inr α) else 0, fun α => f (Sum.inr α))
  left_inv q := by
    ext α <;> simp
  right_inv f := by
    ext (α | α) <;> simp

end Equivs

def auxDef_12074 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun x := aux_sym_8814 s x
  invFun x := aux_sym_8814 (-s) x
  left_inv x := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]
  right_inv x := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

section auxDef_4963

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_zmod_nnreal_lem_48 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α))
    (hB : ∀ α, aux_sym_9833.AuxNs5949 n (B α)) (hle : ∀ α j, ∀ μ ∈ aux_decl_165 p, A α j μ ≤ B α j μ)
    {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (hXY : AuxNs2909 fun ω => (X ω, Y ω)) :
    aux_sym_9833.Cone.aux_decl_413 S n A X ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n B Y =
      aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => X ω + Y ω) ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n B Y := by
  have hC : ∀ α, aux_sym_9833.AuxNs5949 n (Sum.elim A B α) := fun α => by
    cases α with
    | inl α => exact hA α
    | inr α => exact hB α
  have hU : ∀ s : Finset σ, AuxNs2909 fun ω => finsetDef_53 s (X ω, Y ω) := fun s =>
    hXY.comp (aux_lem_18682 (finsetDef_53 s))
  have key : ∀ s : Finset σ,
      aux_sym_9833.Cone.aux_decl_413 S n (Sum.elim A B) (fun ω => finsetDef_53 s (X ω, Y ω)) =
        aux_sym_9833.Cone.aux_decl_413 S n (Sum.elim A B) (fun ω => finsetDef_53 ∅ (X ω, Y ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s aux_sym_10975 ih =>
      rw [← ih]
      have h_step_45126 := aux_sym_9833.Cone.zmod_lem_109 S hC (α := Sum.inl a) (γ := Sum.inr a) Sum.inl_ne_inr 0
        (fun j μ hμ => by simpa using hle a j μ hμ) 1 1 (hU s)
      rw [← h_step_45126]
      congr 1
      funext ω
      ext (b | b)
      · by_cases hb : b = a
        · subst hb
          simp [finsetDef_53, aux_sym_10975]
        · simp [finsetDef_53, Function.update_apply, hb]
      · simp [finsetDef_53, Function.update_apply]
  have e0 := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_35 S hC (hU ∅)
  have e1 := aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_35 S hC (hU Finset.univ)
  have aux_sym_1305 : (fun ω α => finsetDef_53 (∅ : Finset σ) (X ω, Y ω) (Sum.inl α)) = X := by
    funext ω α
    simp [finsetDef_53]
  have f1 : (fun ω α => finsetDef_53 (Finset.univ : Finset σ) (X ω, Y ω) (Sum.inl α)) =
      fun ω => X ω + Y ω := by
    funext ω α
    simp [finsetDef_53]
  rw [aux_sym_1305] at e0
  rw [f1] at e1
  rw [key] at e1
  exact e0.symm.trans e1

end auxDef_4963

theorem eq_of_zmod_lem_274 {t m : aux_decl_584 r} (ht : auxDef_3059 n t) (hm : auxDef_3059 n m)
    (hle : ∀ i j, ∀ μ ∈ aux_decl_165 p, t i j μ ≤ m i j μ) {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}
    (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω)) (u : AuxNs269) :
    zmodDef_159 S n t Z u ⊞₂ zmodDef_159 S n m Z₁ u = zmodDef_159 S n t (fun ω => Z ω + Z₁ ω) u ⊞₂ zmodDef_159 S n m Z₁ u := by
  cases u with
  | none =>
    simp only [zmodDef_159, zmodDef_173]
    exact of_zmod_nnreal_lem_48 S (A := t ∘ Fin.rev) (B := m ∘ Fin.rev) (fun i => ht (Fin.rev i))
      (fun i => hm (Fin.rev i)) (fun i j μ hμ => hle (Fin.rev i) j μ hμ) h_step_50207
  | some v =>
    have hT : AuxNs2909 fun ω => (aux_sym_8814 (v : ZMod (p ^ n)) (Z ω), aux_sym_8814 (v : ZMod (p ^ n)) (Z₁ ω)) :=
      h_step_50207.comp (aux_lem_18682 ((auxDef_12074 r (v : ZMod (p ^ n))).prodCongr (auxDef_12074 r (v : ZMod (p ^ n)))))
    have aux_sym_1264 : (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω + Z₁ ω)) =
        fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) + aux_sym_8814 (v : ZMod (p ^ n)) (Z₁ ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    simp only [zmodDef_159, zmodDef_34]
    rw [aux_sym_1264]
    exact of_zmod_nnreal_lem_48 S ht hm hle hT

end aux_sym_10207.AuxNs4689.AuxNs5876
