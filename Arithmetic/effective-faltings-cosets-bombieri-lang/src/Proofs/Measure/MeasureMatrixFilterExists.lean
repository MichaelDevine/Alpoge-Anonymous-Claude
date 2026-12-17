module

public import Proofs.Measure.MeasureMatrixTendstoDefs3
import Proofs.Matrix.MatrixEnnrealFinset
import Proofs.Matrix.MatrixFilterNormDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxStruct262.aux_lem_12518 (N : AuxStruct262.{0} ℤ) (h : N.AuxNs5212) :
    ∃ T : aux_sym_223, Nonempty (N.AuxNs199 T.toAuxStruct262) :=
  (AuxNs1472.aux_lem_93 AuxNs1472.aux_lem_1233).elim fun r => ⟨AuxNs1472.aux_decl_184 r h, ⟨AuxNs1472.aux_sym_369 r h⟩⟩

namespace aux_sym_223
variable {C : aux_sym_223} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem aux_eq_lem_2090 (φ : ℝ) : C.aux_sym_9569 φ (C.o.pow ι) = C.toAuxStruct262.auxDef_3261 φ ι := C.fld_178 φ ⟨_, C.aux_sym_2712 ι⟩

private theorem aux_eq_lem_378 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.aux_sym_3054 φ S = C.aux_sym_3054 φ S') : S = S' :=
  le_antisymm (aux_le_lem_7928 hS hS' fun φ => h φ ▸ le_sup_left) (aux_le_lem_7928 hS' hS fun φ => h φ ▸ le_sup_left)

private theorem aux_eq_lem_3501 (t φ : ℝ) (hS : S ∈ C.C ι) : C.aux_sym_3054 φ (C.aux_sym_9569 t S) = C.aux_sym_9569 t (C.aux_sym_3054 (φ - t) S) :=
  C.aux_sym_8679 t φ S hS

private theorem aux_eq_lem_16297 {φ : ℝ} (h : 0 ≤ φ) : C.aux_sym_3054 φ C.o = C.o := by
  rw [aux_sym_3054, aux_eq_lem_2090, sup_eq_left]
  simpa only [AuxNs1472.aux_eq_lem_7191, AuxStruct26.Sub.aux_eq_lem_16223] using AuxNs1472.aux_lem_5018 (N := C.toAuxStruct262) (ι := Unit) h
end aux_sym_223

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

private theorem AuxNs1572.aux_lem_376 {τ : AuxNs5589 T} (P : τ.AuxNs1572) {C : aux_sym_223} (e : P.N.AuxNs199 C.toAuxStruct262) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 φ Unit) (C.aux_sym_3054 φ V) := by
  have self : ∀ φ : ℝ, e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.aux_sym_9569 φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').aux_decl_213 (e.aux_lem_1494 φ)
    rwa [sup_assoc, sup_eq_right.2 (AuxNs1472.aux_lem_5018 h), ← aux_sym_223.aux_eq_lem_2090] at this
  obtain ⟨V, hV, h_step_3053⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).aux_sym_208)
    fun n => (self n).aux_lem_392 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← h_step_3053, sup_assoc, sup_eq_right.2 (aux_sym_223.aux_sym_9837 (Nat.le_ceil φ) aux_sym_223.aux_mem_lem_2553)] at this

theorem AuxNs1572.aux_lem_24384 {τ : AuxNs5589 T} (P : τ.AuxNs1572) {C : aux_sym_223} (e : P.N.AuxNs199 C.toAuxStruct262) :
    Nonempty τ.Real := by
  choose V mem hV using P.aux_lem_376 e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, fld_718 := ?_, aux_sym_6494 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact aux_sym_223.aux_le_lem_7928 (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← AuxNs1472.aux_eq_lem_7191, ← P.fld_718, neg_zero]
      exact le_antisymm (P.mono (τ.aux_sym_9354 0 le_rfl _)) (P.mono (τ.aux_sym_9410 _))
    refine aux_sym_223.aux_eq_lem_378 (mem _) (AuxStruct26.Sub.aux_eq_lem_16223 C.o ▸ aux_sym_223.aux_mem_lem_2553) fun φ => (hV τ.o φ).aux_lem_392 ?_
    rw [ho, aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_2090]
    simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using e.aux_lem_8472.aux_decl_213 (e.aux_lem_1494 (ι := Unit) φ)
  · refine aux_sym_223.aux_eq_lem_378 (mem _) (C.aux_sym_7336 _ _ (mem l)) fun φ => (hV _ φ).aux_lem_392 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.fld_178] at this
    rw [aux_sym_223.aux_eq_lem_3501 _ _ (mem l)]
    simpa only [neg_neg] using this
  · have aux_sym_2842 : ∀ {M : AuxStruct26.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (AuxStruct26.Sub.aux_decl_369 v fun i => U i ⊔ O) ⊔ O.pow ρ = AuxStruct26.Sub.aux_decl_369 v U ⊔ O.pow ρ := fun U O => by
      rw [AuxNs1472.of_matrix_lem_353, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => AuxNs1472.aux_le_lem_1026 _ O))
    have := (AuxStruct262.AuxNs199.AuxNs504.of_matrix_lem_353 v (fun i => hV (l i) φ) (e.aux_lem_1494 φ)).aux_sym_10069
    simp only [aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_2090] at this ⊢
    rw [← AuxNs1472.aux_eq_lem_1585 (ι := ρ), ← AuxNs1472.aux_eq_lem_1585 (ι := ρ), aux_sym_2842, aux_sym_2842, AuxNs1472.aux_eq_lem_1585, AuxNs1472.aux_eq_lem_1585] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem aux_eq_lem_5076 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem matrix_eq_lem_21 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.aux_sym_9569 (φ i) R.C.o) :
    (AuxStruct26.Sub.aux_decl_369 v fun i => R.C.aux_sym_3054 (φ i) (R.U (l i))) = AuxStruct26.Sub.aux_decl_369 (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [AuxNs1472.eq_of_matrix_lem_54, h₁, h₂, aux_sym_223.aux_sym_3054, AuxNs1472.of_matrix_lem_353, AuxStruct26.Sub.aux_eq_lem_16223]

private theorem aux_eq_lem_13753 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (AuxStruct26.Sub.aux_decl_369 v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (AuxStruct26.Sub.aux_decl_369 v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.U (l i)) = R.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (aux_sym_223.tendsto_nhds_lem_41 hl)
    ((aux_sym_223.tendsto_nhds_lem_41 hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.aux_lem_23046 {τ : AuxNs5589 T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.AuxStruct247 Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have h_step_45126 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.aux_sym_9569 t (R.U (ψ g l)) := fun g t l => by
    rw [R.aux_eq_lem_5076 (shift g _ l), R.aux_sym_6494, neg_neg]
  have h_step_3053 : ∀ t φ l, R.C.aux_sym_3054 (φ + t) (R.C.aux_sym_9569 t (R.U l)) = R.C.aux_sym_9569 t (R.C.aux_sym_3054 φ (R.U l)) := fun t φ l => by
    rw [aux_sym_223.aux_eq_lem_3501 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.aux_lem_23046 (fun p : T × ℝ => R.C.aux_sym_3054 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.aux_eq_lem_5076 (one p.1)]) (fun g h p => by simp only [R.aux_eq_lem_5076 (mul g h p.1)])
    (fun g ρ κ _ _ v α aux_sym_6589 => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.matrix_eq_lem_21 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.aux_sym_6494, neg_neg, R.fld_718]
      have e₂ := R.matrix_eq_lem_21 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, h_step_45126, R.aux_eq_lem_5076 (base g), R.fld_718]
      rw [e₁, e₂]
      exact R.aux_eq_lem_13753 _ (e₂ ▸ R.C.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.fld_718, aux_sym_223.aux_eq_lem_16297 le_rfl], fun g => by
      simp only [R.aux_eq_lem_5076 (base g), R.fld_718, aux_sym_223.aux_eq_lem_16297 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.aux_sym_6494, neg_neg, h_step_3053], fun g => by simp only [h_step_45126, h_step_3053]⟩
  refine ⟨a, fun g l => aux_sym_223.aux_eq_lem_378 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), aux_sym_223.aux_sym_3054, aux_sym_223.aux_sym_3054, a.sup g _ (R.mem l) _ (R.C.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553),
    a.aux_sym_9569 g _ _ aux_sym_223.aux_mem_lem_2553, a.o]
end AuxNs5589

end aux_sym_4249
