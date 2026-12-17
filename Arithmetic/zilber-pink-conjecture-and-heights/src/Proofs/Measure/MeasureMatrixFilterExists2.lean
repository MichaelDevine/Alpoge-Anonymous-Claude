module
public import Proofs.Measure.MeasureMatrixTendstoDefs3
import Proofs.Matrix.MatrixEnnrealFinset2
import Proofs.Matrix.MatrixTendstoFilterLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem AuxStruct262.aux_lem_12518 (N : AuxStruct262.{0} ℤ) (h : N.AuxNs5212) :
    ∃ T : aux_sym_223, Nonempty (N.AuxNs199 T.toAuxStruct262) := by
  obtain ⟨r⟩ := AuxNs1472.aux_lem_93 (M := N.toAuxStruct318) (AuxNs1472.aux_lem_1233 (N := N))
  exact ⟨AuxNs1472.aux_decl_184 r h, ⟨AuxNs1472.aux_sym_369 r h⟩⟩

namespace aux_sym_223
variable {C : aux_sym_223} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem aux_eq_lem_2090 (φ : ℝ) : C.aux_sym_9569 φ (C.o.pow ι) = C.toAuxStruct262.auxDef_3261 φ ι := C.fld_178 φ ⟨_, C.aux_sym_2712 ι⟩
private theorem aux_eq_lem_378 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.aux_sym_3054 φ S = C.aux_sym_3054 φ S') : S = S' :=
  le_antisymm (aux_le_lem_7928 hS hS' fun φ => h φ ▸ le_sup_left) (aux_le_lem_7928 hS' hS fun φ => h φ ▸ le_sup_left)
private theorem aux_eq_lem_3501 (t φ : ℝ) (hS : S ∈ C.C ι) : C.aux_sym_3054 φ (C.aux_sym_9569 t S) = C.aux_sym_9569 t (C.aux_sym_3054 (φ - t) S) :=
  C.aux_sym_8679 t φ S hS
private theorem aux_mem_lem_1898 : C.o ∈ C.C Unit := aux_eq_lem_16223 C.o ▸ aux_mem_lem_2553 (T := C) (ι := Unit)
private theorem aux_eq_lem_16297 {φ : ℝ} (h : 0 ≤ φ) : C.aux_sym_3054 φ C.o = C.o :=
  sup_eq_left.2 ((C.aux_sym_2354 φ h _ (aux_mem_lem_2553 (ι := Unit))).trans (aux_eq_lem_16223 C.o).le)
end aux_sym_223

private theorem eq_of_matrix_lem_720 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (AuxStruct26.Sub.aux_decl_369 v fun i => U i ⊔ W) ⊔ W.pow ρ = AuxStruct26.Sub.aux_decl_369 v U ⊔ W.pow ρ := by
  have : (AuxStruct26.Sub.aux_decl_369 v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => AuxNs1472.aux_le_lem_1026 _ _
  rw [AuxNs1472.of_matrix_lem_353, sup_assoc, sup_eq_right.2 this]

namespace AuxNs5589
variable {T : Type} [Preorder T] (τ : AuxNs5589 T)

private theorem AuxNs1572.aux_lem_376 {τ : AuxNs5589 T} (P : τ.AuxNs1572) {C : aux_sym_223} (e : P.N.AuxNs199 C.toAuxStruct262)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 φ Unit) (C.aux_sym_3054 φ V) := by
  have hc : ∀ n : ℕ, e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.AuxNs504 (P.N.auxDef_3261 φ Unit) (C.aux_sym_9569 φ (C.o.pow Unit)) := fun φ => by rw [aux_sym_223.aux_eq_lem_2090]; exact e.aux_lem_1494 φ
  obtain ⟨V, hV, h_step_20369⟩ := C.limit _ (fun n => (hc n).aux_sym_208) fun n => (hc n).aux_lem_392 (by
    have := (hc (n + 1)).aux_decl_213 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (AuxNs1472.aux_lem_5018 (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).aux_decl_213 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (AuxNs1472.aux_lem_5018 hn), ← h_step_20369, sup_assoc,
    sup_eq_right.2 (aux_sym_223.aux_sym_9837 hn aux_sym_223.aux_mem_lem_2553)] at this

theorem AuxNs1572.aux_lem_24384 {τ : AuxNs5589 T} (P : τ.AuxNs1572) {C : aux_sym_223} (e : P.N.AuxNs199 C.toAuxStruct262) :
    Nonempty τ.Real := by
  choose V hV h_step_11801 using P.aux_lem_376 e
  have h_step_3053 : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.AuxNs504 (P.U l ⊔ P.N.auxDef_3261 n Unit) (C.aux_sym_3054 n S)) → V l = S :=
    fun hS h => aux_sym_223.aux_eq_lem_378 (hV _) hS fun n => (h_step_11801 _ n).aux_lem_392 (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => aux_sym_223.aux_le_lem_7928 (hV l) (hV l') fun n =>
      le_sup_left.trans ((h_step_11801 l n).mono (h_step_11801 l' n) (sup_le_sup_right (P.mono hl) _))
    fld_718 := h_step_3053 aux_sym_223.aux_mem_lem_1898 fun n => ?_
    aux_sym_6494 := fun ϑ l => h_step_3053 (C.aux_sym_7336 _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => h_step_11801 p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.auxDef_3261 0 Unit := by
      rw [← P.fld_718 0, neg_zero]
      exact le_antisymm (P.mono (τ.aux_sym_9354 0 le_rfl _)) (P.mono (τ.aux_sym_9410 _))
    rw [aux_sym_223.aux_eq_lem_16297 n.cast_nonneg, ho, sup_eq_left.2 (AuxNs1472.aux_lem_5018 n.cast_nonneg), ← aux_sym_223.aux_eq_lem_16223 C.o,
      ← aux_sym_223.aux_eq_lem_845 aux_sym_223.aux_mem_lem_2553, aux_sym_223.aux_eq_lem_2090]
    exact e.aux_lem_1494 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (h_step_11801 l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.auxDef_3261 (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.fld_178 (-ϑ) ⟨_, (h_step_11801 l (n + ϑ)).aux_sym_208⟩
    rw [neg_neg] at h2
    have := (h_step_11801 l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← aux_sym_223.aux_eq_lem_3501 _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := AuxStruct262.AuxNs199.AuxNs504.of_matrix_lem_353 v (fun i => h_step_11801 (l i) φ) (e.aux_lem_1494 (ι := ρ) φ)
    simp only [aux_sym_223.aux_sym_3054] at key
    rw [← AuxNs1472.aux_eq_lem_1585 (N := P.N) (ι := ρ) φ, eq_of_matrix_lem_720, ← AuxNs1472.aux_eq_lem_1585 (N := C.toAuxStruct262) (ι := ρ) φ,
      ← aux_sym_223.aux_eq_lem_2090 (ι := Unit), aux_sym_223.aux_eq_lem_16223 C.o, eq_of_matrix_lem_720] at key
    rw [aux_sym_223.aux_sym_3054, aux_sym_223.aux_lem_31648 φ aux_sym_223.aux_mem_lem_1898, ← AuxNs1472.aux_eq_lem_1585 (N := P.N) (ι := ρ) φ]
    exact key.aux_sym_10069

namespace Real
variable {τ} (R : τ.Real)

private theorem aux_eq_lem_5076 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem matrix_eq_lem_21 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.aux_sym_9569 (φ i) R.C.o) :
    (AuxStruct26.Sub.aux_decl_369 v fun i => R.C.aux_sym_3054 (φ i) (R.U (l i))) = AuxStruct26.Sub.aux_decl_369 (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [AuxNs1472.eq_of_matrix_lem_54]
  simp only [aux_sym_223.aux_sym_3054, aux_sym_223.aux_eq_lem_16223, h₁, h₂]
  exact AuxNs1472.of_matrix_lem_353 v _ _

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
  have h_step_38512 : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.aux_sym_9569 φ R.C.o := fun φ => by rw [R.aux_sym_6494, R.fld_718, neg_neg]
  have h_step_253 : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.aux_sym_9569 φ R.C.o := fun g φ => by
    rw [R.aux_eq_lem_5076 (shift g _ _), R.aux_sym_6494, R.aux_eq_lem_5076 (base g), R.fld_718, neg_neg]
  obtain ⟨a, ha⟩ := R.C.aux_lem_23046 (fun p : T × ℝ => R.C.aux_sym_3054 p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.aux_eq_lem_5076 (one p.1)])
    (fun g h p => by simp only [R.aux_eq_lem_5076 (mul g h p.1)])
    (fun g ρ κ _ _ v α aux_sym_6589 => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.matrix_eq_lem_21 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => h_step_253 g _
      have e₂ := R.matrix_eq_lem_21 v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => h_step_38512 _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (AuxStruct26.Sub.aux_decl_369 v fun i => R.C.aux_sym_3054 (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toAuxStruct262.aux_lem_4523 aux_sym_6589 fun i => R.C.fld_2495 _ _ (R.mem _)
      show R.C.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => R.C.aux_sym_3054 (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.aux_eq_lem_13753 _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.fld_718, aux_sym_223.aux_eq_lem_16297 le_rfl], fun g => by
      simp only [R.aux_eq_lem_5076 (base g), R.fld_718, aux_sym_223.aux_eq_lem_16297 le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.aux_sym_6494, neg_neg, aux_sym_223.aux_eq_lem_3501 _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.aux_eq_lem_5076 (shift g _ _), R.aux_sym_6494, neg_neg, aux_sym_223.aux_eq_lem_3501 _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => aux_sym_223.aux_eq_lem_378 (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553), a.aux_eq_lem_2090]
  rfl
end AuxNs5589

end aux_sym_4249
