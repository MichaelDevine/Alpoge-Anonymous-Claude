module
public import Proofs.Matrix.MatrixTendstoNhdsEq5

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure AuxNs3670 (T : aux_sym_223) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.AuxNs94 (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.AuxNs94 (u' κ)
  aux_sym_940 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], auxDef_13445 T ω (u κ)
  fld_650 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], auxDef_13445 T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), matrixDef_296 T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.aux_sym_332 (u κ) = f * Fintype.card κ

namespace AuxNs3670
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (B : AuxNs3670 T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def AuxStruct101 (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.aux_sym_9569 (-φ) (B.u κ))) atTop (𝓝 0)

theorem aux_lem_7351 : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem aux_mem_lem_1104 : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem aux_eq_lem_3377 (a b : ℝ) : T.aux_sym_9569 a (B.u κ) ⊓ T.aux_sym_9569 b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.aux_sym_9569 a (B.u κ) ⊓ T.aux_sym_9569 b (B.u' κ) ≤ T.aux_sym_9569 (min a b) (B.u κ) ⊓ T.aux_sym_9569 (min a b) (B.u' κ) :=
        inf_le_inf (aux_sym_223.aux_sym_9837 (min_le_left a b) B.aux_lem_7351) (aux_sym_223.aux_sym_9837 (min_le_right a b) B.aux_mem_lem_1104)
    _ = ⊥ := by rw [← aux_sym_223.aux_eq_lem_5686 _ B.aux_lem_7351 B.aux_mem_lem_1104, B.inf, aux_sym_223.aux_eq_lem_13946]

theorem AuxStruct101.mono {S S' : T.Sub (κ × D)} (h : B.AuxStruct101 S) (le : S' ≤ S) : B.AuxStruct101 S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => aux_le_lem_6658 le _)

theorem AuxStruct101.aux_decl_213 {S S' : T.Sub (κ × D)} (h : B.AuxStruct101 S) (h' : B.AuxStruct101 S') : B.AuxStruct101 (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => aux_le_lem_3682 _ _ _)

theorem aux_lem_20516 : B.AuxStruct101 (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.aux_sym_7315 ?_).symm
  calc B.u κ = T.aux_sym_9569 0 (B.u κ) := (aux_sym_223.aux_eq_lem_845 B.aux_lem_7351).symm
    _ ≤ T.aux_sym_9569 (-φ) (B.u κ) := aux_sym_223.aux_sym_9837 (by linarith) B.aux_lem_7351

theorem aux_lem_32299 : B.AuxStruct101 (⊥ : T.Sub (κ × D)) := AuxStruct101.mono B (aux_lem_20516 B) bot_le

theorem AuxStruct101.aux_sym_9569 {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.AuxStruct101 S) (r : ℝ) : B.AuxStruct101 (T.aux_sym_9569 r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.aux_sym_9569 (-(φ + r)) (B.u κ)) = T.rel (T.aux_sym_9569 r S) (T.aux_sym_9569 (-φ) (B.u κ))
  rw [← aux_sym_223.aux_eq_lem_9031 r hS (T.aux_sym_7336 _ _ B.aux_lem_7351), ← aux_sym_223.aux_lem_19528 r _ B.aux_lem_7351, show r + -(φ + r) = -φ by ring]

theorem aux_eq_lem_13945 {S : T.Sub (κ × D)} (h : B.AuxStruct101 S) (ψ : ℝ) : S ⊓ T.aux_sym_9569 ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.aux_sym_9569 ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.aux_sym_9569 (-φ) (B.u κ)) := fun φ => by
    have aux_sym_5944 : Z ⊓ T.aux_sym_9569 (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.aux_sym_9569 (-φ) (B.u κ) ≤ T.aux_sym_9569 (-φ) (B.u κ) ⊓ T.aux_sym_9569 ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.aux_eq_lem_3377 _ _
    calc T.rel Z ⊥ = T.rel Z (T.aux_sym_9569 (-φ) (B.u κ)) := by rw [← aux_sym_5944, T.fld_2898]
      _ ≤ _ := aux_le_lem_6658 inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem aux_eq_lem_11163 {S S' : T.Sub (κ × D)} (h : B.AuxStruct101 S) (h' : B.AuxStruct101 S') (ψ : ℝ) :
    T.rel (S ⊔ T.aux_sym_9569 ψ (B.u' κ)) (S' ⊔ T.aux_sym_9569 ψ (B.u' κ)) = T.rel S S' := by
  set V := T.aux_sym_9569 ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := aux_eq_lem_12995 V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := aux_eq_lem_13945 B (AuxStruct101.aux_decl_213 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [aux_eq_lem_12186 S (le_sup_right : V ≤ S' ⊔ V), ← T.fld_2898 S (S' ⊔ V), hW, T.fld_2898]

theorem AuxStruct101.aux_decl_385 {S : T.Sub (κ × D)} (h : B.AuxStruct101 S) (t : Matrix κ' κ O) : B.AuxStruct101 (matrixDef_296 T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : matrixDef_296 T ω t (T.aux_sym_9569 (-φ) (B.u κ)) ≤ T.aux_sym_9569 (-φ) (B.u κ') := by
    unfold matrixDef_296
    rw [← aux_sym_223.aux_sym_10593 _ _ B.aux_lem_7351]
    exact (aux_sym_223.aux_sym_4375 _ (T.matrix_fld_28 _ _ B.aux_lem_7351) B.aux_lem_7351).2 (B.op t)
  calc T.rel (matrixDef_296 T ω t S) (T.aux_sym_9569 (-φ) (B.u κ')) ≤ T.rel (matrixDef_296 T ω t S) (matrixDef_296 T ω t (T.aux_sym_9569 (-φ) (B.u κ))) :=
        aux_le_lem_3213 _ hle
    _ ≤ T.rel S (T.aux_sym_9569 (-φ) (B.u κ)) := AuxStruct318.aux_le_lem_1306 _ _ _ _

theorem aux_eq_lem_2090 (r : ℝ) : T.aux_sym_9569 r (T.o.pow (κ × D)) = T.aux_sym_9569 r (B.u κ) ⊔ T.aux_sym_9569 r (B.u' κ) := by
  rw [← aux_sym_223.aux_eq_lem_4766 _ B.aux_lem_7351 B.aux_mem_lem_1104, B.sup]

end AuxNs3670

theorem aux_lem_17426 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : auxDef_13445 T ω S) (r : ℝ) : auxDef_13445 T ω (T.aux_sym_9569 r S) := fun a => by
  unfold matrixDef_268 matrixDef_296 at *
  rw [← aux_sym_223.aux_sym_10593 _ _ hS]
  exact (aux_sym_223.aux_sym_4375 _ (T.matrix_fld_28 _ _ hS) hS).2 (h a)

end aux_sym_9833.Field
