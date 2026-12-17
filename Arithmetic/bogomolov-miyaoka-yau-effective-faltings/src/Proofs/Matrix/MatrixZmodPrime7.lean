import Proofs.WittVector.MeasureWittZmod

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

namespace AuxNs728

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev aux_decl_632 (V : Type) [Zero V] : G.AuxNs470 dep Unit → G.AuxNs470 dep V := G.AuxNs470.map fun _ => (0 : V)

theorem eq_of_list_lem_82 {α β : Type} (f : α → β) (x : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_6 x l).map f = aux_sym_7815.listDef_6 (x.map f) (l.map (aux_sym_7815.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.inf (y.map f)) ih

theorem eq_of_list_lem_48 {α β : Type} (f : α → β) (x : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_3 x l).map f = aux_sym_7815.listDef_3 (x.map f) (l.map (aux_sym_7815.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.sup (y.map f)) ih

variable (dep) (s : AuxStruct286) (V : Type) [Zero V]

theorem aux_eq_lem_4099 : (G.AuxStruct286.M dep s (V := Unit)).map (aux_decl_632 V) = G.AuxStruct286.M dep s (V := V) := by
  unfold G.AuxStruct286.M
  split
  · rfl
  · rw [eq_of_list_lem_82, List.map_map]
    rfl

theorem aux_eq_lem_12091 : (G.AuxStruct286.AuxStruct4 dep s (V := Unit)).map (aux_decl_632 V) = G.AuxStruct286.AuxStruct4 dep s (V := V) := by
  show aux_sym_7815.inf (aux_sym_7815.map _ _) (aux_sym_7815.map _ _) = _
  rw [aux_eq_lem_4099, eq_of_list_lem_48, List.map_map]
  rfl

theorem eq_of_nnreal_lem_118 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.AuxStruct286.S dep s (V := Unit) (.c ω γ)).map (aux_decl_632 V) = G.AuxStruct286.S dep s (V := V) (.c ω γ) := by
  show aux_sym_7815.sup (aux_sym_7815.inf (aux_sym_7815.map _ _) _) (aux_sym_7815.map _ _) = _
  rw [aux_eq_lem_4099, aux_eq_lem_12091]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_10721 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.AuxStruct196 dep → M) :
    G.aux_sym_53 dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.aux_sym_53]

omit [Fintype ι] [NeZero p] in
theorem matrix_eq_lem_158 : Matrix.of (aux_decl_863 dep p) = 1 := by
  ext α γ
  simp [aux_decl_863, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem zmod_eq_lem_36 (hc : AuxNs4129 ζ ξ κ l) (hE : AuxNs2909 fun ω α => E α ω) (σ : ℝ) :
    auxDef_2123 ξ E (aux_decl_863 dep p) σ ∘ aux_decl_632 (ι → AuxNs265 p) = G.aux_sym_7011 ζ E σ ∘ aux_decl_632 (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, auxDef_2123, G.aux_sym_7011, G.AuxNs470.map]
  rw [aux_eq_lem_10721, aux_eq_lem_10721, matrix_eq_lem_158, hc.aux_sym_5969.base E _ hE]

end AuxNs728
open AuxNs728 in
theorem aux_lem_15116 : AuxNs728 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := zmod_eq_lem_36 hc hE σ
  have hM : (G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) := by
    rw [← aux_eq_lem_4099 dep s (ι → AuxNs265 p), ← aux_eq_lem_4099 dep s (ι → ZMod (p ^ n)), aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, key]
  have hO : (G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) := by
    rw [← aux_eq_lem_12091 dep s (ι → AuxNs265 p), ← aux_eq_lem_12091 dep s (ι → ZMod (p ^ n)), aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [evalDef_17, G.zmodEvalDef, hM, hO]
  · rw [← eq_of_nnreal_lem_118 dep s (ι → AuxNs265 p), ← eq_of_nnreal_lem_118 dep s (ι → ZMod (p ^ n)), aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, key]

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
