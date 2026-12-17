import Proofs.ZMod.ZmodPrimeFinset

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

section aux_sym_8238
variable {α β : Type}

theorem aux_eq_lem_11350 (g : α → β) (x y : aux_sym_7815 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem aux_eq_lem_2914 (g : α → β) (x y : aux_sym_7815 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem aux_eq_lem_15435 (g : α → β) (a : α) : (aux_sym_7815.atom a).map g = aux_sym_7815.atom (g a) := rfl

theorem eq_of_list_lem_82 (g : α → β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_6 x₀ l).map g = aux_sym_7815.listDef_6 (x₀.map g) (l.map (aux_sym_7815.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.inf (y.map g)) ih

theorem eq_of_list_lem_48 (g : α → β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (aux_sym_7815.listDef_3 x₀ l).map g = aux_sym_7815.listDef_3 (x₀.map g) (l.map (aux_sym_7815.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (aux_sym_7815.sup (y.map g)) ih

theorem aux_eq_lem_8320 {γ : Type} (g : α → aux_sym_7815 β) (h : β → γ) (x : aux_sym_7815 α) :
    (x.aux_decl_5 g).map h = x.aux_decl_5 fun a => (g a).map h :=
  aux_sym_7815.aux_eq_lem_7270 _ _ _
end aux_sym_8238

section AuxStruct286
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : AuxStruct286) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem aux_eq_lem_12769 (a : G.AuxNs470 dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.AuxNs470 dep V') := by
  unfold G.AuxNs470.map
  rw [ha, hf]

theorem aux_eq_lem_1405 : (G.AuxStruct286.M dep s (V := V)).map (G.AuxNs470.map f) = G.AuxStruct286.M dep s (V := V') := by
  have h_step_14885 : ∀ b, (G.AuxStruct286.aux_sym_1920 dep s b : aux_sym_7815 (G.AuxNs470 dep V)).map (G.AuxNs470.map f) = G.AuxStruct286.aux_sym_1920 dep s b := fun b =>
    congrArg₂ aux_sym_7815.inf (congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl))
      (congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl))
  unfold G.AuxStruct286.M
  generalize (Finset.univ : Finset (G.aux_sym_788 dep)).toList = L
  cases L with
  | nil => exact congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl)
  | cons b l =>
    rw [eq_of_list_lem_82, h_step_14885, List.map_map, show (aux_sym_7815.map (G.AuxNs470.map f) ∘ G.AuxStruct286.aux_sym_1920 dep s) = G.AuxStruct286.aux_sym_1920 dep s from
      funext h_step_14885]

theorem aux_eq_lem_13529 : (G.AuxStruct286.AuxStruct4 dep s (V := V)).map (G.AuxNs470.map f) = G.AuxStruct286.AuxStruct4 dep s (V := V') := by
  unfold G.AuxStruct286.AuxStruct4
  rw [aux_eq_lem_11350, aux_eq_lem_1405 s f hf, eq_of_list_lem_48, List.map_map, aux_eq_lem_15435, aux_eq_lem_12769 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg aux_sym_7815.atom (aux_eq_lem_12769 f hf _ rfl)

theorem aux_eq_lem_13117 {W : Type} (g : W → V) (a : aux_sym_5167.AuxNs4792 ι W) :
    (G.AuxStruct286.S dep s (G.auxDef_14061 g a)).map (G.AuxNs470.map f) = G.AuxStruct286.S dep s (G.auxDef_14061 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.auxDef_14061, G.AuxStruct286.S]
    rw [aux_eq_lem_2914, aux_eq_lem_11350, aux_eq_lem_1405 s f hf, aux_eq_lem_13529 s f hf, aux_eq_lem_15435]
    rfl
  | c ω γ =>
    simp only [G.auxDef_14061, G.AuxStruct286.S]
    rw [aux_eq_lem_2914, aux_eq_lem_11350, aux_eq_lem_1405 s f hf, aux_eq_lem_13529 s f hf, aux_eq_lem_15435, aux_eq_lem_12769 f hf _ rfl]
    rfl
end AuxStruct286

theorem aux_lem_33273 : zmodPrimeEvalDef := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : aux_sym_3628 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.aux_sym_7206 up
  rw [aux_eq_lem_8320]
  refine congrArg (aux_sym_7815.eval _) (congrArg (fun F => aux_sym_7815.aux_decl_5 F x) (funext fun a => ?_))
  exact (aux_eq_lem_13117 s (fun v : aux_sym_3628 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : aux_sym_3628 T)) a).symm

theorem aux_lem_24803 : zmodDef_215 := by
  intro T Q J q y e p y' h_step_8023 hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o h_step_8023.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end aux_sym_5167.E.AuxNs3967
