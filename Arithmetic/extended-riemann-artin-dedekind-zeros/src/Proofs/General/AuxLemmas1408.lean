module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs4066

theorem aux_lem_3009 {m n : ℕ} (hmn : m = n) {F : aux_sym_1797 → aux_sym_8728 D m} {G : aux_sym_1797 → aux_sym_8728 D n} (h : HEq F G) (o : aux_sym_1797) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem aux_eq_lem_5080 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : aux_sym_8728 D m}
    {y : aux_sym_8728 D n} (h : HEq x y) : aux_sym_1850 b x = aux_sym_1850 b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end AuxNs4066

def auxDef_5878 {N : κ → ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) {M : ℕ} (X : aux_sym_1797 → aux_sym_8728 D M) :
    ∀ α, aux_sym_1797 → aux_sym_8728 D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (aux_sym_899 α)

def auxDef_259 {N : κ → ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) : aux_sym_1797 → ∀ α : {α // α ≠ α₀}, aux_sym_8728 D (N α) :=
  fun o α => aux_sym_899 α o

theorem aux_lem_3138 (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem aux_lem_27023 {N : κ → ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) {M : ℕ} (X : aux_sym_1797 → aux_sym_8728 D M) {α : κ}
    (h : α ≠ α₀) : HEq (auxDef_5878 aux_sym_899 α₀ X α) (aux_sym_899 α) := by
  simp only [auxDef_5878, dif_neg h]
  exact cast_heq _ _

theorem aux_lem_24939 {N : κ → ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) {M : ℕ} (X : aux_sym_1797 → aux_sym_8728 D M) :
    HEq (auxDef_5878 aux_sym_899 α₀ X α₀) X := by
  simp only [auxDef_5878, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem aux_eq_lem_9839 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α))
    (α₀ : κ) {M : ℕ} (X : aux_sym_1797 → aux_sym_8728 D M) :
    (fun o => aux_sym_1850 b (auxDef_5878 aux_sym_899 α₀ X α₀ o)) = fun o => aux_sym_1850 b (X o) := by
  funext o
  exact AuxNs4066.aux_eq_lem_5080 b (Function.update_self α₀ M N)
    (AuxNs4066.aux_lem_3009 (Function.update_self α₀ M N) (aux_lem_24939 aux_sym_899 α₀ X) o)

theorem aux_lem_9246 {N : κ → ℕ} [∀ α, NeZero (N α)] {aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)} (α₀ : κ)
    (h : AuxNs2909 fun o α => aux_sym_899 α o) : AuxNs2909 (aux_sym_352 (aux_sym_899 α₀) (auxDef_259 aux_sym_899 α₀)) :=
  aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt α₀ fun α => aux_sym_8728 D (N α))

theorem aux_lem_1337 {N : κ → ℕ} [∀ α, NeZero (N α)] (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : aux_sym_1797 → aux_sym_8728 D M} {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 (aux_sym_352 X Z) (auxDef_259 aux_sym_899 α₀))) :
    haveI := aux_lem_3138 N α₀ M
    AuxNs2909 fun o => ((fun α => auxDef_5878 aux_sym_899 α₀ X α o), Z o) := by
  haveI := aux_lem_3138 N α₀ M
  have hM : aux_sym_8728 D M = aux_sym_8728 D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, aux_sym_8728 D (N α) = aux_sym_8728 D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (aux_sym_8728 D M × Γ) × (∀ α : {α // α ≠ α₀}, aux_sym_8728 D (N α)) ≃
      (∀ α, aux_sym_8728 D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => aux_sym_8728 D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := aux_sym_1069.aux_lem_17925 h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (AuxNs4066.aux_lem_3009 (Function.update_self α M N) (aux_lem_24939 aux_sym_899 α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (AuxNs4066.aux_lem_3009 (Function.update_of_ne hα M N) (aux_lem_27023 aux_sym_899 α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem aux_lem_11779 {N : κ → ℕ} [∀ α, NeZero (N α)] (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : aux_sym_1797 → aux_sym_8728 D M} (h : AuxNs2909 (aux_sym_352 X (auxDef_259 aux_sym_899 α₀))) :
    haveI := aux_lem_3138 N α₀ M
    AuxNs2909 fun o α => auxDef_5878 aux_sym_899 α₀ X α o := by
  haveI := aux_lem_3138 N α₀ M
  have aux_sym_5944 : AuxNs2909 (aux_sym_352 (aux_sym_352 X fun _ => ()) (auxDef_259 aux_sym_899 α₀)) := by
    have := aux_sym_1069.aux_lem_17925 h
      ((Equiv.prodCongr (Equiv.prodPUnit (aux_sym_8728 D M)).symm (Equiv.refl _)))
    exact this
  have := aux_sym_1069.aux_lem_17925 (aux_lem_1337 aux_sym_899 α₀ (Z := fun _ => ()) aux_sym_5944)
    (Equiv.prodPUnit (∀ α, aux_sym_8728 D (Function.update N α₀ M α)))
  exact this

theorem aux_lem_19530 {N : κ → ℕ} [∀ α, NeZero (N α)] (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 D (N α)) (α₀ : κ)
    {X : aux_sym_1797 → aux_sym_8728 D (N α₀)} (h : AuxNs2909 (aux_sym_352 X (auxDef_259 aux_sym_899 α₀))) :
    AuxNs2909 fun o α => Function.update aux_sym_899 α₀ X α o := by
  have h' := aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt α₀ fun α => aux_sym_8728 D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, auxDef_259, Function.update_of_ne hα]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814
