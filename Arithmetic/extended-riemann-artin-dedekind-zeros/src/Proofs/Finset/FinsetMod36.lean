module
public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs207.AuxNs1194
open aux_sym_4249 aux_sym_4249.aux_sym_1256

abbrev finsetDef_96 (I : Finset aux_sym_247) : Type := (n : I) → Fin (AuxClass.size (n : aux_sym_247))

theorem aux_sym_8342 {S : Finset aux_sym_247} {ω ω' : aux_sym_1797} : (aux_sym_90 S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem aux_iff_lem_2007 {S : Finset aux_sym_247} {ω ω' : aux_sym_1797} : (aux_sym_3124 S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem of_finset_lem_75 {g : Equiv.Perm aux_sym_1797} {S : Finset aux_sym_247} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => aux_sym_8342.2 (h₁ ω), fun ω ω' h => aux_iff_lem_2007.2 (h₂ ω ω' (aux_iff_lem_2007.1 h))⟩

def aux_sym_229 (I : Finset aux_sym_247) (ω : aux_sym_1797) (x : finsetDef_96 I) : aux_sym_1797 := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem eq_of_finset_lem_255 (I : Finset aux_sym_247) (ω : aux_sym_1797) : aux_sym_229 I ω (aux_sym_9859 I ω) = ω := by
  funext n
  unfold aux_sym_229 aux_sym_9859
  split_ifs <;> rfl

theorem eq_of_finset_lem_398 (I : Finset aux_sym_247) (ω : aux_sym_1797) (x : finsetDef_96 I) : aux_sym_9859 I (aux_sym_229 I ω x) = x := by
  funext n
  simp [aux_sym_229, aux_sym_9859, n.2]

theorem eq_of_finset_lem_209 {I : Finset aux_sym_247} (ω : aux_sym_1797) (x : finsetDef_96 I) {n : aux_sym_247} (h : n ∉ I) : aux_sym_229 I ω x n = ω n := by
  simp [aux_sym_229, h]

theorem eq_of_finset_lem_138 {I : Finset aux_sym_247} (ω : aux_sym_1797) (x : finsetDef_96 I) {n : aux_sym_247} (h : n ∈ I) : aux_sym_229 I ω x n = x ⟨n, h⟩ := by
  simp [aux_sym_229, h]

theorem eq_of_finset_lem_302 (I : Finset aux_sym_247) (ω : aux_sym_1797) (x y : finsetDef_96 I) : aux_sym_229 I (aux_sym_229 I ω x) y = aux_sym_229 I ω y := by
  funext n
  unfold aux_sym_229
  split_ifs <;> rfl

def aux_decl_96 (I : Finset aux_sym_247) (Φ : aux_sym_1797 → Equiv.Perm (finsetDef_96 I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm aux_sym_1797 where
  toFun ω := aux_sym_229 I ω (Φ ω (aux_sym_9859 I ω))
  invFun ω := aux_sym_229 I ω ((Φ ω).symm (aux_sym_9859 I ω))
  left_inv ω := by
    have h : Φ (aux_sym_229 I ω (Φ ω (aux_sym_9859 I ω))) = Φ ω := hΦ _ _ fun n hn => eq_of_finset_lem_209 _ _ hn
    simp only [h, eq_of_finset_lem_398, Equiv.symm_apply_apply, eq_of_finset_lem_302, eq_of_finset_lem_255]
  right_inv ω := by
    have h : Φ (aux_sym_229 I ω ((Φ ω).symm (aux_sym_9859 I ω))) = Φ ω := hΦ _ _ fun n hn => eq_of_finset_lem_209 _ _ hn
    simp only [h, eq_of_finset_lem_398, Equiv.apply_symm_apply, eq_of_finset_lem_302, eq_of_finset_lem_255]

section Twist

variable {I : Finset aux_sym_247} {Φ : aux_sym_1797 → Equiv.Perm (finsetDef_96 I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem aux_eq_lem_4338 (ω : aux_sym_1797) : aux_decl_96 I Φ hΦ ω = aux_sym_229 I ω (Φ ω (aux_sym_9859 I ω)) := rfl

theorem aux_eq_lem_6133 (ω : aux_sym_1797) : (aux_decl_96 I Φ hΦ).symm ω = aux_sym_229 I ω ((Φ ω).symm (aux_sym_9859 I ω)) := rfl

theorem of_finset_lem_216 {S : Finset aux_sym_247} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (aux_decl_96 I Φ hΦ) S := by
  refine of_finset_lem_75 (fun ω n hn => eq_of_finset_lem_209 _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [aux_eq_lem_4338, aux_eq_lem_4338, hS ω ω' h]
  have hx : aux_sym_9859 I ω = aux_sym_9859 I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [eq_of_finset_lem_138 _ _ hn', eq_of_finset_lem_138 _ _ hn']
  · rw [eq_of_finset_lem_209 _ _ hn', eq_of_finset_lem_209 _ _ hn', h n hn]

end Twist

def aux_sym_4323 (D : Finset aux_sym_247) (σ : aux_sym_1797 → (n : aux_sym_247) → Equiv.Perm (Fin (AuxClass.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm aux_sym_1797 where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section aux_sym_4159

variable {D : Finset aux_sym_247} {σ : aux_sym_1797 → (n : aux_sym_247) → Equiv.Perm (Fin (AuxClass.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem aux_eq_lem_14249 (ω : aux_sym_1797) (n : aux_sym_247) : aux_sym_4323 D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem aux_eq_lem_5625 (ω : aux_sym_1797) (n : aux_sym_247) : (aux_sym_4323 D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem aux_eq_lem_6747 (ω : aux_sym_1797) {n : aux_sym_247} (hn : n ∉ D) : aux_sym_4323 D σ hD hσ ω n = ω n := by
  rw [aux_eq_lem_14249, hD ω n hn]
  rfl

theorem aux_eq_lem_3159 (ω : aux_sym_1797) {n : aux_sym_247} (hn : n ∉ D) : (aux_sym_4323 D σ hD hσ).symm ω n = ω n := by
  rw [aux_eq_lem_5625, hD ω n hn]
  rfl

theorem of_finset_lem_160 {S : Finset aux_sym_247} (h_step_48966 : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (aux_sym_4323 D σ hD hσ) S := by
  refine of_finset_lem_75 (fun ω n hn => aux_eq_lem_6747 ω fun h => hn (h_step_48966 h)) fun ω ω' h n hn => ?_
  rw [aux_eq_lem_14249, aux_eq_lem_14249, hS ω ω' h, h n hn]

end aux_sym_4159

end aux_sym_10207.AuxNs207.AuxNs1194
