module

public import Proofs.General.AuxModule58

@[expose] public section

open Finsupp
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6756
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem aux_lem_32138 {l l' : ℕ} : aux_sym_225 q l = aux_sym_225 q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem aux_iff_lem_1797 (hq : 2 ≤ q) {l : ℕ} {ω ω' : aux_sym_1797} : aux_sym_271 q l ω = aux_sym_271 q l ω' ↔ ω (aux_sym_225 q l) = ω' (aux_sym_225 q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [aux_sym_271, aux_sym_271, h]⟩
  have lt : ∀ ω : aux_sym_1797, (ω (aux_sym_225 q l) : ℕ) < q := fun ω => (ω (aux_sym_225 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : aux_sym_1797) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => aux_sym_271 q (ι l) ω
theorem aux_lem_19409 (ω : aux_sym_1797) (l : ℕ) : ev q ι ω (single l 1) = aux_sym_271 q (ι l) ω := by simp [ev]
theorem aux_eq_lem_8218 {ω ω' : aux_sym_1797} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (aux_sym_225 q (ι l)) = ω' (aux_sym_225 q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [aux_sym_271, h l hl]

open Classical in
def aux_sym_238 (ω : aux_sym_1797) (x : ℕ → ZMod q) : aux_sym_1797 := fun n =>
  if h : ∃ l, aux_sym_225 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem eq_of_zmod_lem_236 (ω : aux_sym_1797) (x : ℕ → ZMod q) {n : aux_sym_247} (h : ∀ l, aux_sym_225 q (ι l) ≠ n) : aux_sym_238 ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem eq_of_zmod_lem_371 (hq : 2 ≤ q) (ω : aux_sym_1797) (x : ℕ → ZMod q) (l : ℕ) : aux_sym_271 q (ι l) (aux_sym_238 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', aux_sym_225 q (ι l') = aux_sym_225 q (ι l) := ⟨l, rfl⟩
  have size : AuxClass.size (aux_sym_225 q (ι l)) = q := Nat.sub_add_cancel hq
  rw [aux_sym_271, aux_sym_238, dite_eq_left h, ι.injective (aux_lem_32138.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem aux_eq_lem_1106 (hq : 2 ≤ q) {ω ω' : aux_sym_1797} (h : ∀ l, aux_sym_271 q (ι l) ω = aux_sym_271 q (ι l) ω')
    (h' : ∀ n, (∀ l, aux_sym_225 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, aux_sym_225 q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (aux_iff_lem_1797 hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) : aux_sym_1797 := aux_sym_238 ι ω fun l => ev q ι ω (f (single l 1))
theorem aux_eq_lem_6503 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [aux_lem_19409, pull, eq_of_zmod_lem_371 ι hq]
theorem aux_eq_lem_6883 (hq : 2 ≤ q) (ω : aux_sym_1797) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  aux_eq_lem_1106 ι hq (fun l => by rw [← aux_lem_19409, aux_eq_lem_6503 ι hq, Module.End.one_apply, aux_lem_19409]) fun _ => eq_of_zmod_lem_236 ι _ _
theorem aux_eq_lem_12006 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine aux_eq_lem_1106 ι hq (fun l => ?_) fun n hn => ?_
  · rw [← aux_lem_19409, ← aux_lem_19409, aux_eq_lem_6503 ι hq, aux_eq_lem_6503 ι hq, aux_eq_lem_6503 ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, eq_of_zmod_lem_236 ι _ _ hn, eq_of_zmod_lem_236 ι _ _ hn, eq_of_zmod_lem_236 ι _ _ hn]

def aux_sym_47 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm aux_sym_1797 where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← aux_eq_lem_12006 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact aux_eq_lem_6883 ι hq ω
      right_inv ω := by rw [← aux_eq_lem_12006 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact aux_eq_lem_6883 ι hq ω }
  map_one' := Equiv.ext (aux_eq_lem_6883 ι hq)
  map_mul' g h := Equiv.ext (aux_eq_lem_12006 ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem eq_of_linear_map_zmod_lem_3 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : aux_sym_1797) (a : ℕ →₀ ZMod q) :
    ev q ι ((aux_sym_47 ι hq g).symm ω) a = ev q ι ω (g a) := aux_eq_lem_6503 ι hq _ ω a
theorem eq_of_linear_map_zmod_lem_2 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : aux_sym_1797) {n : aux_sym_247}
    (h : ∀ l, aux_sym_225 q (ι l) ≠ n) : (aux_sym_47 ι hq g).symm ω n = ω n :=
  eq_of_zmod_lem_236 ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem of_zmod_finset_lem_11 (hq : 2 ≤ q) {π : Equiv.Perm aux_sym_1797} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (aux_sym_4531 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, aux_sym_225 q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (aux_sym_3399 : ∀ l ∉ T, g (single l 1) = single l 1) (aux_sym_3679 : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => aux_sym_225 q (ι l)) := by
  refine Renaming.aux_decl_130 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, aux_sym_225 q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (aux_iff_lem_1797 hq).1 ?_
      rw [← aux_lem_19409, aux_sym_4531, aux_sym_3399 l fun hl => hn (Finset.mem_image_of_mem _ hl), aux_lem_19409]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (aux_iff_lem_1797 hq).1 ?_
    rw [← aux_lem_19409, ← aux_lem_19409, aux_sym_4531, aux_sym_4531]
    exact aux_eq_lem_8218 ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (aux_sym_3679 l hl hk)⟩

end aux_sym_4249.aux_sym_1256.AuxNs6756
