module

public import Proofs.General.AuxModule58

@[expose] public section

open Finsupp

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6756

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem aux_eq_lem_10435 (hq : 2 ≤ q) (l : ℕ) : AuxClass.size (aux_sym_225 q l) = q := by
  simp [aux_sym_225, AuxClass.size]; omega

theorem aux_lem_32138 {l l' : ℕ} : aux_sym_225 q l = aux_sym_225 q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem aux_iff_lem_1797 (hq : 2 ≤ q) {l : ℕ} {ω ω' : aux_sym_1797} :
    aux_sym_271 q l ω = aux_sym_271 q l ω' ↔ ω (aux_sym_225 q l) = ω' (aux_sym_225 q l) := by
  have h (ω : aux_sym_1797) : (ω (aux_sym_225 q l) : ℕ) < q := (ω (aux_sym_225 q l)).isLt.trans_eq (aux_eq_lem_10435 hq l)
  simp only [aux_sym_271, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : aux_sym_1797) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => aux_sym_271 q (ι l) ω

theorem aux_lem_19409 (ω : aux_sym_1797) (l : ℕ) : ev q ι ω (single l 1) = aux_sym_271 q (ι l) ω := by simp [ev]

theorem aux_eq_lem_8218 {ω ω' : aux_sym_1797} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (aux_sym_225 q (ι l)) = ω' (aux_sym_225 q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [aux_sym_271, h l hl]

open Classical in
def aux_sym_238 (ω : aux_sym_1797) (x : ℕ → ZMod q) : aux_sym_1797 := fun n =>
  if h : ∃ l, aux_sym_225 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem eq_of_zmod_lem_236 (ω : aux_sym_1797) (x : ℕ → ZMod q) {n : aux_sym_247} (h : ∀ l, aux_sym_225 q (ι l) ≠ n) :
    aux_sym_238 ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem eq_of_zmod_lem_371 (hq : 2 ≤ q) (ω : aux_sym_1797) (x : ℕ → ZMod q) (l : ℕ) :
    aux_sym_271 q (ι l) (aux_sym_238 ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', aux_sym_225 q (ι l') = aux_sym_225 q (ι l) := ⟨l, rfl⟩
  simp only [aux_sym_271, aux_sym_238, dite_eq_left e, ι.injective (aux_lem_32138.1 e.choose_spec), Fin.val_ofNat,
    aux_eq_lem_10435 hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem aux_eq_lem_1106 (hq : 2 ≤ q) {ω ω' : aux_sym_1797} (h : ∀ l, aux_sym_271 q (ι l) ω = aux_sym_271 q (ι l) ω')
    (h' : ∀ n, (∀ l, aux_sym_225 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, aux_sym_225 q (ι l) = n
  exacts [e.choose_spec ▸ (aux_iff_lem_1797 hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) : aux_sym_1797 :=
  aux_sym_238 ι ω fun l => ev q ι ω (f (single l 1))

theorem aux_eq_lem_6503 (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, eq_of_zmod_lem_371 ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem aux_eq_lem_6883 (hq : 2 ≤ q) (ω : aux_sym_1797) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  aux_eq_lem_1106 ι hq (fun l => by rw [← aux_lem_19409, aux_eq_lem_6503 ι hq, Module.End.one_apply, aux_lem_19409])
    fun n hn => eq_of_zmod_lem_236 ι ω _ hn

theorem aux_eq_lem_12006 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : aux_sym_1797) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  aux_eq_lem_1106 ι hq (fun l => by simp only [← aux_lem_19409, aux_eq_lem_6503 ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, eq_of_zmod_lem_236 ι _ _ hn]

def aux_sym_47 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm aux_sym_1797 where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← aux_eq_lem_12006 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact aux_eq_lem_6883 ι hq ω
      right_inv ω := by
        rw [← aux_eq_lem_12006 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact aux_eq_lem_6883 ι hq ω }
  map_one' := Equiv.ext (aux_eq_lem_6883 ι hq)
  map_mul' g h := Equiv.ext (aux_eq_lem_12006 ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem eq_of_linear_map_zmod_lem_3 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : aux_sym_1797)
    (a : ℕ →₀ ZMod q) : ev q ι ((aux_sym_47 ι hq g).symm ω) a = ev q ι ω (g a) := aux_eq_lem_6503 ι hq _ ω a

theorem eq_of_linear_map_zmod_lem_2 (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : aux_sym_1797) {n : aux_sym_247}
    (h : ∀ l, aux_sym_225 q (ι l) ≠ n) : (aux_sym_47 ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from eq_of_zmod_lem_236 ι ω _ h

theorem of_zmod_finset_lem_11 (hq : 2 ≤ q) {π : Equiv.Perm aux_sym_1797} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (aux_sym_4531 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, aux_sym_225 q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (aux_sym_3399 : ∀ l ∉ T, g (single l 1) = single l 1)
    (aux_sym_3679 : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => aux_sym_225 q (ι l)) := by
  classical
  set I := T.image fun l => aux_sym_225 q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, aux_sym_225 q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (aux_iff_lem_1797 hq).1 ?_
      rw [← aux_lem_19409, ← aux_lem_19409, aux_sym_4531, aux_sym_3399 l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [aux_sym_4249.aux_sym_3124, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let aux_sym_10858 : aux_sym_1797 := fun n => if n ∈ I then π ω' n else π ω n
  have h_step_29460 : π.symm aux_sym_10858 = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (aux_iff_lem_1797 hq).1 ?_
      rw [← aux_lem_19409, aux_sym_4531, aux_eq_lem_8218 (ω' := π ω') ι fun k hk => ?_, ← aux_sym_4531, aux_lem_19409,
        Equiv.symm_apply_apply]
      · unfold aux_sym_271; rw [h _ hn]
      · have h_step_38230 : aux_sym_225 q (ι k) ∈ I := Finset.mem_image_of_mem _ (aux_sym_3679 l hl hk)
        simp only [aux_sym_10858, h_step_38230, ↓reduceIte]
    · rw [hoff aux_sym_10858 n hn]; simpa [aux_sym_10858, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [aux_sym_10858, hm] using
    (congrFun (show aux_sym_10858 = π ω by rw [← h_step_29460, Equiv.apply_symm_apply]) m).symm

end aux_sym_4249.aux_sym_1256.AuxNs6756
