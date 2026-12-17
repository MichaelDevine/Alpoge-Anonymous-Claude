module

public import Proofs.Submodule.SubmoduleLinearMapZmodIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_4249.aux_sym_1256
variable {p m a b : ℕ}

def aux_sym_4640 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem finset_eq_lem_101 (h : a ≠ b) (l : ℕ) : aux_sym_4640 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [aux_sym_4640, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem aux_eq_lem_7465 (h : a ≠ b) : finsuppDef_46 p m (aux_sym_4640 a b) 1 = .span _ {aux_sym_253 a, aux_sym_253 b} := by
  have : {l | aux_sym_4640 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, finset_eq_lem_101 h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [finsuppDef_46, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem aux_eq_lem_12224 (v : aux_sym_7019 p m) : aux_sym_251 (-v) = aux_sym_251 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem eq_of_zmod_lem_176 {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : aux_sym_7019 p m) : aux_sym_251 (n • u • v) = aux_sym_251 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem of_zmod_lem_187 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (aux_sym_4184 i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem submodule_lem_22 (v w : aux_sym_7019 p m) : (Submodule.span _ {v, w} : aux_sym_10453 p m).FG := Submodule.fg_span (Set.toFinite _)
theorem le_of_zmod_lem_59 (i : ℕ) (s : ZMod (p ^ (m + 1))) : aux_sym_4184 i a b s ≤ .span _ {aux_sym_253 a, aux_sym_253 b} := by
  have ha : aux_sym_253 a ∈ (.span _ {aux_sym_253 a, aux_sym_253 b} : aux_sym_10453 p m) := Submodule.subset_span (by simp)
  have hb : aux_sym_253 b ∈ (.span _ {aux_sym_253 a, aux_sym_253 b} : aux_sym_10453 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem eq_of_zmod_lem_34 {g : aux_sym_2902 p m} (h₀ : aux_sym_1256.aux_sym_53 g 0 = aux_sym_253 a) (h₁ : aux_sym_1256.aux_sym_53 g 1 = aux_sym_253 b) (s : ZMod (p ^ (m + 1))) :
    submoduleZmodDef g s = aux_sym_4184 0 a b s := by
  rw [submoduleZmodDef, aux_sym_4184, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem eq_of_prime_lem_137 [Fact p.Prime] : hyp 1 a ⊔ .span _ {aux_sym_253 a, aux_sym_253 b} = (⊤ : aux_sym_10453 p m) :=
  top_le_iff.1 ((aux_lem_18701 (1 : aux_sym_2902 p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [aux_lem_32901])) _))
theorem aux_eq_lem_715 [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {aux_sym_253 a, aux_sym_253 b} = (aux_sym_251 (aux_sym_253 b) : aux_sym_10453 p m) := by
  have le : (aux_sym_251 (aux_sym_253 b) : aux_sym_10453 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← aux_lem_32901 a, (aux_lem_18701 (1 : aux_sym_2902 p m) a).inf_eq_bot, sup_bot_eq]

theorem eq_of_zmod_lem_318 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    aux_sym_192 (aux_sym_7439 b u) (aux_sym_4184 i a b s) = aux_sym_4184 i a b (s * u.1) := by
  rw [aux_sym_4184, aux_sym_4184, aux_sym_192, Submodule.map_sup, ← aux_sym_192, ← aux_sym_192, aux_eq_lem_11027, aux_eq_lem_11027, map_nsmul, map_nsmul, map_add, map_smul, aux_eq_lem_759,
    aux_eq_lem_13348 u h, eq_of_zmod_lem_176 u.isUnit, smul_smul]

def auxDef_10022 (p m a b : ℕ) : aux_sym_2902 p m := aux_sym_6009 a (aux_sym_253 b) * aux_sym_7439 b (-1)
theorem aux_eq_lem_5985 (h : a ≠ b) : (auxDef_10022 p m a b).1 (aux_sym_253 a) = aux_sym_253 a + aux_sym_253 b := by
  rw [auxDef_10022, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_13348 _ h, aux_eq_lem_10008, Finsupp.erase_single_ne h]
theorem aux_eq_lem_1162 (h : a ≠ b) : (auxDef_10022 p m a b).1 (aux_sym_253 b) = -aux_sym_253 b := by
  rw [auxDef_10022, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_759, map_smul, aux_eq_lem_6405 _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem aux_eq_lem_15477 (h : a ≠ b) : aux_sym_192 (auxDef_10022 p m a b) (aux_sym_4184 0 a b 1) = aux_sym_4184 0 a b 0 := by
  rw [aux_sym_4184, aux_sym_4184, aux_sym_192, Submodule.map_sup, ← aux_sym_192, ← aux_sym_192, aux_eq_lem_11027, aux_eq_lem_11027, map_nsmul, map_nsmul, map_add, map_smul, aux_eq_lem_5985 h,
    aux_eq_lem_1162 h, smul_neg (p ^ (0 + 1)), aux_eq_lem_12224, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem aux_lem_2344 (h : a ≠ b) : AuxNs1569 (auxDef_10022 p m a b) (aux_sym_4640 a b) (aux_sym_4640 a b) := by
  refine (aux_lem_25150 ?_).mul (aux_lem_10357 _ b _)
  rw [Finsupp.erase_single_ne h, finset_eq_lem_101 h a, ite_eq_left (by simp), aux_eq_lem_7465 h]
  exact Submodule.subset_span (by simp)

end aux_sym_4249.AuxNs4096.AuxNs6353
