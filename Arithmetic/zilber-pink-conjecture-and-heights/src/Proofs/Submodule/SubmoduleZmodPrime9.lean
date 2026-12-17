module

public import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs6353
open aux_sym_4249.aux_sym_1256
variable {p m a b : ℕ}

def aux_sym_4640 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem finset_eq_lem_101 (h : a ≠ b) (l : ℕ) : aux_sym_4640 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [aux_sym_4640, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega
theorem aux_eq_lem_7465 (h : a ≠ b) : finsuppDef_46 p m (aux_sym_4640 a b) 1 = .span _ {aux_sym_253 a, aux_sym_253 b} := by
  rw [finsuppDef_46, Finsupp.supported_eq_span_single, show {l | aux_sym_4640 a b l = 1} = {a, b} from
    Set.ext fun l => by simp [finset_eq_lem_101 h, or_iff_not_imp_left], Set.image_pair]

theorem aux_eq_lem_12224 (v : aux_sym_7019 p m) : aux_sym_251 (-v) = aux_sym_251 v := by
  rw [aux_sym_251, ← Set.neg_singleton, Submodule.span_neg]
theorem of_zmod_lem_187 (i : ℕ) (s : ZMod (p ^ (m + 1))) : (aux_sym_4184 i a b s).FG := by
  exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem submodule_lem_22 (v w : aux_sym_7019 p m) : (Submodule.span _ {v, w} : aux_sym_10453 p m).FG := by
  exact Submodule.fg_span (Set.toFinite _)
theorem le_of_zmod_lem_59 (i : ℕ) (s : ZMod (p ^ (m + 1))) : aux_sym_4184 i a b s ≤ .span _ {aux_sym_253 a, aux_sym_253 b} := by
  have ha : aux_sym_253 a ∈ (.span _ {aux_sym_253 a, aux_sym_253 b} : aux_sym_10453 p m) := Submodule.subset_span (by simp)
  have hb : aux_sym_253 b ∈ (.span _ {aux_sym_253 a, aux_sym_253 b} : aux_sym_10453 p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (nsmul_mem hb _))
theorem eq_of_zmod_lem_34 {g : aux_sym_2902 p m} (h₀ : aux_sym_1256.aux_sym_53 g 0 = aux_sym_253 a) (h₁ : aux_sym_1256.aux_sym_53 g 1 = aux_sym_253 b)
    (s : ZMod (p ^ (m + 1))) :
    submoduleZmodDef g s = aux_sym_4184 0 a b s := by
  simp [submoduleZmodDef, aux_sym_4184, h₀, h₁, Submodule.span_insert]

theorem eq_of_prime_lem_137 [Fact p.Prime] : hyp 1 a ⊔ .span _ {aux_sym_253 a, aux_sym_253 b} = (⊤ : aux_sym_10453 p m) := by
  refine top_unique ((aux_lem_18701 (1 : aux_sym_2902 p m) a).symm.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
  exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
theorem aux_eq_lem_715 [Fact p.Prime] (h : a ≠ b) :
    hyp 1 a ⊓ .span _ {aux_sym_253 a, aux_sym_253 b} = (aux_sym_251 (aux_sym_253 b) : aux_sym_10453 p m) := by
  rw [Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _
      ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_iff_lem_1533.2 (Finsupp.single_eq_of_ne h))),
    show Submodule.span _ {aux_sym_253 a} ⊓ hyp 1 a = ⊥ from (aux_lem_18701 (1 : aux_sym_2902 p m) a).inf_eq_bot,
    sup_bot_eq]

private theorem aux_eq_lem_2376 (g : aux_sym_2902 p m) (N N' : aux_sym_10453 p m) : aux_sym_192 g (N ⊔ N') = aux_sym_192 g N ⊔ aux_sym_192 g N' :=
  Submodule.map_sup _ _ _

theorem eq_of_zmod_lem_318 (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    aux_sym_192 (aux_sym_7439 b u) (aux_sym_4184 i a b s) = aux_sym_4184 i a b (s * u.1) := by
  rw [aux_sym_4184, aux_sym_4184, aux_eq_lem_2376, aux_eq_lem_11027, aux_eq_lem_11027, map_nsmul, map_nsmul, map_add, map_smul, aux_eq_lem_13348 u h,
    aux_eq_lem_759, smul_smul, smul_comm (p ^ (i + 1)) u.1]
  exact congrArg (_ ⊔ ·) (Submodule.span_singleton_smul_eq u.isUnit _)

def auxDef_10022 (p m a b : ℕ) : aux_sym_2902 p m := aux_sym_6009 a (aux_sym_253 b) * aux_sym_7439 b (-1)
theorem aux_eq_lem_5985 (h : a ≠ b) : (auxDef_10022 p m a b).1 (aux_sym_253 a) = aux_sym_253 a + aux_sym_253 b := by
  rw [auxDef_10022, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_13348 _ h, aux_eq_lem_10008, Finsupp.erase_single_ne h]
theorem aux_eq_lem_1162 (h : a ≠ b) : (auxDef_10022 p m a b).1 (aux_sym_253 b) = -aux_sym_253 b := by
  rw [auxDef_10022, aux_sym_2902.aux_eq_lem_179, aux_eq_lem_759, Units.val_neg, Units.val_one, neg_one_smul, map_neg,
    aux_eq_lem_6405 _ h.symm]
theorem aux_eq_lem_15477 (h : a ≠ b) : aux_sym_192 (auxDef_10022 p m a b) (aux_sym_4184 0 a b 1) = aux_sym_4184 0 a b 0 := by
  rw [aux_sym_4184, aux_sym_4184, aux_eq_lem_2376, aux_eq_lem_11027, aux_eq_lem_11027, map_nsmul, map_nsmul, map_add, map_smul, aux_eq_lem_5985 h, aux_eq_lem_1162 h,
  one_smul, add_neg_cancel_right, zero_smul, add_zero, smul_neg, aux_eq_lem_12224]
theorem aux_lem_2344 (h : a ≠ b) : AuxNs1569 (auxDef_10022 p m a b) (aux_sym_4640 a b) (aux_sym_4640 a b) := by
  refine (aux_lem_25150 ?_).mul (aux_lem_10357 _ b _)
  rw [Finsupp.erase_single_ne h, show aux_sym_4640 a b a = 1 by simp [finset_eq_lem_101 h], aux_eq_lem_7465 h]
  exact Submodule.subset_span (by simp)

end aux_sym_4249.AuxNs4096.AuxNs6353
