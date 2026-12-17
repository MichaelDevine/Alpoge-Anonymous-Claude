module

public import Proofs.Measure.MeasureSubmoduleLinearMap8
public import Proofs.Submodule.SubmoduleLinearMapZmod

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.SubmoduleLinearMapNs7
open aux_sym_4249.aux_sym_1256

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem aux_eq_lem_13667 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem aux_eq_lem_13236 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : aux_sym_10453 p m} {a : ℕ}

theorem zmod_le_of_ideal_lem {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have aux_sym_1139 : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ aux_sym_1139, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem aux_le_lem_9435 {v : aux_sym_7019 p m} (h : N ≤ aux_sym_251 v) : ∃ j ≤ m + 1, N = aux_decl_292 v j := by
  obtain ⟨i, hi, e⟩ := zmod_le_of_ideal_lem (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, aux_decl_292,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem aux_le_lem_8723 (v : aux_sym_7019 p m) (j : ℕ) : aux_decl_292 v j ≤ aux_sym_251 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem aux_lem_6106 {g : aux_sym_2902 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j) :=
  (aux_lem_18701 g l).disjoint.symm.mono h (aux_le_lem_8723 _ j)

theorem aux_le_lem_1322 (g : aux_sym_2902 p m) {l l' : ℕ} (h : l' ≠ l) : aux_sym_251 (aux_sym_1256.aux_sym_53 g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem aux_lem_27577 (a : ℕ) : IsCompl (aux_sym_251 (aux_sym_253 a) : aux_sym_10453 p m) (hyp 1 a) := aux_lem_18701 1 a

theorem aux_eq_lem_14119 (B : aux_sym_10453 p m) (a : ℕ) : B.map (aux_sym_3763 a) = (B ⊔ aux_sym_251 (aux_sym_253 a)) ⊓ hyp 1 a := by
  have h_step_8613 : ∀ v : aux_sym_7019 p m, aux_sym_3763 a v = v - v a • aux_sym_253 a := fun v => by simp [aux_sym_3763]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • aux_sym_253 a ∈ (aux_sym_251 (aux_sym_253 a) : aux_sym_10453 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, aux_iff_lem_1533]
  constructor
  · rintro ⟨v, aux_sym_6589, rfl⟩
    rw [h_step_8613]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left aux_sym_6589) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, aux_sym_6589, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, aux_sym_6589, by rw [h_step_8613, hr, neg_smul, sub_eq_add_neg]⟩

theorem finsupp_lem_19 (h : N ≤ hyp 1 a) (h' : N' ≤ aux_sym_251 (aux_sym_253 a)) (c : ℤ) : AuxNs5223 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v aux_sym_6589 => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact aux_iff_lem_1533.1 (h aux_sym_6589)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem aux_lem_14172 {l : ℕ} (h : l ≠ a) : AuxNs6004 1 a (aux_sym_251 (aux_sym_253 l) : aux_sym_10453 p m) ∧ AuxNs6004 1 a (hyp 1 l : aux_sym_10453 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, aux_le_lem_1322 1 h⟩, .inr ⟨aux_lem_33376 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end aux_sym_4249.AuxNs4096.SubmoduleLinearMapNs7
