module

public import Proofs.Measure.MeasureSubmoduleLinearMap17
public import Proofs.Submodule.SubmoduleZmodPrime5

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.SubmoduleLinearMapNs7
open aux_sym_4249.aux_sym_1256

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem aux_eq_lem_13667 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem aux_eq_lem_13236 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : aux_sym_10453 p m} {a : ℕ}

theorem zmod_le_of_ideal_lem {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
    ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  let f := Int.castRingHom (ZMod (p ^ n))
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (I.comap f)
  have h0 : f ((p : ℤ) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hmem : (p : ℤ) ^ n ∈ I.comap f := Ideal.mem_comap.2 (by rw [h0]; exact I.zero_mem)
  rw [hd, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hmem)
  refine ⟨i, hi, ?_⟩
  rw [← Ideal.map_comap_of_surjective f ZMod.intCast_surjective I, hd, Ideal.submodule_span_eq,
    Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs d), e, Ideal.map_span,
    Set.image_singleton]
  simp [f]

theorem aux_le_lem_9435 {v : aux_sym_7019 p m} (h : N ≤ aux_sym_251 v) : ∃ j ≤ m + 1, N = aux_decl_292 v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (aux_sym_7019 p m) v
  obtain ⟨i, hi, e⟩ := zmod_le_of_ideal_lem (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, aux_decl_292,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem aux_le_lem_8723 (v : aux_sym_7019 p m) (j : ℕ) : aux_decl_292 v j ≤ aux_sym_251 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem aux_lem_6106 {g : aux_sym_2902 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) j) :=
  (aux_lem_18701 g l).symm.disjoint.mono h (aux_le_lem_8723 _ j)

theorem aux_le_lem_1322 (g : aux_sym_2902 p m) {l l' : ℕ} (h : l' ≠ l) : aux_sym_251 (aux_sym_1256.aux_sym_53 g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem aux_lem_27577 (a : ℕ) : IsCompl (aux_sym_251 (aux_sym_253 a) : aux_sym_10453 p m) (hyp 1 a) := aux_lem_18701 1 a

theorem aux_eq_lem_14119 (B : aux_sym_10453 p m) (a : ℕ) : B.map (aux_sym_3763 a) = (B ⊔ aux_sym_251 (aux_sym_253 a)) ⊓ hyp 1 a := by
  have hp (v : aux_sym_7019 p m) : aux_sym_3763 a v = v - v a • aux_sym_253 a := by simp [aux_sym_3763]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, aux_iff_lem_1533, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem finsupp_lem_19 (h : N ≤ hyp 1 a) (h' : N' ≤ aux_sym_251 (aux_sym_253 a)) (c : ℤ) :
    AuxNs5223 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v aux_sym_6589 => ?_) fun v aux_sym_6589 => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left aux_sym_6589, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ aux_iff_lem_1533.1 (h aux_sym_6589)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right aux_sym_6589,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' aux_sym_6589)⟩

theorem aux_lem_14172 {l : ℕ} (h : l ≠ a) :
    AuxNs6004 1 a (aux_sym_251 (aux_sym_253 l) : aux_sym_10453 p m) ∧ AuxNs6004 1 a (hyp 1 l : aux_sym_10453 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, aux_le_lem_1322 1 h⟩,
    .inr ⟨aux_lem_33376 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end aux_sym_4249.AuxNs4096.SubmoduleLinearMapNs7
