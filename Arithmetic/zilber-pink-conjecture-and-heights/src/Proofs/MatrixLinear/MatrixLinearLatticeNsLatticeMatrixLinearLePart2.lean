module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearLatticeNs
open PlacedTensorLiouville.MatrixLinearNs370

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem matrix_linear_le_lem_2066 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem ideal_prime_zmod_exists_lem : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : CoreArithmeticNs3798 p m} {a : ℕ}

theorem surj_zmod_exists_of_ideal_lem {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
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

theorem matrix_linear_exists_lem_1360 {v : IsSubmoduleIffPred42 p m} (h : N ≤ coreArithmeticDef_62 v) : ∃ j ≤ m + 1, N = mvpolyPolyDef_42 v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (IsSubmoduleIffPred42 p m) v
  obtain ⟨i, hi, e⟩ := surj_zmod_exists_of_ideal_lem (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, mvpolyPolyDef_42,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem submodule_disjoint_le_lem_2 (v : IsSubmoduleIffPred42 p m) (j : ℕ) : mvpolyPolyDef_42 v j ≤ coreArithmeticDef_62 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem disjoint_zmod_eq_lem {g : MatrixLinearNs806 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j) :=
  (matrix_linear_eq_lem_7954 g l).symm.disjoint.mono h (submodule_disjoint_le_lem_2 _ j)

theorem submodule_ne_lem (g : MatrixLinearNs806 p m) {l l' : ℕ} (h : l' ≠ l) : coreArithmeticDef_62 (MatrixLinearNs370.matrix_linear_exists_lem g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem matrix_linear_eq_lem_11624 (a : ℕ) : IsCompl (coreArithmeticDef_62 (convexMeasureDef_40 a) : CoreArithmeticNs3798 p m) (hyp 1 a) := matrix_linear_eq_lem_7954 1 a

theorem matrix_linear_eq_lem_11944 (B : CoreArithmeticNs3798 p m) (a : ℕ) : B.map (matrix_linear_iff_of_submodule_lem_24 a) = (B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a := by
  have hp (v : IsSubmoduleIffPred42 p m) : matrix_linear_iff_of_submodule_lem_24 a v = v - v a • convexMeasureDef_40 a := by simp [matrix_linear_iff_of_submodule_lem_24]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, zmod_iff_lem_72, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem supp_eq_lem_22 (h : N ≤ hyp 1 a) (h' : N' ≤ coreArithmeticDef_62 (convexMeasureDef_40 a)) (c : ℤ) :
    WittSubspaceNs908 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v core_arithmetic_eq_lem_15176 => ?_) fun v core_arithmetic_eq_lem_15176 => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left core_arithmetic_eq_lem_15176, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right core_arithmetic_eq_lem_15176,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' core_arithmetic_eq_lem_15176)⟩

theorem submodule_eq_lem_204 {l : ℕ} (h : l ≠ a) :
    MatrixLinearNs2552 1 a (coreArithmeticDef_62 (convexMeasureDef_40 l) : CoreArithmeticNs3798 p m) ∧ MatrixLinearNs2552 1 a (hyp 1 l : CoreArithmeticNs3798 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, submodule_ne_lem 1 h⟩,
    .inr ⟨submodule_eq_lem_464 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearLatticeNs
