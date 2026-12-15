module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62
public import Proofs.MatrixLinear.MatrixLinearNs1650Low

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearLatticeNs
open PlacedTensorLiouville.MatrixLinearNs370

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem matrix_linear_le_lem_2066 : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem ideal_prime_zmod_exists_lem : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : CoreArithmeticNs3798 p m} {a : ℕ}

theorem surj_zmod_exists_of_ideal_lem {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have combinatorics_graph_eq_lem_462 : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ combinatorics_graph_eq_lem_462, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem matrix_linear_exists_lem_1360 {v : IsSubmoduleIffPred42 p m} (h : N ≤ coreArithmeticDef_62 v) : ∃ j ≤ m + 1, N = mvpolyPolyDef_42 v j := by
  obtain ⟨i, hi, e⟩ := surj_zmod_exists_of_ideal_lem (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, mvpolyPolyDef_42,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem submodule_disjoint_le_lem_2 (v : IsSubmoduleIffPred42 p m) (j : ℕ) : mvpolyPolyDef_42 v j ≤ coreArithmeticDef_62 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_zmod_eq_lem {g : MatrixLinearNs806 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j) :=
  (matrix_linear_eq_lem_7954 g l).disjoint.symm.mono h (submodule_disjoint_le_lem_2 _ j)

theorem submodule_ne_lem (g : MatrixLinearNs806 p m) {l l' : ℕ} (h : l' ≠ l) : coreArithmeticDef_62 (MatrixLinearNs370.matrix_linear_exists_lem g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem matrix_linear_eq_lem_11624 (a : ℕ) : IsCompl (coreArithmeticDef_62 (convexMeasureDef_40 a) : CoreArithmeticNs3798 p m) (hyp 1 a) := matrix_linear_eq_lem_7954 1 a

theorem matrix_linear_eq_lem_11944 (B : CoreArithmeticNs3798 p m) (a : ℕ) : B.map (matrix_linear_iff_of_submodule_lem_24 a) = (B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a := by
  have h_step_hyp_9790 : ∀ v : IsSubmoduleIffPred42 p m, matrix_linear_iff_of_submodule_lem_24 a v = v - v a • convexMeasureDef_40 a := fun v => by simp [matrix_linear_iff_of_submodule_lem_24]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • convexMeasureDef_40 a ∈ (coreArithmeticDef_62 (convexMeasureDef_40 a) : CoreArithmeticNs3798 p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, zmod_iff_lem_72]
  constructor
  · rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [h_step_hyp_9790]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left core_arithmetic_eq_lem_15176) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, core_arithmetic_eq_lem_15176, by rw [h_step_hyp_9790, hr, neg_smul, sub_eq_add_neg]⟩

theorem supp_eq_lem_22 (h : N ≤ hyp 1 a) (h' : N' ≤ coreArithmeticDef_62 (convexMeasureDef_40 a)) (c : ℤ) : WittSubspaceNs908 (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v core_arithmetic_eq_lem_15176 => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact zmod_iff_lem_72.1 (h core_arithmetic_eq_lem_15176)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem submodule_eq_lem_204 {l : ℕ} (h : l ≠ a) : MatrixLinearNs2552 1 a (coreArithmeticDef_62 (convexMeasureDef_40 l) : CoreArithmeticNs3798 p m) ∧ MatrixLinearNs2552 1 a (hyp 1 l : CoreArithmeticNs3798 p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, submodule_ne_lem 1 h⟩, .inr ⟨submodule_eq_lem_464 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearLatticeNs
