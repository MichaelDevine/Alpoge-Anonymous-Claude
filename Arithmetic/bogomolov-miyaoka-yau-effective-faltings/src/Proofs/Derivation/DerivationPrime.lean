module
public import Proofs.Derivation.DerivationPolyRingHomDefs
public import Proofs.Derivation.DerivationMvpolyMatrixEq43

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.AuxNs5611
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p] (M : AuxNs5611 p k K A) (d : Derivation k K K)

theorem aux_lem_18308 (φ : M.Lift) :
    AuxNs5080 p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.aux_decl_293 u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have aux_sym_4142 : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have aux_sym_5406 : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.aux_eq_lem_7174, map_add, eq_of_derivation_lem_750]
    ring
  · rw [φ.aux_eq_lem_5049, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      aux_sym_4142, aux_sym_4142, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← aux_sym_5406 (M.red u), ← aux_sym_5406 (M.red v)]
    ring
  · rw [φ.alg_hom_eq_lem_136, M.aux_sym_6228, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem aux_lem_28527 (hd : d M.aux_sym_363 = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.aux_decl_293 u) =
      d (M.red u) ^ p * (M.aux_sym_363 ^ (p - 1) + d (φ.aux_decl_293 M.coord)) := by
  have h := M.aux_eq_lem_5561 hd (M.aux_lem_18308 d φ) u
  simp only [AuxNs5611.aux_sym_363] at hd ⊢
  rw [h, hd, mul_one]

end aux_sym_5167.aux_sym_3096.AuxNs5611
