import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.NumberField.NumberFieldMvpolyFinrankEq4
import Proofs.MvPolynomial.MvpolyMatrixDet66
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module aux_sym_4033 aux_sym_7646.E.aux_sym_9345
namespace aux_sym_7646.B
open AuxNs2739 in
theorem aux_lem_18074 : AlgHomStruct → numberFieldFinrankSubmoduleDef_3 := by
  refine fun _ N d r => ⟨Fintype.card (aux_sym_5412 N d) * r + 1, fun K _ _ hr I => ?_⟩
  obtain ⟨m, l, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_1281 (I.toAddSubgroup.comap (aux_sym_68 (Subtype.val : aux_sym_5412 N d → _) (algebraMap (𝓞 K) K)))
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_6499 (c := Fintype.card (aux_sym_5412 N d) * r + 1) b (by rw [Fintype.card_fin, ← hr]; exact l.trans le_self_add)
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  refine ⟨1, fun i => aux_sym_68 Subtype.val (algebraMap (𝓞 K) K) (y i), one_pos, (Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ D1)),
    fun O _ => ?_⟩
  obtain ⟨ψ, h, k⟩ := aux_decl_367 O
  have e : ∀ v : aux_sym_5412 N d → 𝓞 K, map O.subtype (aux_sym_68 Subtype.val ψ v) = aux_sym_68 Subtype.val (algebraMap (𝓞 K) K) v := fun v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun β _ => (map_monomial _ _ _).trans (congrArg _ (h _)))
  refine ⟨fun i => aux_sym_68 Subtype.val ψ (y i), funext fun i => e _, fun f => ⟨fun q => ?_, fun q => ?_⟩⟩
  · induction q using Submodule.span_induction with
    | mem f q =>
      obtain ⟨i, rfl⟩ := q
      refine ⟨?_, aux_sym_7115 fun β => ψ (y i β)⟩
      rw [e]
      obtain z | ⟨j, z⟩ := y2 i
      · rw [z, map_zero]
        exact I.zero_mem
      · exact z ▸ aux_sym_8407 j
    | zero => exact ⟨map_zero (map O.subtype : aux_sym_123 N O →+* _) ▸ I.zero_mem, isHomogeneous_zero _ _ _⟩
    | add f g _ _ p q => exact ⟨map_add (map O.subtype) f g ▸ I.add_mem p.1 q.1, p.2.add q.2⟩
    | smul a f _ p =>
      rw [smul_eq_C_mul, map_mul]
      exact ⟨I.mul_mem_left _ p.1, p.2.C_mul a⟩
  choose s x u p using fun β : aux_sym_5412 N d => k (f.coeff β.1)
  choose t ht using fun β : aux_sym_5412 N d => Finset.dvd_prod_of_mem s (Finset.mem_univ β)
  have g : ψ (∏ β, s β) • f = aux_sym_68 Subtype.val ψ fun β => t β * x β := by
    rw [aux_decl_294 q.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_monomial, ht β, map_mul, map_mul, ← p, smul_eq_mul, mul_comm (ψ (s β)), mul_assoc]
  obtain ⟨a, ha⟩ := aux_sym_6691 (fun β => t β * x β) (by
    rw [AddSubgroup.mem_comap, ← e, ← g, smul_eq_C_mul, map_mul]
    exact I.mul_mem_left _ q.1)
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := ψ (∏ β, s β)) (by rw [map_prod]; exact IsUnit.prod_univ_iff.2 u)).1 ?_
  rw [g, ha, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨j, z⟩ := aux_sym_2778 i
  rw [map_zsmul, ← z]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
end aux_sym_7646.B
