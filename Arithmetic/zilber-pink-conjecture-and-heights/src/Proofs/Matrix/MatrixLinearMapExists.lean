import Proofs.Matrix.MatrixNormFinsetExists
import Proofs.Matrix.MatrixLinearMapComplexLe6

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs3427
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_4729 aux_sym_4729.K
open aux_sym_4729.aux_sym_3388 (aux_lem_30134 aux_lem_25768)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : AuxStruct54}
theorem aux_decl_516 (l1 : aux_sym_9078.AuxNs382) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (pt : aux_sym_2281.auxDef_2992) (on : aux_sym_2281.auxDef_3747) {k : ℕ} (l : k ≤ R) (s : aux_sym_6058 R) :
    ∃ (G : AuxStruct54) (ρ : aux_sym_3583 G.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 k ℚ) (π : _), linearMapSumDef_7 G ρ π ∧ aux_sym_2788 G (A 74 R) ∧ ∀ i, AuxNs4330 (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, aux_sym_8407, c1⟩ := AuxNs2056.aux_le_lem_5202 k
  obtain ⟨y, m, π, t⟩ := AuxNs2056.aux_exists_lem_213 l1 aux_sym_3490 pt on h
  have : aux_sym_2733 (aux_sym_10768 s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, aux_sym_9222, aux_sym_8421⟩ : ∃ T, aux_sym_6058 T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(aux_sym_10768 s).aux_sym_326 9, (aux_sym_10768 s).aux_sym_8675 9, aux_sym_5 (aux_sym_10768 s) _ 9, aux_sym_5 (aux_sym_10768 s) _ 9, aux_sym_5 (aux_sym_10768 s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := aux_sym_3388.AuxNs3427.aux_sym_4094 ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := aux_lem_25768 a aux_sym_8421
  replace aux_sym_8421 := (P.aux_le_lem_2368 65 T).trans aux_sym_8421
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, aux_sym_10142 o⟩, AuxNs2056.aux_sym_74 ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (aux_eq_lem_12938 o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans aux_sym_8421, ⟨n1.trans (t1.trans aux_sym_8421), fun i j l => c ((c1 i j l).trans (t2.trans aux_sym_8421))⟩, a⟩, fun i p q =>
      (congrArg (aux_sym_1701 Z) (congrFun₂ (AuxNs2056.aux_eq_lem_14652 i) p q)).mpr (AuxNs924.aux_lem_17504 (c ((aux_sym_8407 i p q).trans (aux_sym_9222.trans aux_sym_8421))) (P.aux_sym_105 (t0.trans aux_sym_8421)))⟩
end AuxNs5875.AuxNs3427
