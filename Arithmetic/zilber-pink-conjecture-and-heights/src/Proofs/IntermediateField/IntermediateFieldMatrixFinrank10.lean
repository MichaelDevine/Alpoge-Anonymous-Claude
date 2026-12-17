import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
import Proofs.Matrix.MatrixRingHomPrime3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
theorem aux_lem_32995 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) : auxDef_1883 := by
  intro S fib _ aux_sym_7314 _ fb red aux_sym_847 aux_sym_2177 aux_sym_2442 aux_sym_5073 aux_sym_7940 hgt aux_sym_4255 aux_sym_6495 D aux_sym_10991 aux_sym_947 g ζ z
  obtain ⟨c1, -, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D _ g aux_sym_10991
  obtain ⟨aux_sym_4544, -, h5⟩ := aux_sym_847 D _ g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_10106⟩ := aux_sym_2177 D _ g aux_sym_10991
  obtain ⟨c2, h2⟩ := hgt D g aux_sym_10991 (aux_sym_2442 D aux_sym_10991 aux_sym_947)
  obtain ⟨aux_sym_10146, m, h3⟩ := aux_sym_4255 g.toAuxStruct242
  have aux_sym_8265 := g.aux_sym_7617.2.2.2
  have := aux_sym_8265.fin.2.1
  choose n aux_sym_8874 c aux_sym_10091 r aux_sym_10007 h0 using fun a : AuxNs6498.DerivationMatrixDetStruct (S.C D) g.s g.K₁ g.N₀ => aux_sym_4729.AuxNs5718.aux_sym_1440 (fib g.toAuxStruct242 a z)
  choose aux_sym_10046 h_step_30896 h4 using fun n => (aux_sym_6495 n).ex
  obtain ⟨c₀, hc⟩ := aux_sym_4729.AuxNs5718.aux_mem_lem_456 (S := (aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 ζ)))) aux_sym_8265.fin.1 (fun a => ((c a + c2 + 2) * (aux_sym_10146 + 1) + 1) * aux_sym_10046 (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + aux_sym_4544 + aux_sym_6327).factorial + 0) + 1 + aux_sym_10146 * c a) fun _ m => aux_sym_4729.AuxNs5718.aux_lem_27917 (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de aux_sym_3823 => ?_⟩
  obtain ⟨a, aux_sym_9440, x, F, o⟩ := aux_sym_8265.gen y i.1
  replace hc := hc ⟨a, aux_sym_9440, rfl⟩
  obtain ⟨k', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, aux_sym_1247⟩ := h2 a aux_sym_9440 x y F k η U t B o i ho ge de aux_sym_3823
  obtain ⟨q, aux_sym_1323, aux_sym_1492, Λ, -, q0, aux_sym_4257⟩ := aux_sym_5073 D g.toAuxStruct242 F y (aux_sym_1498.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, aux_sym_9587⟩ := g.hH.1.aux_le_lem_2507
  have γ := (aux_sym_9587 _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have aux_sym_5940 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, aux_sym_9222⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have aux_sym_8421 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast aux_sym_5404 : _ ≤ (c a : ℝ) * _).trans (aux_le_lem_5784 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_step_17152, h_step_50428, h_step_38829, h_step_254, q', aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q aux_sym_1323 aux_sym_6691 (aux_lem_30084 t1 aux_sym_8421 (by omega))
    (fun l i j => aux_sym_7169.le (l1 l i j) (aux_lem_30084 t1 le_rfl (by omega))) (fun σ u z v => (aux_sym_1247 _).1 (aux_sym_7940 D g aux_sym_10991 a aux_sym_9440 x y F U t σ o ge
      (aux_sym_10007 a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (aux_sym_9087 (some i)).1) z ((aux_sym_1247 z).2 v))) aux_sym_1492 fun z => by
      rw [← aux_sym_1247, ← aux_sym_4257]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.aux_lem_22736 aux_sym_1323).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (aux_sym_10146 + (c a + 1)) := (by exact_mod_cast h_step_38829 : _ ≤ (aux_sym_10146 : ℝ) * _).trans (aux_le_lem_5784 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ aux_sym_7169 (T ^ ((c a + c2 + 2) * (aux_sym_10146 + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_step_17152 (aux_sym_9087 i).1, aux_sym_7169.le (aux_sym_9087 i).2 (aux_lem_30084 t1 (aux_le_lem_5784 t1 (by linarith) aux_sym_9222) (by nlinarith))⟩, fun i => ⟨(h_step_254 i).1, aux_sym_7169.le (h_step_254 i).2
      (aux_lem_30084 t1 (aux_sym_544 (by positivity) (aux_sym_287 t1 (aux_lem_30084 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ aux_sym_10146.le_succ))⟩⟩
  obtain ⟨r₀, aux_sym_1319, aux_sym_6612, r1, r2, aux_sym_1252⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_step_50428 (aux_lem_30084 t1 aux_sym_8421 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have aux_sym_1305 := (c1 + aux_sym_4544 + aux_sym_6327).factorial_pos
  refine ⟨r₀ * _, _, aux_sym_1319, mul_pos aux_sym_6612 aux_sym_1305, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (aux_sym_8407.trans h_step_17152)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_step_38829).trans ((Nat.mul_le_mul_left _ aux_sym_5404).trans
      (mul_assoc aux_sym_10146 _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact aux_lem_30084 t1 (aux_sym_287 t1 (aux_lem_30084 t1 (r1.trans (aux_sym_544 (by positivity) (aux_sym_287 t1 (aux_lem_30084 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (aux_lem_30084 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (aux_le_lem_5784 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl aux_sym_10535 fx
  have l : c1 + aux_sym_4544 + aux_sym_6327 < p := not_le.1 fun u => aux_sym_10535 ((aux_decl_168.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := aux_sym_1252 p e.v fun u => aux_sym_10535 (u.mul_right _)
  have aux_sym_4629 := aux_sym_10106 p e rfl (by omega) 1
  simp only [pow_one] at aux_sym_4629
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have aux_sym_9404 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.aux_sym_3482 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (aux_eq_lem_1523 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((aux_sym_4629 P).2 P' u).1 P Q' v).1 aux_lem_10780, ((aux_sym_4629 P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) aux_sym_9440 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (aux_sym_10007 a (A.comap x) fun i => aux_sym_9404 (.inl (some i))) (aux_lem_9216 (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => aux_sym_9404 (.inr i))) aux_sym_9620)
    aux_sym_4065).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.aux_lem_22736 (aux_sym_2467 aux_sym_9620)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((aux_sym_1247 w).trans (aux_sym_3922 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.aux_lem_22736 (aux_sym_2467 aux_sym_9620)).1).eq_iff
end aux_sym_6671.aux_sym_5162.aux_sym_9049
