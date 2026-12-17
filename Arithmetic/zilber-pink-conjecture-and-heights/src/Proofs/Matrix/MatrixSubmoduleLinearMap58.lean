import Proofs.Matrix.MatrixFinrankSubmoduleMem7
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 aux_sym_6671.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
omit [Fact p.Prime] in
theorem aux_lem_5127 (aux_sym_9570 : auxDef_2518) (aux_sym_499 : polyFinrankDef_3) (aux_sym_6088 : auxDef_12477) (aux_sym_4138 : subringDef_7) : finrankCoprimeDef := fun D C g aux_sym_10991 => by
  obtain ⟨c2, -, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 h_step_17050 aux_sym_7167 ⟨d, cd, α, hk, e1, e2, aux_sym_7858⟩ aux_sym_5923 => ?_⟩
  obtain ⟨h_step_33612, aux_sym_8977⟩ := aux_sym_9570 p e eg (by omega)
  have aux_sym_838 : 3 < p := by omega
  have aux_sym_5491 := a1.2.1.2
  have aux_sym_7014 := K.aux_eq_lem_4967 aux_sym_838 aux_sym_5491
  have aux_sym_619 := K.aux_eq_lem_16587 aux_sym_838 aux_sym_5491
  have aux_sym_2016 : ∀ g ∈ e.aux_sym_6952, ∀ q, AuxNs2435 D.L (aux_sym_1686 q (aux_sym_4629 aux_sym_7014 aux_sym_619 g)) := fun g m q => by
    rw [show aux_sym_4629 aux_sym_7014 aux_sym_619 g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (h_step_33612 g m q).aux_sym_4629 (aux_lem_21868 (aux_sym_8977 _ aux_sym_5491).1 q).2 (by rw [← map_mul, aux_sym_7014, map_one])
  have f1 : aux_sym_4055 p α⁻¹ * Z.a = Z.a * η := (congrArg (aux_sym_4055 p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.aux_eq_lem_12667 hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * AuxNs6498.aux_decl_38 α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← aux_eq_lem_8533, ← K.aux_eq_lem_8832 hk, aux_eq_lem_12289, ← Matrix.mul_assoc]
    exact congrArg (fun E : AuxStruct153 e => E * AuxNs6498.aux_decl_38 α⁻¹) aux_sym_7858
  have aux_sym_2616 : AuxNs6498.aux_sym_79 α⁻¹ Z.y = Z.y := (congrArg (AuxNs6498.aux_sym_79 α⁻¹) e1).trans (by rw [← aux_lem_12298, K.aux_eq_lem_14076 hk, aux_lem_7875]; rfl)
  have hδ := K.aux_lem_33225 hk
  generalize α⁻¹ = δ at f1 f2 aux_sym_2616 hδ
  have aux_sym_9157 : aux_sym_4055 p δ = aux_sym_4629 aux_sym_7014 aux_sym_619 η := aux_eq_lem_5981 aux_sym_7014 f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, aux_sym_8806⟩ := aux_sym_6088 D _ hy d δ ℚ_[q.1.1] hδ aux_sym_2616 (aux_sym_9157 ▸ aux_sym_2016 η h_step_17050 q : AuxNs2435 D.L (aux_sym_1686 q (aux_sym_4055 p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → aux_sym_1686 q (η ^ m) *ᵥ aux_sym_1686 q Z.a⁻¹ *ᵥ aux_decl_230 _ a = aux_sym_1686 q Z.a⁻¹ *ᵥ aux_decl_230 _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * aux_sym_4055 p (δ ^ m) by
        rw [aux_eq_lem_15127, aux_sym_9157, ← map_pow, show aux_sym_4629 aux_sym_7014 aux_sym_619 _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_619, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show aux_sym_1686 q (aux_sym_4055 p (δ ^ m)) *ᵥ aux_decl_230 _ a = _ from aux_eq_lem_10834 _ a, k]
    have u := aux_lem_21868 (aux_sym_8977 _ (K.aux_eq_lem_11680 aux_sym_838 aux_sym_5491).2).1 q
    have := aux_sym_5923 m m0 _ _ (t a k) (t b k')
    rw [← aux_sym_10576.aux_sym_1028 u.2, ← mulVec_zero (aux_sym_1686 q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, aux_eq_lem_9353, aux_eq_lem_10834, ← aux_eq_zero_lem_2135] at this
    exact aux_eq_lem_5779 this
  have aux_sym_3991 := aux_sym_8806 1 one_pos
  rw [pow_one] at aux_sym_3991
  have i0 : AuxNs742 D 𝔱 δ := ⟨hδ.2.1, (aux_lem_25016 hδ).2.1, fun a m => (aux_sym_3991.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (aux_sym_3991.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (auxDef_11078 ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : aux_sym_5046 D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => linear_map_mem_lem_3 aux_sym_3991.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (aux_sym_1686 q (aux_sym_4055 p (δ - 1))).rank ≤ (aux_sym_1686 q (η - 1)).rank := by
      rw [aux_eq_lem_6723, aux_eq_lem_7028, aux_sym_9157, eq_of_ring_hom_lem_323, show aux_sym_4629 aux_sym_7014 aux_sym_619 _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrank_le_lem_23 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact aux_iff_lem_1801.2 fun q' => (aux_sym_499 D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((aux_sym_8806 m m0).1 a).1) _ _ (aux_sym_2016 g m q')
      (Commute.map (aux_sym_9157 ▸ Commute.map k (aux_sym_4629 aux_sym_7014 aux_sym_619) : Commute _ (aux_sym_4055 p δ)) (aux_sym_1686 q')) a m'
  · have σ := e.hH.1
    obtain ⟨h_step_10721, h_step_5136, h_step_24695⟩ := aux_lem_26682 σ t1.1
    have aux_sym_4826 : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := aux_sym_5566.aux_eq_lem_6182 t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * AuxNs6498.aux_decl_38 (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, aux_eq_lem_8533, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            h_step_5136, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, aux_eq_lem_12289,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ auxDef_11078 ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.aux_lem_245 a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (linear_map_mem_lem_3 (aux_sym_8806 m m0).2 y)
        have h3 : AuxNs6498.aux_decl_38 (δ ^ m) *ᵥ a - a = 0 := by
          have := mem_of_submodule_lem_9 (W := ⊥) (AuxNs6498.aux_decl_38 (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, aux_eq_lem_10834, ((aux_sym_8806 m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (AuxNs6498.aux_decl_38 (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have aux_sym_10106 := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : aux_sym_5046 D.n ℂ) = AuxNs6498.aux_decl_38 (δ ^ m) - AuxNs6498.aux_decl_38 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, aux_eq_lem_8533,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, h_step_24695, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at aux_sym_10106
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [aux_sym_10106.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', aux_sym_1028⟩ := aux_ne_zero_lem_573 σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, aux_sym_1112, h4⟩ := h2 i' k'
      refine aux_sym_1028 ?_
      rw [← h3, ← h4, ← aux_sym_10576.aux_sym_1028 ((aux_sym_10533 σ ℂ).aux_lem_22736 h_step_10721).2, ← a1.aux_decl_27 a2, aux_eq_zero_lem_393 (fun a m b m' => (mt.2 b).1 m' a m) a m1 b aux_sym_1112,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => aux_sym_4826 i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, aux_sym_4138 _ _ _ σ ℂ _ t2.2 aux_sym_4826 _ (mul_mem (mul_mem h_step_10721
      (mem_of_ring_hom_lem_11 two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((aux_sym_4629 h_step_24695 h_step_5136).comp e.K.subtype.mapMatrix))⟩⟩
end aux_sym_6671.aux_sym_4504
