import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs32)

namespace AuxNs1093

theorem aux_sym_7553 {L : Type} [Field L] {H H' : ℝ} {x : L} (h : AuxNs32 H x) (l : H ≤ H') : AuxNs32 H' x :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem bound (st : intermediateFieldNumberFieldMvpolyDef_5) (sr : aux_sym_4033.numberFieldMvpolyPolyDef_7) {ι κ ν : Type} [Fintype ι] [Fintype κ] (T : κ → MvPolynomial ι ℚ) (W : ν → MvPolynomial ι ℚ)
    (alg : ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∃ l, aeval x (W l) ≠ 0) →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => aeval x (T a))) (x i)) (r : ℕ) :
    ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (y : ι → L) (H : ℝ), finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) →
      (∀ a, AuxNs32 H (aeval y (T a))) → ∀ i, AuxNs32 (c * H ^ c) (y i) := by
  refine st ι (fun c L _ _ y => ∀ H : ℝ, finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) → (∀ a, AuxNs32 H (aeval y (T a))) →
    ∀ i, AuxNs32 (c * H ^ c) (y i)) (fun c c' l F _ _ y h H h1 h2 h3 h4 i => aux_sym_7553 (h H h1 h2 h3 h4 i) (mono h2 l)) fun K _ _ x _ => ?_
  by_cases o : ∃ l, aeval x (W l) ≠ 0
  · have e : (Set.range fun a => aeval x (T ((Fintype.equivFin κ).symm a))) = Set.range fun a => aeval x (T a) :=
      (Fintype.equivFin κ).symm.surjective.range_comp fun a => aeval x (T a)
    obtain ⟨u, Q, u0, hQ⟩ := aux_sym_2835 (fun a => T ((Fintype.equivFin κ).symm a)) x (by rw [e]; exact alg K x o)
    choose c hc using fun i => sr _ r (Q i)
    exact ⟨u, ∑ i, c i, u0, fun F _ _ y hy hu H h1 h2 _ h4 i => aux_sym_7553 (hc i F _ (y i) H h1 h2 (fun a => h4 _) (hQ F y hy hu i).1
      (hQ F y hy hu i).2) (mono h2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))⟩
  · exact ⟨1, 0, by simp, fun F _ _ y hy _ H _ _ h3 => h3.elim fun l n => absurd (hy _ (by_contra fun z => o ⟨l, z⟩)) n⟩

variable (aux_sym_9404 : derivationMvpolyMatrixDef_5) {s N d : ℕ} {K : Type} [Field K] [CharZero K]
include aux_sym_9404

theorem aux_sym_9322 {F : aux_sym_6570 s N K} (h : auxDef_4469 d F) (D : Derivation ℚ K K) (z : ∀ α : finsetSumDef_19 s N d, D (F.coeff α.1) = 0) : derivationCoeffSumDef D F = 0 := by
  refine MvPolynomial.ext _ _ fun α => (((aux_sym_9404 s N K F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans ?_
  by_cases m : α ∈ finsetSumDef_19 s N d
  · exact z ⟨α, m⟩
  · rw [notMem_support_iff.1 fun a => m (h a), map_zero]
    rfl

theorem aux_decl_178 {F : aux_sym_6570 s N K} (g : GL (Fin N) K) {I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ} (t : (aux_decl_537 I F).det ≠ 0) (D : Derivation ℚ K K)
    (h1 : derivationCoeffSumDef D F = 0) (h2 : derivationCoeffSumDef D (aux_sym_6299 g.val F) = 0) : g.val.map D = 0 := by
  have z : ∀ w : Matrix (Fin N) (Fin N) K, aux_sym_6299 w (0 : aux_sym_6570 s N K) = 0 := fun w => map_zero _
  rw [((aux_sym_9404 s N K F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, h1, z, zero_add, (aux_sym_9404 s N K F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (aux_sym_6299 (g⁻¹).val) h2
  rw [(aux_sym_9404 s N K _).2.1, Units.mul_inv, (aux_sym_9404 s N K _).1, z] at h3
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => (g.val.map D * (g⁻¹).val) r.1 r.2) (funext fun q =>
    ((aux_sym_9404 s N K F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [h3]; rfl))
  have h5 : g.val.map D * (g⁻¹).val = 0 := Matrix.ext fun i j => congrFun h4 (i, j)
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, h5, Matrix.zero_mul]

theorem aux_sym_3790 (x : finsetSumDef_19 s N d ⊕ Fin N × Fin N → K) :
    (∀ α, aeval x ((aux_sym_6299 (Matrix.of fun i j => X (.inr (i, j))) (sumDef_192 fun β : finsetSumDef_19 s N d => X (.inl β)) :
      aux_sym_6570 s N (MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ)).coeff α) =
        (aux_sym_6299 (Matrix.of fun i j => x (.inr (i, j))) (sumDef_192 fun β => x (.inl β))).coeff α) ∧
    ∀ I, aeval x ((Matrix.of fun i j => X (.inr (i, j))).det * (aux_decl_537 I (sumDef_192 fun β : finsetSumDef_19 s N d => X (.inl β))).det :
      MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ) =
        (Matrix.of fun i j => x (.inr (i, j))).det * (aux_decl_537 I (sumDef_192 fun β => x (.inl β))).det := by
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ →+* K, ∀ P, aeval x P = f P :=
    ⟨(aeval x : MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ →ₐ[ℚ] K).toRingHom, fun _ => rfl⟩
  have fx : ∀ i, f (X i) = x i := fun i => (hf _).symm.trans (aeval_X x i)
  have e1 : map f (sumDef_192 fun β : finsetSumDef_19 s N d => X (.inl β)) = sumDef_192 fun β => x (.inl β) := by
    simp only [sumDef_192, map_sum, map_monomial, fx]
  have e2 : (Matrix.of fun i j : Fin N => X (.inr (i, j))).map f = Matrix.of fun i j => x (.inr (i, j)) := Matrix.ext fun i j => fx _
  refine ⟨fun α => ?_, fun I => ?_⟩
  · rw [hf, ← coeff_map, ((aux_sym_9404 s N _ _).2.2.2.2.2.1 K f).1, e1, e2]
  · rw [hf, map_mul, f.map_det, f.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e2, ← ((aux_sym_9404 s N _ _).2.2.2.2.2.1 K f).2.2.1, e1]

end AuxNs1093

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192 aux_decl_537
open AuxNs1093 in
theorem aux_lem_7843 : derivationMvpolyMatrixDef_5 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → aux_sym_4033.numberFieldMvpolyPolyDef_7 → intermediateFieldNumberFieldMvpolyDef_5 → numberFieldDetFinrankDef := by
  intro aux_sym_9404 aux_sym_572 sr st s N d r
  obtain ⟨T, W, hT⟩ : ∃ (T : finsetSumDef_19 s N d ⊕ finsetSumDef_19 s N d → MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ)
      (W : (Fin N × Fin N → aux_sym_384 s N →₀ ℕ) → MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ), ∀ (K : Type) [Field K] [CharZero K]
        (x : finsetSumDef_19 s N d ⊕ Fin N × Fin N → K) (F : aux_sym_6570 s N K) (g : Matrix (Fin N) (Fin N) K), (sumDef_192 fun β => x (.inl β)) = F →
        (Matrix.of fun i j => x (.inr (i, j))) = g → (∀ α, aeval x (T (.inl α)) = x (.inl α)) ∧
          (∀ α, aeval x (T (.inr α)) = (aux_sym_6299 g F).coeff α.1) ∧ ∀ I, aeval x (W I) = g.det * (aux_decl_537 I F).det := by
    refine ⟨Sum.elim (fun α => X (.inl α)) fun α => (aux_sym_6299 (Matrix.of fun i j => X (.inr (i, j)))
      (sumDef_192 fun β : finsetSumDef_19 s N d => X (.inl β)) : aux_sym_6570 s N (MvPolynomial (finsetSumDef_19 s N d ⊕ Fin N × Fin N) ℚ)).coeff α.1,
      fun I => (Matrix.of fun i j => X (.inr (i, j))).det * (aux_decl_537 I (sumDef_192 fun β : finsetSumDef_19 s N d => X (.inl β))).det, ?_⟩
    rintro K _ _ x _ _ rfl rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun α => aeval_X _ _, fun α => (aux_sym_3790 aux_sym_9404 x).1 α.1, (aux_sym_3790 aux_sym_9404 x).2⟩
  obtain ⟨c, hc⟩ := bound st sr T W (by
    rintro K _ _ x ⟨I, o⟩ i
    rw [(hT K x _ _ rfl rfl).2.2] at o
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (left_ne_zero_of_mul o).isUnit
    obtain ⟨t1, t2, -⟩ := hT K x _ _ rfl hg.symm
    refine ((aux_sym_572 ℚ K).1 _ _).2 fun D hD => ?_
    have d1 : ∀ α, D (x (.inl α)) = 0 := fun α => hD _ ⟨.inl α, t1 α⟩
    rcases i with α | ⟨i, j⟩
    · exact d1 α
    · obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_9404 s N K 0).2.2.2.2.1 d fun β => x (.inl β)
      have z := aux_decl_178 aux_sym_9404 g (right_ne_zero_of_mul o) D (aux_sym_9322 aux_sym_9404 m1 D fun α => by rw [aux_sym_1112, d1])
        (aux_sym_9322 aux_sym_9404 (((aux_sym_9404 s N K _).2.2.2.1 d m1).1 _) D fun α => hD _ ⟨.inr α, t2 α⟩)
      rw [hg] at z
      exact congrFun (congrFun z i) j) r
  refine ⟨c, fun L _ _ F g H hr hH hF ⟨I, t⟩ hS i j => ?_⟩
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := hT L (Sum.elim (fun α : finsetSumDef_19 s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) F g.val
    ((aux_sym_9404 s N L F).2.2.2.1 d hF).2.2.2 rfl
  refine hc L (Sum.elim (fun α : finsetSumDef_19 s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) H hr hH
    ⟨I, (aux_sym_10939 I).trans_ne (mul_ne_zero g.det_ne_zero t)⟩ ?_ (.inr (i, j))
  rintro (α | α)
  · rw [u1]
    exact (hS α.1).1
  · rw [aux_sym_8753]
    exact (hS α.1).2

end aux_sym_7646
