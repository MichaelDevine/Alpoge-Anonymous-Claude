import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLt160
import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PureShimura.L
theorem core_arithmetic_eq_lem_17444 {n : ℕ} {F : Type} [Field F] {A B : CoreArithmeticNs1920 n F} (b : B ∈ Algebra.adjoin F {A}) (c : F) :
    ∃ c' : F, ∀ z, A *ᵥ z = c • z → B *ᵥ z = c' • z := by
  induction b using Algebra.adjoin_induction with
  | mem x h => exact ⟨c, h ▸ fun _ => id⟩
  | algebraMap r => exact ⟨r, fun z _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
  | add x y _ _ h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨a + b, fun z e => by rw [add_mulVec, h z e, h' z e, add_smul]⟩
  | mul x y _ _ h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨b * a, fun z e => by
      rw [← mulVec_mulVec, h' z e, mulVec_smul, h z e, smul_smul]⟩
theorem core_arithmetic_eq_lem_19336 (matrixLinearDef_900 : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) : IsPrimeNormIffPred := fun D l hl g h2 artinGaloisDef_260 h => by
  have r1 := Padic.norm_p_lt_one (p := l)
  have abelianHeightsDef_526 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have b : MatrixLinearNs1248 ‖(l : ℚ_[l])‖ (g - 1) := fun i j => (h i j).1
  have tensorPower : ∀ {A : CoreArithmeticNs1920 D.n ℚ_[l]}, MatrixLinearNs1248 1 A → ∀ k, MatrixLinearNs1248 1 (A ^ k) := fun {A} a k => by
    induction k with
    | zero => exact pow_zero A ▸ matrix_lt_lem_160
    | succ k ih => exact pow_succ A k ▸ one_mul (1 : ℝ) ▸ ih.mul a one_pos.le one_pos.le
  have hm : ∀ k, MatrixLinearNs2814 D.L (g ^ k) := fun k => by
    induction k with
    | zero => exact fun x => by simp
    | succ k ih => exact pow_succ g k ▸ ih.mul artinGaloisDef_260.2
  obtain ⟨⟨a, m⟩, k⟩ := matrixLinearDef_900 D.n D.L l (g ^ l) ⟨_, D.mem⟩ ⟨⟨artinGaloisDef_260.1.pow l, hm l⟩, tensorPower (b.int r1.le) l,
    inv_pow' g l ▸ tensorPower (fun i j => (h i j).2) l⟩
  obtain ⟨a1, -, a2⟩ := k a m
  have t := (polynomial_rings_eq_lem_2166 b abelianHeightsDef_526.le r1.le l).1.add (b.smul l)
  rw [sub_add_cancel] at t
  replace a1 := Algebra.adjoin_le (Set.singleton_subset_iff.2 (pow_mem (Algebra.self_mem_adjoin_singleton _ g) l)) a1
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_17444 a1 1
  obtain ⟨c', hc'⟩ := core_arithmetic_eq_lem_17444 (a2 fun i j => (t i j).trans_lt ((mul_lt_of_lt_one_left abelianHeightsDef_526 r1).trans_eq Padic.norm_p)) 0
  have f : g *ᵥ a = a := matrix_inj_exists_lem D.mem (artinGaloisDef_260.1.mul_right_cancel ((artinGaloisDef_260.2 a).symm.trans
    (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (Commute.refl g)).eq))
  have s : ad D.L _ a *ᵥ a = 0 := funext fun i => CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 a a) i)
  simp only [zero_smul, one_smul] at hc hc'
  refine ⟨a, a1, fun z => ⟨fun e => card_abs_le_lem_32 h2 hl.out.pos b ?_, fun e => ?_⟩⟩
  · rcases eq_or_ne a 0 with rfl | a0
    · have := hm l z
      have o : ∀ x, g ^ l *ᵥ x = c' • x := fun x => hc' x (by rw [sum_eq_zero_lem_176, zero_mulVec])
      exact matrix_inj_exists_lem D.mem ((artinGaloisDef_260.1.pow l).mul_right_cancel (this.symm.trans (mulVec_injective (funext fun x => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, o, o, mulVec_smul]))))
    · rw [hc' z e, smul_left_injective _ a0 ((hc' a s).symm.trans ((artin_galois_eq_lem_246 f l).trans (one_smul _ a).symm)), one_smul]
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [sum_eq_zero_lem_176, zero_mulVec]
    · rw [hc z e, (smul_eq_zero.1 ((hc a f).symm.trans s)).resolve_right a0, zero_smul]

end PureShimura.CoreArithmeticNs1734.A
