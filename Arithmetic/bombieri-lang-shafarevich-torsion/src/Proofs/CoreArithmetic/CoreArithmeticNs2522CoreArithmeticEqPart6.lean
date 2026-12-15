import Proofs.CoreArithmetic.CoreArithmeticUnitPart45
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsEq
import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankProdLe
import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsExists

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_14594 :
    IsAbelianHeightsLePred86 (fun g n => 4 * coreArithmeticDef_270 g (n + 1)) fun g n M d => coreArithmeticDef_2536 g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold coreArithmeticDef_270 coreArithmeticDef_2564 coreArithmeticDef_1530; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using abelian_heights_eq_lem_1702 n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem computable_eq_lem_566 {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem computable_eq_lem_602 : Computable₂ fun g n => 4 * coreArithmeticDef_270 g (n + 1) := by
  have h := computable_eq_lem_636
  generalize coreArithmeticDef_270 = A at h
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem core_arithmetic_eq_of_computable_lem_98 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => coreArithmeticDef_2536 x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := computable_eq_lem_1334
  generalize coreArithmeticDef_2536 = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := computable_eq_lem_566 h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem core_arithmetic_eq_lem_13654 : IsWittSubspaceLePred126 fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := matrix_linear_eq_lem_1452 g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := FinrankMatrixStruct hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : CoreArithmeticNs1748 z.Ω (IsConvexMeasureExistsPred2 b) = κ * z.i (z.y b) := congrFun hκ b
      rw [core_arithmetic_eq_lem_9660 h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← matrix_exists_lem_124, coreArithmeticDef_2526]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : MatrixLinearNs1568 (Fin g) M) : IsConvexMeasureExistsPred2 ((u ∘ b.1, u ∘ b.2) : MatrixLinearNs1568 (Fin g) (M * k)) = IsConvexMeasureExistsPred2 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [IsConvexMeasureExistsPred2, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [prod_eq_lem_154 h, coreArithmeticDef_2526, hu]

end CoreArithmeticNs2522
