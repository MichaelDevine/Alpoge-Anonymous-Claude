import Proofs.General.AuxModule59
import Proofs.Matrix.MatrixFinrankAlgHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankNeZero

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953

theorem aux_lem_18891 :
    auxDef_11085 (fun g n => 4 * auxDef_1091 g (n + 1)) fun g n M d => auxDef_12352 g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold auxDef_1091 auxDef_12458 aux_sym_5756; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using aux_lem_17403 n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem computable_lem_360 {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  aux_sym_9224.aux_sym_7783.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem computable_lem_379 : Computable₂ fun g n => 4 * auxDef_1091 g (n + 1) := by
  have h := computable_lem_410
  generalize auxDef_1091 = A at h
  exact aux_sym_9224.aux_sym_7783.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem computable_lem_746 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_12352 x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := computable_lem_871
  generalize auxDef_12352 = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := computable_lem_360 h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem aux_lem_17642 : auxDef_8392 fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := aux_lem_3458 g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := number_field_finrank_le_of_matrix_lem hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.aux_sym_8965
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : aux_sym_4578 z.Ω (aux_sym_283 b) = κ * z.i (z.y b) := congrFun hκ b
      rw [aux_eq_lem_6215 h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← eq_of_complex_lem_414, complexDef_561]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, aux_sym_822, aux_sym_283, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : aux_sym_6119 (Fin g) M) : aux_sym_283 ((u ∘ b.1, u ∘ b.2) : aux_sym_6119 (Fin g) (M * k)) = aux_sym_283 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [aux_sym_283, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [aux_eq_lem_4962 h, complexDef_561, hu]

end AuxNs4304
