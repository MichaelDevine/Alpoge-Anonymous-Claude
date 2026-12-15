import Proofs.WittSubspace.ParshinMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2
open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

theorem log_eq_lem_196 : IsWittSubspaceEqPred460 := by
  intro P L hD ⟨c₁, prod_eq_of_matrix_sum_lem, hc⟩
  have t1 : ArtinGaloisNs2378 fun n : ℕ => Real.log n.factorial := .log_eq_lem_178 (by fun_prop)
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * c₁ (p.1, p.2.1) +
    p.2.2 * (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial,
    ((t1.comp (by fun_prop)).polynomial_rings_eq_lem_6698 (by fun_prop)).polynomial_rings_eq_lem_6698 (.polynomial_rings_eq_lem_2186 (by fun_prop) (t1.comp (by fun_prop))),
    fun N₀ m N hm => ⟨_, rfl, ?_⟩⟩
  obtain ⟨A, eA, -, hA⟩ := hc N₀ m hm
  obtain ⟨k, hk⟩ : ∃ k, k = N₀ ^ 2 * m + 1 := ⟨_, rfl⟩
  dsimp only
  rw [← eA, ← hk]
  clear eA hc
  intro F K _ _ _ _ _ _ n C E _ _ _ E' _ _ _ T X Y s b f γ γ' hT hE hP hf hN
  obtain ⟨D⟩ := P.below E E' T hE
  obtain ⟨p1, -, -, -, p2⟩ := P.plain E'
  obtain ⟨core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := p2 _ N₀.factorial_ne_zero
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := p1 T (fun v => Real.log (D.inf v (γ (D.inf v)).det) - (Real.log N.factorial + N * A))
    fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det) + N * k * Real.log (v N₀.factorial)
  have linear_recurrence_eq_lem_96 : (Function.support fun v : FinitePlace E => Real.log (v (γ' v).det)).Finite :=
    hN.unit.subset fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (by simp [h])
  have f1 : (Function.support fun v => D.t v * Real.log (D.fin v (γ' (D.fin v)).det)).Finite :=
    (linear_recurrence_eq_lem_96.preimage' fun w _ => D.fibre w).subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176
  have f2 : (Function.support fun v : FinitePlace E' => N * k * Real.log (v N₀.factorial)).Finite :=
    core_arithmetic_ne_zero_lem_70.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176
  obtain ⟨-, -, y⟩ := (L.form K X).2.2 Y
  obtain ⟨core_arithmetic_le_lem_1694, y2, -⟩ := y m
  have mem : ∀ a : Fin N → ArtinGaloisStruct462, ∑ j, a j • f j ∈ X.R m 0 := fun a => sum_mem fun j _ => Submodule.smul_mem _ _ (hf j)
  have eq : ∀ a : Fin N → ArtinGaloisStruct462, ∑ j, a j • (f j * Y.D X.x ^ m) = (∑ j, a j • f j) * Y.D X.x ^ m := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  have det := fun v (M : Matrix (Fin N) (Fin N) E) B hB => hD K Y s b hP.branch v m N (fun j => f j * Y.D X.x ^ m)
    ((algebraMap E ArtinGaloisStruct462).mapMatrix M) B hm hB fun j => (core_arithmetic_le_lem_1694 _).1 (hf j)
  simp only [eq, ← RingHom.map_det] at det
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [sqrtNormIntegralDef]
    exact (f1.union f2).subset (Function.support_add _ _)
  · rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) Q hQ
    · obtain ⟨σ, hσ⟩ := hT.inf v
      obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hN.inf (D.inf v)
      have := (det (T.inf v) (γ (D.inf v)) _ (Real.exp_pos A).le (fun i Q hQ ρ hρ h => by
        rw [hσ]
        exact hA F K n C X Y s b σ hP _ (mem _) (polynomial_rings_not_lem_24 i σ fun a => by rw [← hσ, D.inf_eq]) Q hQ ρ hρ
          fun j => hσ _ ▸ h j) Q hQ).1
      rw [l1, Real.exp_sub, Real.exp_add, Real.exp_log (InfinitePlace.pos_iff.2 n1), Real.exp_log (by positivity),
        Real.exp_nat_mul, div_mul_eq_mul_div, div_le_one (by positivity), ← D.inf_eq]
      exact this
    · obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hN.fin (D.fin v)
      obtain ⟨v', r1, r2⟩ := P.root E (T.fin v) (D.fin v) ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.mvpoly_poly_exists_lem_152 v⟩
      have c : T.fin v N₀.factorial = v N₀.factorial := by simpa using T.mvpoly_poly_exists_lem_152 v N₀.factorial
      have c0 : 0 < v N₀.factorial := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
      have := (det (T.fin v) (γ' (D.fin v)) (1 / v N₀.factorial ^ k) (by positivity) (fun i Q hQ ρ hρ h => by
        rw [le_div_iff₀' (by positivity), ← c, hk]
        exact L.fin K Y s b hP.branch _ N₀ m (hT.fin v) (le_of_add_le_left hP.le) _ ((core_arithmetic_le_lem_1694 _).1 (mem _))
          (fun V hV => y2 _ _ (polynomial_rings_not_lem_24 i v' V r1 fun a => (hV a).trans (r2 a).symm)) Q hQ ρ hρ h) Q hQ).2 (hT.fin v)
      rw [sqrtNormIntegralDef, Real.exp_add, mul_comm (D.t v), Real.exp_mul, Real.exp_log (FinitePlace.pos_iff.2 n1), mul_assoc (N : ℝ),
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log c0, ← D.mvpoly_poly_exists_lem_152, mul_right_comm, ← le_div_iff₀ (by positivity),
        ← one_div_pow]
      exact this
  · have d0 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
    have s0 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
    have s1 := D.inf_place_fld_2 fun v => Real.log (v (γ v).det)
    have s2 := D.finrank_sum_eq_of_fin_place_lem _ linear_recurrence_eq_lem_96
    simp only [Ext.matrix_linear_eq_lem_60, l1, sqrtNormIntegralDef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]
    rw [finsum_add_distrib f1 f2, ← mul_finsum, matrix_linear_le_lem_512, WittSubspaceNs2.convex_measure_eq_lem_7024, ← mul_div_assoc, mul_add, ← s1, ← s2, ← mul_add,
      mul_div_cancel_left₀ _ d0.ne']
    exact le_of_eq (by ring)

end Arithmetic2.EffectiveForm
