import Proofs.MvPolynomial.MvpolyPolyMatrixLe24
import Proofs.Matrix.MatrixDetRingHom35

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs1804
open MvPolynomial Matrix Finset
open scoped Classical

theorem aux_lem_305 : auxDef_9991 := fun s ζ F R o B a n => by
  have up : ∀ {x j}, x ≤ A j R → j ≤ 9 → x ≤ F^[1] R := fun p l => o.aux_sym_4136 (k := 0) p l
  have aux_sym_7579 : 0 < R := lt_of_lt_of_le (by decide) B
  have N2 : 4004000 * R ≤ A 2 R := AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_255 (a := 2002) (b := 2000) B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_2745 B (by decide))) (AuxNs4961.aux_sym_151 le_rfl)
  have aux_sym_5246 : 4004000 * R + 2 ≤ A 3 R := AuxNs4961.ad B N2 (AuxNs4961.aux_sym_2745 B (by decide))
  have aux_sym_3759 : ((4004000 * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have aux_sym_7769 := fun t => AuxNs149.aux_sym_8326 (t := t) aux_sym_7579
  generalize 4004000 * R = N at *
  let T := Fintype.piFinset fun _ : Fin a => (Icc (-A 3 R : ℤ) (A 3 R) ×ˢ Icc (-A 3 R : ℤ) (A 3 R) ×ˢ range 2003).filter (AuxNs149 N)
  refine ⟨#T, up (j := 8) ?_ (by decide), fun _ => a, fun i w j => (aux_sym_1771 ((T.equivFin.symm i).1 j) + ((T.equivFin.symm i).1 j).2.2 * w j) / N,
    fun i => ?_, fun p m => ?_⟩
  · have b : A 3 R + 1 + A 3 R ≤ A 5 R := AuxNs4961.ad B (AuxNs4961.ad B le_rfl (AuxNs4961.aux_sym_2745 B (by decide))) (AuxNs4961.up le_rfl)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine AuxNs4961.aux_sym_9569 B ((card_filter_le _ _).trans ?_) (AuxNs4961.aux_sym_151 n)
    rw [card_product, card_product, Int.card_Icc, card_range, show ((A 3 R : ℤ) + 1 - -A 3 R).toNat = A 3 R + 1 + A 3 R by omega]
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.up b) (AuxNs4961.aux_sym_255 B b (AuxNs4961.aux_sym_2745 B (by decide)))
  · have k : ∀ j, AuxNs149 N ((T.equivFin.symm i).1 j) := fun j => (mem_filter.1 (Fintype.mem_piFinset.1 (T.equivFin.symm i).2 j)).2
    beta_reduce
    generalize (T.equivFin.symm i).1 = t at k ⊢
    obtain ⟨L, l, d⟩ := complex_analytic_eq_lem_20 (fun j => aux_sym_1771 (t j)) (e := fun j => (t j).2.2) (fun j => Nat.cast_ne_zero.2 (k j).1.ne') aux_sym_3759
    have n' := up (AuxNs4961.aux_sym_151 (j := 0) n) (by decide)
    refine ⟨⟨⟨n', n', a, n', _, ⟨fun x _ => (d x).1, fun i j => ⟨C (L (Pi.single j 1) i), by simp, fun x _ => by
      rw [eval_C]; exact congrArg (· (Pi.single j 1) i) (d x).2⟩⟩, fun j => ⟨_, (((((((aux_sym_5249.aux_sym_121 N).mul (.X none)).aux_sym_60
        ((aux_sym_5249.aux_sym_121 (t j).2.2).mul (.X (some j)))).aux_sym_60 ((aux_sym_5249.int (t j).1).mono (Nat.zero_le _) le_rfl)).pow 2).add
          (((aux_sym_5249.int (t j).2.1).pow 2).mono (Nat.zero_le _) le_rfl))).aux_decl_54 (up (AuxNs4961.aux_sym_2745 (j := 0) B (by decide)) (by decide))
            (up (j := 6) ?_ (by decide)), fun z => ?_, fun x _ => ?_⟩, fun j => ⟨j, fun _ _ => rfl⟩⟩, fun x _ => by rw [(d x).2]; exact l⟩,
      fun x m j => (aux_sym_7769 _ (k j) (m j) (m j).2).1, fun x m y m' =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (aux_sym_7769 _ (k j) (m j) (m' j).2).2⟩
    · rw [mul_one, mul_one]
      exact AuxNs4961.ad B (AuxNs4961.aux_sym_9569 B (AuxNs4961.ad B (AuxNs4961.ad B N2 (AuxNs4961.aux_sym_2745 B ((k j).2.1.trans (by decide)))) ((k j).box.1.trans aux_sym_5246)) (AuxNs4961.aux_sym_2745 B (by decide)))
        (AuxNs4961.aux_sym_9569 B (AuxNs4961.up ((k j).box.2.trans aux_sym_5246)) (AuxNs4961.aux_sym_2745 B (by decide)))
    · have := congrArg (eval fun o : Option (Fin a) => o.elim ((((t j).1 : ℂ) + 1) / N) 0) z
      simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, Pi.zero_apply, mul_zero, sub_zero,
        mul_div_cancel₀ _ aux_sym_3759, add_sub_cancel_left, map_zero] at this
      exact (by positivity : (0 : ℤ) < 1 ^ 2 + (t j).2.1 ^ 2).ne' (by exact_mod_cast this)
    · simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Option.elim, mul_div_cancel₀ _ aux_sym_3759, aux_sym_1771]
      linear_combination ((t j).2.1 : ℂ) ^ 2 * Complex.I_sq
  · choose t w k q e using fun j => aux_sym_7090 (N := N) (mul_ne_zero aux_sym_3759 (m j).1) (by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (m j).2)
    refine ⟨T.equivFin ⟨t, Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨?_, k j⟩⟩, w, q, funext fun j => ?_⟩
    · have := (k j).box
      have := (k j).2.1
      simp only [mem_product, mem_Icc, mem_range]
      omega
    · simp only [Equiv.symm_apply_apply, e, mul_div_cancel_left₀ _ aux_sym_3759]

end aux_sym_4729.AuxNs475.AuxNs1804
