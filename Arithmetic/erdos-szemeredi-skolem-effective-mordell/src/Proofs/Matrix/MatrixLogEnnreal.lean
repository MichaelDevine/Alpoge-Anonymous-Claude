module

public import Proofs.Matrix.MatrixLogCard
public import Proofs.General.EnnrealEq

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs3892
open aux_sym_279 AuxStruct26.Sub Matrix
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem aux_lem_16520 (h₀ : A.AuxNs457 S₀) (hU : A.AuxNs457 U) : A.AuxNs457 (S₀ ⊓ U.aux_sym_254 t) := aux_lem_2807 h₀ (of_matrix_lem_107 t hU)

theorem aux_eq_lem_12119 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.aux_sym_254 t).map t = U := by
  rw [eq_of_matrix_lem_378, ht, top_inf_eq]

theorem log_card_le_lem_99 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.AuxNs457 U) {q : ℚ} (hq : 0 < q)
    (hn : matrixDef_16 t q) : |d.aux_decl_785 S₀ t U - (d.matrixLogDef_4 S₀ t - d.matrixLogDef_4 (aux_decl_764 S₀ U) (fromCols t (q • 1)) +
      aux_sym_3844.aux_sym_6360 U * Real.log q)| ≤ 3 * aux_sym_9945 (2 * Fintype.card ι + 1) := by
  classical
  set K := aux_decl_764 S₀ U ⊓ AuxStruct26.Sub.aux_sym_254 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with h_step_23840
  have hK : A.AuxNs457 K := of_matrix_lem_83 (aux_lem_33532 h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have aux_sym_4237 : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      aux_sym_47 A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [h_step_23840, aux_iff_lem_49, aux_iff_lem_1132, iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_eq_lem_12521, aux_sym_324, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.aux_sym_254 t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := aux_sym_4237.1 hx
    rw [aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]
    exact ⟨ha, iff_of_matrix_lem.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.aux_sym_254 t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [aux_sym_7577, aux_sym_324, aux_eq_lem_12521]
    refine aux_sym_4237.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (aux_sym_47 A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.aux_sym_254 t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← AuxStruct26.Sub.aux_eq_lem_195]; exact aux_lem_91 t fst
    · exact (congrArg (AuxStruct26.Sub.map · _) e₂).trans_le ((AuxStruct26.Sub.aux_eq_lem_195 _ _ _).symm.trans_le (aux_lem_91 _ graph))
  have up := aux_sym_176 d (aux_lem_16520 h₀ hU) hK one_pos
    (show matrixDef_16 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [aux_sym_11026 k i, matrix_lem_92 k i])
    fst (by rw [← e₁, sub_self, matrix_eq_lem]; exact le_top) image
  have down := aux_sym_176 d hK (aux_lem_16520 h₀ hU) one_pos
    (show matrixDef_16 (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact aux_sym_11026 k i
      · refine of_matrix_lem_367 (of_matrix_lem_210 hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, matrix_eq_lem]; exact le_top) image.symm
  have agree : K ≤ AuxStruct26.Sub.aux_sym_254 (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [iff_of_matrix_lem, aux_sym_334, eq_of_matrix_lem_242, aux_eq_lem_12521, aux_sym_573, aux_sym_573, aux_sym_2933, aux_sym_2933, aux_sym_324, add_zero,
      zero_add, (aux_sym_4237.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← eq_of_matrix_lem_555 (neg_ne_zero.2 hq.ne').isUnit, ← aux_eq_lem_12119 ht U, ← image]
    refine aux_eq_lem_16641 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := aux_sym_334.1 (iff_of_matrix_lem.1 (agree hx))
    rw [eq_of_matrix_lem_242, sub_eq_zero] at this
    rw [this]
  have scale := d.eq_of_matrix_lem_690 hK agree
  have plus := d.matrix_eq_lem_133 h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.log_eq_of_matrix_lem_2 hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [AuxNs273.aux_decl_785, abs_le, plus]
  constructor <;> linarith

theorem log_card_le_of_matrix_lem_7 (h₀ : A.AuxNs457 S₀) (hS' : A.AuxNs457 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrixDef_16 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - q • (t * g)) ⊥) :
    d.matrixLogDef_4 S' t' ≤ d.aux_decl_785 S₀ t (S'.map t') + aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_555 hq.isUnit]
    refine aux_eq_lem_16641 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := aux_sym_334.1 (iff_of_matrix_lem.1 (h₂ hx))
    rw [eq_of_matrix_lem_242, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').aux_sym_254 t := le_inf h₁ (iff_of_matrix_lem_2.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').aux_sym_254 t).map t = S'.map t' :=
    le_antisymm (iff_of_matrix_lem_2.2 inf_le_right) (image.ge.trans (aux_lem_91 t le))
  have hX := aux_lem_16520 (t := t) h₀ (of_matrix_lem_316 t' hS')
  have := aux_sym_176 d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [eq_of_matrix_lem_555 hq.isUnit, image'])
  rwa [d.log_eq_of_matrix_lem_2 hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem matrix_lem_48 [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 X X') =
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (X ⊔ X')) (A.aux_sym_2528 ℓ X ⊔ A.aux_sym_2528 ℓ X') := by
  have cast : aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [matrixEnnrealNnrealDef_2, cast, A.fld_2377, matrix_eq_lem_72, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_78,
    AuxStruct26.Sub.aux_lem_78]

theorem matrix_le_lem_56 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : aux_sym_4418 s (X ⊓ X') = aux_sym_4418 s X ⊓ aux_sym_4418 s X') :
    A.matrixEnnrealNnrealDef_2 ℓ s X + A.matrixEnnrealNnrealDef_2 ℓ s X' + A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (aux_decl_764 (aux_sym_4418 s X) (aux_sym_4418 s X')) ≤
      A.matrixEnnrealNnrealDef_2 ℓ s (X ⊔ X') + A.matrixEnnrealNnrealDef_2 ℓ s (X ⊓ X') + A.matrixEnnrealNnrealDef_2 ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 X X') := by
  set T := (A.pl ℓ).T.toAuxStruct318
  have aux_sym_4634 := T.aux_eq_lem_11512 (A.aux_sym_6195 ℓ s X) (A.aux_sym_6195 ℓ s X')
  have meet : T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 s X) ⊓ A.aux_sym_2528 ℓ (aux_sym_4418 s X')) ((A.aux_sym_2528 ℓ X).map s ⊓ (A.aux_sym_2528 ℓ X').map s) ≤
      A.matrixEnnrealNnrealDef_2 ℓ s (X ⊓ X') := by
    rw [← aux_eq_lem_9675, ← h, matrixEnnrealNnrealDef_2, aux_eq_lem_9675 ℓ X X']
    exact T.aux_le_lem_9646 _ (le_of_matrix_lem_2 _ _ _)
  have join : T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 s X ⊔ aux_sym_4418 s X')) (A.aux_sym_2528 ℓ (aux_sym_4418 s X) ⊔ A.aux_sym_2528 ℓ (aux_sym_4418 s X')) +
      T.rel (A.aux_sym_2528 ℓ (aux_sym_4418 s X) ⊔ A.aux_sym_2528 ℓ (aux_sym_4418 s X')) ((A.aux_sym_2528 ℓ X).map s ⊔ (A.aux_sym_2528 ℓ X').map s) ≤
      A.matrixEnnrealNnrealDef_2 ℓ s (X ⊔ X') + T.rel (A.aux_sym_2528 ℓ (X ⊔ X')) (A.aux_sym_2528 ℓ X ⊔ A.aux_sym_2528 ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.aux_sym_6195 ℓ s X) (A.aux_sym_6195 ℓ s X'))
      (sup_le ((A.aux_sym_2528 ℓ).mono le_sup_left) ((A.aux_sym_2528 ℓ).mono le_sup_right)), ← AuxStruct26.Sub.of_matrix_lem_4, ← AuxStruct26.Sub.of_matrix_lem_4]
    exact (T.aux_le_lem_7259 _ ((A.aux_sym_2528 ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.aux_le_lem_1306 _ _ _) _)
  rw [matrix_lem_48, matrix_lem_48, show A.matrixEnnrealNnrealDef_2 ℓ s X + A.matrixEnnrealNnrealDef_2 ℓ s X' = _ from aux_sym_4634, add_right_comm,
    add_right_comm (A.matrixEnnrealNnrealDef_2 _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem log_sum_le_of_matrix_lem_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.AuxNs457 X)
    (hX' : A.AuxNs457 X') (h : aux_sym_4418 s (X ⊓ X') = aux_sym_4418 s X ⊓ aux_sym_4418 s X') :
    A.aux_sym_358 s X + A.aux_sym_358 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ (aux_sym_4418 s X) (aux_sym_4418 s X') ≤
      A.aux_sym_358 s (X ⊔ X') + A.aux_sym_358 s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ X X' := by
  have sum : A.auxDef_10820 s X + A.auxDef_10820 s X' + A.auxDef_10820 (fromCols (1 : Matrix κ κ ℤ) 1) (aux_decl_764 (aux_sym_4418 s X) (aux_sym_4418 s X')) ≤
      A.auxDef_10820 s (X ⊔ X') + A.auxDef_10820 s (X ⊓ X') + A.auxDef_10820 (fromCols (1 : Matrix ι ι ℤ) 1) (aux_decl_764 X X') := by
    simp only [auxDef_10820, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (matrix_le_lem_56 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (aux_lem_33532 (of_matrix_lem_316 (aux_sym_9362 ℚ s) hX) (of_matrix_lem_316 (aux_sym_9362 ℚ s) hX'))
  have f₄ := d.summable s _ (aux_lem_28282 hX hX')
  have f₅ := d.summable s _ (aux_lem_2807 hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (aux_lem_33532 hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← aux_eq_lem_10292 f₁, ← aux_eq_lem_10292 f₂, ← aux_eq_lem_10292 f₃, ← aux_eq_lem_10292 f₄, ← aux_eq_lem_10292 f₅, ← aux_eq_lem_10292 f₆] at this
  simpa only [matrix_eq_lem_88, aux_sym_358] using this

theorem eq_of_matrix_lem_571 (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : aux_sym_4418 (aux_sym_4669 t) X = X.map t := by
  rw [aux_sym_4418, eq_of_matrix_lem_804, eq_of_matrix_lem_555 (IsUnit.mk0 _ (by exact_mod_cast (lt_of_matrix_lem_8 t).ne'))]

theorem log_eq_lem_18 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.aux_decl_785 S₀ t U + d.deg U = d.deg (S₀ ⊓ U.aux_sym_254 t) - d.deg (S₀ ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) +
      A.aux_sym_358 (aux_sym_4669 t) (S₀ ⊓ U.aux_sym_254 t) - aux_sym_3844.aux_sym_6360 U * Real.log (matrixProdDef_7 t) := by
  have aux_sym_5181 : aux_decl_255 (aux_sym_4669 t) (S₀ ⊓ U.aux_sym_254 t) = S₀ ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
    rw [aux_decl_255, eq_of_matrix_lem_804, eq_of_matrix_lem_911 (IsUnit.mk0 _ (by exact_mod_cast (lt_of_matrix_lem_8 t).ne')), inf_assoc,
      ← AuxStruct26.Sub.eq_of_matrix_lem_9, inf_bot_eq]
  rw [AuxNs273.aux_decl_785, AuxNs273.matrixLogDef_4, AuxNs273.aux_sym_10069, aux_sym_5181, eq_of_matrix_lem_571, aux_eq_lem_12119 ht]
  ring

theorem log_card_le_lem_114 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.AuxNs457 U) (hU' : A.AuxNs457 U') :
    (d.aux_decl_785 S₀ t U + d.deg U) + (d.aux_decl_785 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ U U' -
      4 * Fintype.card ι ≤ (d.aux_decl_785 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.aux_decl_785 S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').aux_sym_254 t = (S₀ ⊓ U.aux_sym_254 t) ⊓ (S₀ ⊓ U'.aux_sym_254 t) := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_9, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').aux_sym_254 t = (S₀ ⊓ U.aux_sym_254 t) ⊔ (S₀ ⊓ U'.aux_sym_254 t) := by
    have hle : (S₀ ⊓ U.aux_sym_254 t) ⊔ (S₀ ⊓ U'.aux_sym_254 t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : AuxStruct26.Sub.aux_sym_254 t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.aux_sym_254 t) ⊔ (S₀ ⊓ U'.aux_sym_254 t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (aux_lem_427 t bot_le)))
    conv_lhs => rw [← aux_eq_lem_12119 ht U, ← aux_eq_lem_12119 ht U', ← AuxStruct26.Sub.of_matrix_lem_4, AuxStruct26.Sub.aux_eq_lem_126, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have aux_sym_4634 := log_sum_le_of_matrix_lem_2 d (aux_sym_4669 t) (aux_lem_16520 (t := t) h₀ hU) (aux_lem_16520 (t := t) h₀ hU')
    (by rw [← meet, eq_of_matrix_lem_571, eq_of_matrix_lem_571, eq_of_matrix_lem_571, aux_eq_lem_12119 ht, aux_eq_lem_12119 ht, aux_eq_lem_12119 ht])
  have sup := d.aux_lem_171 (aux_lem_16520 (t := t) h₀ hU) (aux_lem_16520 (t := t) h₀ hU')
  have aux_sym_6360 := congrArg (· * Real.log (matrixProdDef_7 t)) (aux_sym_3844.aux_eq_lem_14465 U U')
  rw [eq_of_matrix_lem_571, eq_of_matrix_lem_571, aux_eq_lem_12119 ht, aux_eq_lem_12119 ht] at aux_sym_4634
  simp only [log_eq_lem_18 d ht, meet, join]
  linarith

end AuxNs3892
end aux_sym_4249
