module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Matrix.MatrixZmodFinset2
public import Proofs.NumberField.NumberFieldMatrixFinset3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3323

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs178

open aux_sym_10207.AuxNs214.AuxNs3323.NumberFieldMatrixNs9

def aux_decl_351 (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem eq_of_zmod_lem_86 (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (aux_decl_351 q₁ m a t).val = a.val + q₁ * t.val := by
  unfold aux_decl_351
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def auxDef_10947 (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := aux_decl_351 q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [eq_of_zmod_lem_86]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [eq_of_zmod_lem_86, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def zmodDef_187 (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => aux_decl_351 q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((auxDef_10947 q₁ m).symm (z j)).1, fun j => ((auxDef_10947 q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((auxDef_10947 q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((auxDef_10947 q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (auxDef_10947 q₁ m).apply_symm_apply (z j)

theorem eq_of_zmod_lem_146 {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    aux_sym_10207.AuxNs214.zmodDef_133 q₁ m (fun j => aux_decl_351 q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [aux_sym_10207.AuxNs214.zmodDef_133, eq_of_zmod_lem_86]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def matrixZmodDef_37 {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem aux_le_lem_8305 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → aux_sym_1797 → aux_sym_8728 D q₁) (T : aux_sym_1797 → Fin (r + 1) × ν → aux_sym_8728 D m)
    (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 D (q₁ * m))
      (c : (Fin (r + 1) × ν → aux_sym_8728 D m) → Fin (r + 1) × ν → 𝓞 L),
      AuxNs2909 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      aux_sym_297 (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * aux_sym_1850 b (Z (x.2, l) o) ≠
          aux_sym_1850 b (X x o) + (q₁ : 𝓞 L) * aux_sym_1850 b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * sumDef_222 b ϖ ^ r / m := by
  classical
  let g := matrixDef_52 b ϖ r ν
  let g' := matrixDef_52 b (-ϖ) r ν
  have hgg : g * g' = 1 := aux_eq_lem_6313 b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := aux_eq_lem_6313 b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : aux_sym_1797 → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => aux_decl_351 q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : AuxNs2909 Y := by
    have := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (zmodDef_187 _ q₁ m))
    exact this
  let aux_sym_8101 : aux_sym_1797 → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have h_step_775 : AuxNs2909 aux_sym_8101 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hY (matrixZmodDef_37 (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 D (q₁ * m) := fun y o e => aux_sym_8101 o ((y.2, y.1), e)
  have aux_sym_5944 : AuxNs2909 (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_775
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ sumDef_222 b ϖ ^ r := fun j => by
    have := sum_le_lem_383 b (-ϖ) r ν j
    rwa [aux_eq_lem_15049] at this
  obtain ⟨aux_sym_1771, hct⟩ := aux_sym_10207.AuxNs214.zmod_card_le_of_matrix_lem q₁ m g' hunit (sumDef_222 b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → aux_sym_8728 D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (aux_sym_1771 fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, aux_sym_5944, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro h_step_52168
  obtain ⟨x, hx⟩ := ho
  apply hx
  have h_step_30432 : aux_sym_10207.AuxNs214.zmodDef_133 q₁ m (Y o) = fun j => T o j.1 j.2 := eq_of_zmod_lem_146 q₁ m _ _
  rw [h_step_30432] at h_step_52168
  have hlift := aux_sym_10207.AuxNs214.matrix_zmod_eq_lem_23 (q₁ * m) g' (Y o)
  have aux_sym_7047 : g.mulVec (aux_sym_10207.AuxNs214.aux_decl_938 (aux_sym_8101 o)) =
      aux_sym_10207.AuxNs214.aux_decl_938 (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (aux_sym_1771 fun j => T o j.1 j.2) := by
    change g.mulVec (aux_sym_10207.AuxNs214.aux_decl_938 ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, h_step_52168]
  have hsum := matrix_sum_lem_5 b ϖ r ν (aux_sym_10207.AuxNs214.aux_decl_938 (aux_sym_8101 o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      aux_sym_1850 b (Z (x.2, l) o) = ∑ d, (g.mulVec (aux_sym_10207.AuxNs214.aux_decl_938 (aux_sym_8101 o))) (x, d) • b d := hsum.symm
  rw [hL, aux_sym_7047]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, aux_sym_10207.AuxNs214.aux_decl_938, Y, eq_of_zmod_lem_86]
  congr 1
  · simp only [aux_sym_9833.Field.aux_sym_1850, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem aux_le_lem_10420 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ sumDef_222 b ϖ := by
  unfold sumDef_222
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|matrixDef_21 b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end MeasureGaloisNs178

theorem aux_lem_30523 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : AuxNs1686 L, w.toAuxStruct6 = w₀.toAuxStruct6 →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → aux_sym_1797 → aux_sym_8728 w.D q₁) (T : aux_sym_1797 → Fin (r + 1) × ν → aux_sym_8728 w.D m),
      AuxNs2909 (aux_sym_352 (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → aux_sym_8728 w.D m) → Fin (r + 1) × ν → 𝓞 L),
        AuxNs2909 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        aux_sym_297 (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.algHomDef_175 1 (Z (x.2, l)) o ≠
            w.algHomDef_175 1 (X x) o + (q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨NumberFieldMatrixNs9.sumDef_222 (w₀.aux_decl_33 1) ϖ, MeasureGaloisNs178.aux_le_lem_10420 _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : NumberFieldMatrixNs9.sumDef_222 (w.aux_decl_33 1) ϖ = NumberFieldMatrixNs9.sumDef_222 (w₀.aux_decl_33 1) ϖ :=
    congrArg (fun h : aux_sym_9833.Field.AuxStruct6 L => NumberFieldMatrixNs9.sumDef_222 (h.aux_decl_33 1) ϖ) hw
  rw [← hC]
  exact MeasureGaloisNs178.aux_le_lem_8305 (w.aux_decl_33 1) ϖ X T hU

end aux_sym_10207.AuxNs214.AuxNs3323
