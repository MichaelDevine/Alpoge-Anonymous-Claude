module

public import Proofs.Measure.MeasureGaloisNumberField155
public import Proofs.Matrix.MatrixZmodFinset2
public import Proofs.Measure.MeasureZmodNnreal18
public import Proofs.Galois.GaloisNumberFieldRingHom
public import Proofs.Measure.MeasureZmodFinset3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805.AuxNs1163

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs214.AuxNs5805

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_le_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (h_step_19041 : q₃ = q₂ * m)
    (h_step_34892 : aux_sym_6058 ω S n q₂) (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m)
    (h_step_12836 : AuxNs2627 ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ) (aux_sym_6589 : 1 ≤ v ∧ v ≤ 3)
    (Z : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D q₂) (U : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D m)
    (hZU : AuxNs2909 (aux_sym_352 (fun o ν => Z ν o) fun o ν => U ν o)) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ (F₀ : κ × Fin (r + 1) → aux_sym_1797 → w.D → ZMod ((P : ℕ) ^ n))
      (Q : κ × Fin (r + 1) → aux_sym_1797 → w.D → Fin (q₂ / (P : ℕ) ^ n))
      (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → aux_sym_8728 w.D m) → ZMod ((P : ℕ) ^ n)),
      AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o) ∧
      (∀ x j, aux_sym_297 (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
        (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂) ∧
      aux_sym_9833.AuxNs1163 (aux_sym_358 S) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        (fun ν => aux_sym_4249.aux_sym_1256.aux_sym_1850 (aux_sym_3168 w q₂ m q₃ v Z U ν)) := by
  classical
  subst h_step_19041
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_43576 : (P : ℕ) ^ n ≤ q₂ := by
    have h := h_step_34892 P hP
    have h1 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h2 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ q₂ := by push_cast; nlinarith
    exact_mod_cast h2
  let e₁ : ((κ × Fin (r + 1) → aux_sym_8728 w.D q₂) × (κ × Fin (r + 1) → aux_sym_8728 w.D m)) ≃
      ((κ × Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → aux_sym_8728 w.D m)) :=
    { toFun := fun p => (fun ν => p.1 (ν.1, ν.2.1) ν.2.2, p.2)
      invFun := fun p => (fun x j => p.1 (x.1, x.2, j), p.2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  have h_step_36681 : AuxNs2909 (aux_sym_352 (fun o (ν : κ × Fin (r + 1) × w.D) => Z (ν.1, ν.2.1) o ν.2.2) fun o ν => U ν o) :=
    aux_sym_1069.aux_lem_17925 hZU e₁
  obtain ⟨hX, h_step_4437, hI⟩ := aux_sym_3104.1 h_step_36681
  obtain ⟨E₀, Q₀, h_step_4984, hind, hpr⟩ := zmod_le_lem_13 (q := fun _ : κ × Fin (r + 1) × w.D => q₂)
    (X := fun ν o => Z (ν.1, ν.2.1) o ν.2.2) hX h_step_4437.1 hI (m := (P : ℕ) ^ n) (fun _ => h_step_43576)
  have h_step_33478 : AuxNs2909 (aux_sym_352 (fun o (ν : κ × Fin (r + 1) × w.D) => (E₀ ν o, Q₀ ν o)) fun o ν => U ν o) := by
    refine aux_sym_3104.2 ⟨h_step_4984, h_step_4437, hind.mono (fun o o' h => ?_) (fun _ _ h => h)⟩
    have h1 := congrArg (fun t => t.2.1) h
    have h2 := congrArg (fun t => t.2.2) h
    funext ν
    exact Prod.ext (congrFun h1 ν) (congrFun h2 ν)
  let g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := AuxNs829.matrixDef_314 r v
  have hgU : IsUnit (g.map (Int.cast : ℤ → ZMod (q₂ * m))) := by
    rw [MatrixFinsetNs.aux_eq_lem_13610]
    exact MatrixFinsetNs.aux_lem_20232 r _
  let G : aux_sym_1797 → κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m := fun o ν =>
    (Z (ν.1, ν.2.1) o ν.2.2, U (ν.1, ν.2.1) o ν.2.2)
  let h_step_37178 : ((κ × Fin (r + 1) → aux_sym_8728 w.D q₂) × (κ × Fin (r + 1) → aux_sym_8728 w.D m)) ≃
      (κ × Fin (r + 1) × w.D → ZMod q₂ × ZMod m) :=
    { toFun := fun p ν => (p.1 (ν.1, ν.2.1) ν.2.2, p.2 (ν.1, ν.2.1) ν.2.2)
      invFun := fun f => (fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).1,
        fun (x : κ × Fin (r + 1)) (j : w.D) => (f (x.1, x.2, j)).2)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have hG : AuxNs2909 G := aux_sym_1069.aux_lem_17925 hZU h_step_37178
  let W : κ → w.D → aux_sym_1797 → Fin (r + 1) → ZMod (q₂ * m) := fun b ι o l =>
    MeasureZmodNs18.aux_decl_351 q₂ m (Z (b, l) o ι, U (b, l) o ι)
  have hW : ∀ b ι, AuxNs2909 (W b ι) := by
    intro b ι
    have h1 : AuxNs2909 (fun o (l : Fin (r + 1)) => G o (b, l, ι)) :=
      aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs116.AuxNs27.aux_lem_2270 hG (f := fun l => (b, l, ι))
        (fun l l' h => by simpa using h)
    exact aux_sym_1069.aux_lem_17925 h1
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (MeasureZmodNs18.aux_bijective_lem_47 q₂ m))
  have hc : ∀ (b : κ) (ι : w.D), ∃ c : (Fin (r + 1) → ZMod m) → Fin (r + 1) → ℤ,
      aux_sym_297 (fun o => matrixZmodDef_2 (q₂ * m) g (W b ι o) ≠ c (zmodDef_133 q₂ m (W b ι o))) ≤
        4 * Fintype.card (Fin (r + 1)) * ((r + 1) * 4 ^ r) / m :=
    fun b ι => zmod_card_le_of_matrix_lem q₂ m g hgU _ (MatrixFinsetNs.sum_le_lem_459 r aux_sym_6589) (hW b ι)
  choose c h_step_764 using hc
  let ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → aux_sym_8728 w.D m) → ZMod ((P : ℕ) ^ n) := fun ν u =>
    ((∑ l, g ν.2.1 l * ((q₂ : ℤ) * ((u (ν.1, l) ν.2.2).val : ℤ)) -
      ((q₂ * m : ℕ) : ℤ) * c ν.1 ν.2.2 (fun l => u (ν.1, l) ν.2.2) ν.2.1 : ℤ) : ZMod ((P : ℕ) ^ n))
  have h_step_6819 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o (x : κ × Fin (r + 1)) (j : w.D) => E₀ (x.1, x.2, j) o)
      fun o (x : κ × Fin (r + 1)) (j : w.D) => Q₀ (x.1, x.2, j) o) fun o ν => U ν o) := by
    let e₃ : ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) × Fin (q₂ / (P : ℕ) ^ n)) ×
        (κ × Fin (r + 1) → aux_sym_8728 w.D m)) ≃
        (((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
          (κ × Fin (r + 1) → aux_sym_8728 w.D m)) :=
      { toFun := fun p => ((fun x j => (p.1 (x.1, x.2, j)).1, fun x j => (p.1 (x.1, x.2, j)).2), p.2)
        invFun := fun p => (fun ν => (p.1.1 (ν.1, ν.2.1) ν.2.2, p.1.2 (ν.1, ν.2.1) ν.2.2), p.2)
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    exact aux_sym_1069.aux_lem_17925 h_step_33478 e₃
  refine ⟨fun x o j => E₀ (x.1, x.2, j) o, fun x o j => Q₀ (x.1, x.2, j) o, ψ, h_step_6819, fun x j => hpr (x.1, x.2, j), ?_, ?_⟩
  ·
    have h_step_2323 : AuxNs2909 (aux_sym_352 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o ν => U ν o) := by
      obtain ⟨h_step_53504, h_step_12039, hI'⟩ := aux_sym_3104.1 h_step_33478
      have h2 : AuxNs2909 (aux_sym_352 (fun o (ν : κ × Fin (r + 1) × w.D) => E₀ ν o) fun o (ν : κ × Fin (r + 1) × w.D) => Q₀ ν o) :=
        aux_sym_1069.aux_lem_17925 h_step_53504 (Equiv.arrowProdEquivProdArrow _ _ _)
      exact aux_sym_3104.2 ⟨(aux_sym_3104.1 h2).1, h_step_12039, hI'.mono
        (fun o o' h => by funext ν; exact congrArg Prod.fst (congrFun h ν)) (fun _ _ h => h)⟩
    let T : (κ × Fin (r + 1) → aux_sym_8728 w.D m) → (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) →
        (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
      fun u f ν => AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => f (ν.1, l, ν.2.2)) ν.2.1 + ψ ν u
    have hT : ∀ u, Function.Bijective (T u) := by
      intro u
      refine Finite.injective_iff_bijective.1 ?_
      intro f f' h
      funext ν
      have h2 : (fun l => f (ν.1, l, ν.2.2)) = fun l => f' (ν.1, l, ν.2.2) := by
        apply (MatrixFinsetNs.aux_bijective_lem_56 r (v : ZMod ((P : ℕ) ^ n))).1
        funext i
        have := congrFun h (ν.1, i, ν.2.2)
        simpa [T] using this
      exact congrFun h2 ν.2.1
    obtain ⟨h_step_44185, -, aux_sym_6526⟩ := aux_sym_3104.1 h_step_2323
    exact (Indep.aux_sym_4519 h_step_44185 aux_sym_6526 fun u => Equiv.ofBijective (T u) (hT u)).1
  · rintro ⟨b, i, ι⟩
    have aux_sym_2202 : ∀ o, (∀ l, ((Z (b, l) o ι).val : ℤ) =
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) →
        matrixZmodDef_2 (q₂ * m) g (W b ι o) = c b ι (zmodDef_133 q₂ m (W b ι o)) →
        AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) =
          aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_4249.aux_sym_1256.aux_sym_1850 (aux_sym_3168 w q₂ m (q₂ * m) v Z U (b, i, ι))) o := by
      intro o hz h_step_6688
      have h_step_30432 : zmodDef_133 q₂ m (W b ι o) = fun l => U (b, l) o ι := by
        funext l
        exact MeasureZmodNs18.zmod_eq_lem_175 q₂ m _
      rw [h_step_30432] at h_step_6688
      have hX : aux_sym_3168 w q₂ m (q₂ * m) v Z U (b, i, ι) o =
          ((g.map (Int.cast : ℤ → ZMod (q₂ * m))).mulVec (W b ι o)) i := by
        rw [MatrixFinsetNs.aux_eq_lem_13610]
        rfl
      have hlift := congrFun (matrix_zmod_eq_lem_23 (q₂ * m) g (W b ι o)) i
      have aux_sym_1515 : aux_sym_4249.aux_sym_1256.aux_sym_1850 (aux_sym_3168 w q₂ m (q₂ * m) v Z U (b, i, ι)) o =
          (g.mulVec (aux_decl_938 (W b ι o)) - ((q₂ * m : ℕ) : ℤ) • matrixZmodDef_2 (q₂ * m) g (W b ι o)) i := by
        rw [← hlift]
        simp only [aux_sym_4249.aux_sym_1256.aux_sym_1850, aux_decl_938, hX]
      have h_step_7449 : ∀ l, ((W b ι o l).val : ℤ) = ((Z (b, l) o ι).val : ℤ) + (q₂ : ℤ) * ((U (b, l) o ι).val : ℤ) := by
        intro l
        simp only [W]
        rw [MeasureZmodNs18.eq_of_zmod_lem_86]
        push_cast
        ring
      simp only [aux_sym_4713, aux_sym_1515, h_step_6688, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, aux_decl_938, h_step_7449]
      have key := MeasureZmodNs18.zmod_sum_lem_5 (N := (P : ℕ) ^ n) (fun l => g i l) (fun l => ((Z (b, l) o ι).val : ℤ))
        (fun l => ((E₀ (b, l, ι) o).val : ℤ)) (fun l => ((U (b, l) o ι).val : ℤ))
        (fun l => ((Q₀ (b, l, ι) o : ℕ) : ℤ)) (fun l => E₀ (b, l, ι) o) (fun l => by simp) (fun l => hz l) (q₂ : ℤ)
        (((q₂ * m : ℕ) : ℤ) * c b ι (fun l => U (b, l) o ι) i)
      beta_reduce at key
      rw [key]
      congr 1
      show ((AuxNs829.matrixDef_314 r (v : ZMod ((P : ℕ) ^ n))).mulVec fun l => E₀ (b, l, ι) o) i = _
      rw [← MatrixFinsetNs.aux_eq_lem_13610]
      simp [Matrix.mulVec, dotProduct, g]
    have hsub : ∀ o, AuxNs829.aux_sym_8814 (v : ZMod ((P : ℕ) ^ n)) (fun l => E₀ (b, l, ι) o) i + ψ (b, i, ι) (fun x => U x o) ≠
          aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_4249.aux_sym_1256.aux_sym_1850 (aux_sym_3168 w q₂ m (q₂ * m) v Z U (b, i, ι))) o →
        (∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ∨
        matrixZmodDef_2 (q₂ * m) g (W b ι o) ≠ c b ι (zmodDef_133 q₂ m (W b ι o)) := by
      intro o h
      by_contra hc
      push Not at hc
      exact h (aux_sym_2202 o hc.1 hc.2)
    have h1 : (aux_sym_297 fun o => ∃ l, ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)) ≤
        ∑ _l : Fin (r + 1), (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ :=
      le_trans (MeasureZmodNs18.sum_le_lem_379 (fun l o => ((Z (b, l) o ι).val : ℤ) ≠
          ((E₀ (b, l, ι) o).val : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q₀ (b, l, ι) o : ℕ) : ℤ)))
        (Finset.sum_le_sum fun l _ => hpr (b, l, ι))
    have h2 := h_step_764 b ι
    refine le_trans (MeasureZmodNs18.aux_le_lem_8408 hsub) (le_trans (MeasureZmodNs18.aux_le_lem_9602 _ _) ?_)
    refine le_trans (add_le_add h1 h2) ?_
    have hr : (r : ℝ) + 1 ≤ S := by
      have hf := (h_step_12836 (b, i, ι)).1
      have h_step_12318 : (4 : ℝ) ^ r ≤ ((q₂ * m : ℕ) : ℝ) := by
        have aux_sym_1386 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.one_le
        have h_step_38790 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
        have h4 : (0 : ℝ) < 4 ^ r := by positivity
        push_cast
        nlinarith
      have aux_sym_5417 : (r : ℝ) * Real.log 4 ≤ S := by
        rw [← Real.log_pow]
        exact le_trans (Real.log_le_log (by positivity) h_step_12318) hf
      have h_step_2231 : (1.38 : ℝ) ≤ Real.log 4 := by
        have := Real.log_two_gt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith
    have aux_sym_2439 : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
    have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hS0 : (0 : ℝ) < S := by linarith
    have ha : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S⁻¹ ^ 80 := by
      rw [div_le_iff₀ aux_sym_2439, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have := h_step_34892 P hP
      push_cast
      linarith
    have hb : (4 : ℝ) ^ r / m ≤ S⁻¹ ^ 30 := by
      rw [div_le_iff₀ hm0, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have aux_sym_9449 : 0 < S⁻¹ := inv_pos.2 hS0
    have aux_sym_799 : S⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hS
    have hSt : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have e1 : ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S⁻¹ ^ 79 := by
      have ha' : (((P : ℕ) : ℝ) ^ n) / q₂ ≤ S⁻¹ ^ 80 := by exact_mod_cast ha
      calc ((r : ℝ) + 1) * ((((P : ℕ) : ℝ) ^ n) / q₂) ≤ S * S⁻¹ ^ 80 := by
            apply mul_le_mul hr ha' (by positivity) hS0.le
        _ = S⁻¹ ^ 79 := by rw [pow_succ, ← mul_assoc, mul_comm S, mul_assoc, hSt, mul_one]
    have e2 : 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m ≤ 4 * S⁻¹ ^ 28 := by
      have h_step_12771 : ((r : ℝ) + 1) ^ 2 ≤ S ^ 2 := by
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      calc 4 * ((r : ℝ) + 1) * (((r : ℝ) + 1) * 4 ^ r) / m = 4 * ((r : ℝ) + 1) ^ 2 * (4 ^ r / m) := by ring
        _ ≤ 4 * S ^ 2 * S⁻¹ ^ 30 := by
            apply mul_le_mul (by linarith) hb (by positivity) (by positivity)
        _ = 4 * S⁻¹ ^ 28 := by
            rw [show S⁻¹ ^ 30 = S⁻¹ ^ 2 * S⁻¹ ^ 28 by ring, ← mul_assoc, mul_assoc 4, ← mul_pow, hSt, one_pow,
              mul_one]
    have aux_sym_7858 : S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 := by
      have h_step_34948 : S⁻¹ ^ 59 ≤ 1 := pow_le_one₀ aux_sym_9449.le (by linarith)
      have h_step_41701 : 0 ≤ S⁻¹ ^ 20 := by positivity
      calc S⁻¹ ^ 79 + 4 * S⁻¹ ^ 28 = S⁻¹ ^ 20 * (S⁻¹ ^ 59 + 4 * S⁻¹ ^ 8) := by ring
        _ ≤ S⁻¹ ^ 20 * 1 := by
            apply mul_le_mul_of_nonneg_left _ h_step_41701
            have h_step_16810 : S⁻¹ ^ 59 ≤ S⁻¹ := pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
            have h_step_46257 : S⁻¹ ^ 8 ≤ S⁻¹ := pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
            linarith
        _ = S⁻¹ ^ 20 := mul_one _
    have aux_sym_755 : aux_sym_9833.aux_sym_358 S = S⁻¹ ^ 20 := rfl
    rw [aux_sym_755]
    linarith

end aux_sym_10207.AuxNs214.AuxNs5805.AuxNs1163
