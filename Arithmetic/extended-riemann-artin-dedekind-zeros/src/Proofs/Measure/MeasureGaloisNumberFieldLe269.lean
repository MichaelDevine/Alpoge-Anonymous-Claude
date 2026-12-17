module

public import Proofs.Metric.ZmodPrimeDist30
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.ZMod.ZmodLe2
public import Proofs.Metric.ZmodPrimeDistLe13
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.General.NnrealListEq

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_zmod_le_lem_2 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → aux_sym_1797 → aux_sym_8728 w.D q₁) {T : aux_sym_1797 → Θ} (hU : AuxNs2909 (aux_sym_352 (fun o x => X x o) T))
    (hH : H (aux_sym_352 (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → aux_sym_788)
    (hB : ∀ l, (B l).Is (aux_sym_352 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).auxDef_7216 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → aux_sym_1797 → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.algHomDef_175 1 (X x)) ∧
      AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, AuxNs5949 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (nnrealListDef (w.A.res P) B ϱ (w.aux_sym_345.aux_decl_413 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.aux_sym_345.aux_decl_413 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have h_step_48765 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have aux_sym_1714 : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) h_step_48765
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, h_step_7463, hX⟩ := zmod_le_lem_4 (ι := Fin (r + 1) × ν) (D := w.D) (m := m) aux_sym_1714 hU
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  let h_step_27860 : aux_sym_8728 w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => h_step_27860 (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb h_step_7463.aux_decl_90.aux_decl_90 using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
    have hsub : ∀ o, h_step_27860 (F₀ α o) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_21084 : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F₀ α o) τ' = _
      rw [h_step_21084, hrd]
      simp only [sumDef_37, aux_sym_6104, AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc aux_sym_297 (fun o => h_step_27860 (F₀ α o) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o))
        ≤ aux_sym_297 (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, aux_sym_297 (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := MeasureGaloisNs73.sum_le_lem_240 _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let aux_sym_8653 : (Fin (r + 1) × ν → aux_sym_8728 w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => h_step_27860).trans (Equiv.curry _ _ _).symm
    have h := aux_sym_1069.aux_lem_17925 h_step_7463 ((aux_sym_8653.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ h_step_1873 h_step_2350 u φ hφ
    have h_step_14909 : ∀ E : aux_sym_1797 → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.aux_sym_345.aux_decl_413 P n A (fun i o => E o i) = (w.aux_sym_345.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A E) := by
      intro E
      simp only [aux_sym_9833.AuxNs1686.aux_decl_413, aux_sym_9833.Cone.aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
      congr 1
      funext i
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (aux_sym_352 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → aux_sym_8728 w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := h_step_14909 fun o i =>
      (u i : ZMod m) * h_step_27860 (F₀ i.1 o) i.2 + φ i (T o) (fun j => h_step_27860 (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := h_step_14909 fun o i => h_step_27860 (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← NnrealListNs.eq_of_nnreal_lem_380 (w.aux_sym_345.core P) B hB hL, (w.aux_sym_345.core P).aux_lem_6748.dist_eq]
    exact zmod_dist_le_of_nnreal_lem_10 (w.aux_sym_345.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q h_step_7463 hX h_step_27860 A hA ϱ h_step_1873 h_step_2350 u φ hφ

end aux_sym_10207.AuxNs214
