import Proofs.Matrix.MatrixLinearMapRingHomEq5
import Proofs.NumberField.NumberFieldMatrixLinearMapIff
import Proofs.NumberField.NumberFieldMatrixLinearMap8
import Proofs.Matrix.MatrixLinearMapComplex17
import Proofs.Matrix.MatrixLinearMapRingHomEq6
import Proofs.NumberField.NumberFieldMatrixLinearMapDefs

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

theorem aux_sym_3254.aux_decl_3 (z : aux_sym_3254 X π W φ l) :
    ∃ c θ, aux_sym_6412 e W c ε θ ∧ ∀ γ : AuxNs181 K, aux_sym_10258 ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, aux_sym_2950.aux_decl_536 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ aux_sym_1701.AuxStruct291 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.aux_sym_8675
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : aux_sym_9092 n → aux_sym_4014), ∀ a, aux_sym_4578 W (aux_sym_152 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.aux_decl_264 s X.aux_sym_5355
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_413 ⟨s, X.aux_sym_5355.ex, y2⟩ 0
  have aux_sym_8407 := MvpolyMatrixNs52.aux_mem_lem_1292 two_ne_zero β
  generalize aux_sym_9366 β = b at aux_sym_8407 hβ
  have aux_sym_6713 : G b ≠ 0 := fun z => hβ (by simp [auxDef_10708, z])
  obtain ⟨c, θ, aux_sym_5355, h_step_28617⟩ : ∃ c θ, aux_sym_6412 e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.aux_sym_5355.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ aux_sym_6713]⟩, div_self aux_sym_6713⟩
  have c0 := left_ne_zero_of_mul (aux_ne_zero_lem_413 aux_sym_5355 0).choose_spec
  have t' : AuxNs5024 2 ε θ := AuxNs5024.aux_lem_51 e.injective (RingHom.id _) c0 (by
    convert aux_lem_20576 s two_ne_zero using 2
    exacts [aux_sym_5355.ex _, (aux_sym_5355.aux_sym_5344 _).symm])
  obtain ⟨R, r₁, r₂⟩ := prod_eq_of_matrix_linear_map_lem_2 iso s X.aux_sym_5355.sg
  refine ⟨c, θ, aux_sym_5355, fun γ ⟨f, k, aux_sym_5270, hk⟩ N aux_sym_3759 => ?_⟩
  have : Countable aux_sym_4014 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_4014).trans (by simp))
  obtain ⟨σ, hσ⟩ := AuxNs2092.K.aux_eq_lem_4319 e (e.comp (γ.1 : aux_sym_4014 →+* aux_sym_4014))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.aux_sym_8840 f
  have aux_sym_7933 := iso.ne
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [aux_sym_5952]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ aux_sym_1701.AuxStruct291 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ aux_sym_1701.AuxStruct291 _, U' a ∈ aux_sym_1701.AuxStruct291 _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have aux_sym_4847 := sum_prod_eq_of_finset_lem_25 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ aux_sym_1701.AuxStruct291 _ → ∀ a', J • a' ∈ aux_sym_1701.AuxStruct291 _ → γ.1 (ε (aux_sym_4960 a a')) = ε (aux_sym_4960 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), aux_sym_4847, aux_sym_4847, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := eq_of_linear_map_lem_2 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have aux_sym_1168 : ∀ x, ∃ a ∈ aux_sym_1701.AuxStruct291 n, aux_sym_152 a = aux_sym_5846 x := fun x =>
    (AuxNs4764.aux_eq_lem_13947 (aux_sym_6445.aux_lem_4014 x)).imp fun a k => ⟨AuxNs4764.aux_iff_lem_1106.2 ⟨x, k⟩, k⟩
  have aux_sym_10016 : 16 * l ∣ J := aux_sym_5952 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := aux_sym_9779.aux_sym_216 (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.aux_sym_5355.sg.aux_sym_5811).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := aux_ne_zero_lem_413 X.aux_sym_5355 0
      obtain ⟨a, ha⟩ := z.aux_sym_1139 fun _ => aux_sym_9366 β
      refine Function.ne_iff.2 ⟨aux_sym_152 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.aux_sym_5355.aux_sym_5344]
      intro o
      refine k ?_
      rw [auxDef_10708, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      rw [← q, ← aux_eq_lem_3454]
      refine (r₂ _ X.aux_sym_5355.sg.aux_sym_5811).2 _ fun i => ?_
      obtain ⟨y, p⟩ := AuxNs4764.aux_iff_lem_1106.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, aux_eq_lem_3454, mul_smul, p]
      exact aux_eq_lem_2802 X.aux_sym_5355.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      rw [← q, ← aux_eq_lem_3454]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((aux_sym_1701.AuxStruct291 _).comap (nsmulAddMonoidHom J)).map linearMapDef_117.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      obtain ⟨a, rfl⟩ := aux_eq_lem_9315 two_ne_zero a
      obtain ⟨y, p⟩ := AuxNs4764.aux_iff_lem_1106.1 (fx a (MvpolyMatrixNs52.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← aux_eq_lem_3454,
        ← aux_eq_lem_12072, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := aux_sym_1168 x
      obtain ⟨a', m', q'⟩ := aux_sym_1168 x'
      obtain ⟨a, rfl⟩ := aux_eq_lem_9315 m0 a
      rw [← q, ← q', ← aux_eq_lem_3454] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (AuxNs4764.aux_injective_lem_41 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := AuxNs4764.aux_iff_lem_1106.1 (aux_mem_lem_743 (a := a) fun w n => by
        obtain ⟨j, hj⟩ := MvpolyMatrixNs52.aux_lem_21247 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (MvpolyMatrixNs52.up aux_sym_10016 m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), MvpolyMatrixNs4.aux_eq_lem_5100 t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := eq_of_complex_lem_481 (r := (aux_sym_4960 a w : ℚ)) (by
          rw [← map_one e, ← u, aux_sym_5355.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, aux_eq_lem_3454, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, aux_sym_4578 X.Ω (R i (aux_sym_152 a))) = _ * ∏ i, F (R i (V' (aux_sym_152 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.aux_sym_5355.aux_sym_5344, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (aux_sym_152 a) (aux_sym_152 a'))) = ex (sym (V' (aux_sym_152 a)) (V' (aux_sym_152 a')))
      rw [hV, hV, aux_eq_lem_2617, aux_eq_lem_2617, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← aux_sym_5355.ex, ← aux_sym_5355.ex,
        hσ, sg a m a' m'])
    (fun x => (aux_sym_1168 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨aux_sym_9366 β, MvpolyMatrixNs52.up aux_sym_10016 (MvpolyMatrixNs52.aux_mem_lem_1292 m0 β), aux_eq_lem_12411 β⟩
  have key : ∀ a, J • a ∈ aux_sym_1701.AuxStruct291 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (aux_sym_4578 W (aux_sym_152 a)) = d' * aux_sym_4578 W (V' (aux_sym_152 a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, map_mul, hσ, ← mul_assoc] at this
  have aux_sym_5270 := key b (MvpolyMatrixNs52.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ aux_sym_10016) aux_sym_8407)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := eq_of_linear_map_lem_24 t' two_ne_zero fx aux_sym_8407
  rw [aux_sym_2416, t'.aux_sym_5201 b w aux_sym_3055, aux_sym_9490, h_step_28617, one_mul, map_one, map_one, mul_one, mul_one] at aux_sym_5270
  have up : ∀ {a : aux_sym_9092 n}, N • a ∈ aux_sym_1701.AuxStruct291 _ → J • a ∈ aux_sym_1701.AuxStruct291 _ := MvpolyMatrixNs52.up (aux_sym_5952 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), aux_sym_5270]

end aux_sym_4240.aux_sym_7528

end
