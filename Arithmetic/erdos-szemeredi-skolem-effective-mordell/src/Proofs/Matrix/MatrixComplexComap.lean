import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def AuxNs1177 (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem aux_eq_lem_6472 {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (aux_sym_5846 l) x = n) : ∃ l, x = aux_sym_5846 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, aux_sym_5846, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, aux_sym_5846, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem aux_mem_lem_141 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = aux_sym_5846 l) {x : V ν}
    (h : ∀ b, AuxNs1177 Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := aux_eq_lem_6472 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ aux_sym_6445.aux_eq_lem_5543 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' aux_sym_5846 aux_sym_6445.aux_lem_8507)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (aux_sym_5846 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, aux_sym_5846, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem aux_lem_17919 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = aux_sym_5846 l) (b : aux_sym_6119 ν 2) :
    AuxNs1177 Λ ((16 : ℝ) • aux_sym_283 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [aux_sym_6445.aux_sym_10726, smul_smul, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_5543]
  generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem AuxNs1177.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : AuxNs1177 Λ b) (h' : AuxNs1177 Λ b') : AuxNs1177 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [aux_sym_6445.aux_eq_lem_12285, e, e', Int.cast_add]⟩

theorem mem_of_matrix_complex_lem_18 {Ω : Matrix ν ν ℂ} (h : aux_sym_4990 Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = aux_sym_5846 l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, AuxNs1177 Λ ((16 : ℝ) • t) →
      aux_sym_79 1 t (aux_sym_4578 Ω) ((16 : ℝ) • a) = c * aux_sym_79 1 t (aux_sym_4578 Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.aux_lem_494 (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [AuxNs2092.K.aux_sym_317, e, Pi.smul_apply, smul_eq_mul] using k _ (aux_lem_17919 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + aux_sym_5846 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, aux_sym_6445.aux_eq_lem_10001]
    norm_num
  have key (t) (ht : AuxNs1177 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (aux_sym_5846 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (aux_sym_5846 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.aux_ne_zero_lem_1108 even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + aux_sym_283 b) (smul_add (16 : ℝ) t _ ▸ ht.add (aux_lem_17919 hΛ b))
    have h₂ : aux_sym_79 1 (t + aux_sym_283 b) (aux_sym_4578 Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _) fun z => hb (by
      simp [AuxNs2092.K.aux_sym_317, aux_sym_79, smul_smul, add_assoc, z])
    rw [e', complex_eq_lem_250 h, mul_left_inj' h₂] at h₁
    rw [← h₁, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_sym_10726, aux_sym_6445.aux_eq_lem_6377 _ _ (_⁻¹), aux_sym_6445.aux_eq_lem_10001, aux_sym_6445.aux_eq_lem_9227 (aux_sym_5846 _), aux_sym_6445.aux_eq_lem_5543]
    generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (aux_sym_6445.eq_of_complex_lem_13 n ?_).symm
    push_cast
    ring
  refine aux_mem_lem_141 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (aux_sym_6445.aux_ne_zero_lem_866 _))] at h₁
  obtain ⟨n, hn⟩ := eq_of_complex_lem_481 (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, inv_mul_cancel_left₀ (by norm_num)]

end AuxNs4304
