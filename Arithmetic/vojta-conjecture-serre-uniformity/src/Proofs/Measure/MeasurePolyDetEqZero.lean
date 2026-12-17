module

public import Proofs.Measure.MeasurePolyTendsto3
public import Proofs.Measure.MeasurableMeasureIntegrable

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs768

theorem aux_eq_zero_lem_596 (s : OnePoint K) (z : M.F) : aux_sym_8690.aux_sym_281 s z (⊥ : aux_sym_8690 Λ M) = 0 := by
  rw [← aux_sym_8690.aux_eq_lem_16445, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]
theorem aux_eq_lem_6729 (s : OnePoint K) (z : M.F) : aux_sym_8690.aux_sym_281 s z (⊤ : aux_sym_8690 Λ M) = z.aux_sym_181 := by
  rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
theorem aux_eq_lem_4703 (s : OnePoint K) (z : M.F) (x : aux_sym_8690 Λ M) : AuxNs4528.aux_sym_281 s z (aux_sym_6440.aux_sym_294 x) = aux_sym_8690.aux_sym_281 s z x :=
  aux_sym_6440.aux_eq_lem_6874 (aux_eq_zero_lem_596 s z) x
theorem eq_of_nnreal_lem_86 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : AuxNs4528 Λ M) : AuxNs4528.aux_sym_281 s z (a • ξ) = a * AuxNs4528.aux_sym_281 s z ξ :=
  aux_sym_6440.eq_of_nnreal_lem_50 (aux_eq_zero_lem_596 s z) a ξ

omit [Infinite K] in
def auxDef_9156 (c : AuxStruct209 M) (a : ℝ) (ha : 0 < a) : AuxStruct209 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem eq_of_nnreal_lem_92 (c : AuxStruct209 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (auxDef_9156 c a ha).auxDef_782 Λ f = a • c.auxDef_782 Λ f :=
  aux_sym_6440.ext (funext fun b => (aux_sym_6440.aux_sym_10291 ha.ne' (c.auxDef_782 Λ f) b).symm)

omit [Infinite K] in
def auxDef_9313 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : AuxStruct209 M where
  step a := if a ≤ 0 then AuxNs4727.const ⊤ else if a ≤ 1 then 𝔟 else AuxNs4727.const ⊥
  fin := (toFinite {AuxNs4727.const ⊤, 𝔟, AuxNs4727.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(AuxNs4727.aux_eq_zero_lem_212 _).1, h, (AuxNs4727.aux_eq_zero_lem_212 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : AuxNs4727 M, 𝔠 ≤ AuxNs4727.const ⊤ := fun 𝔠 e => le_top.trans (AuxNs4727.aux_eq_lem_15885 e).ge
    have bot : ∀ 𝔠 : AuxNs4727 M, AuxNs4727.const ⊥ ≤ 𝔠 := fun 𝔠 e => (AuxNs4727.aux_eq_lem_1469 e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem aux_eq_lem_3384 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) (f : ℕ) :
    (auxDef_9313 𝔟 h).auxDef_782 Λ f = aux_sym_6440.aux_sym_294 (aux_sym_8690.gen Λ f 𝔟 h) := by
  refine AuxNs4528.aux_eq_lem_763 _ _ fun s => aux_sym_6440.ext (funext fun a => ?_)
  change AuxNs4727.aux_sym_347 (if a ≤ 0 then AuxNs4727.const ⊤ else if a ≤ 1 then 𝔟 else AuxNs4727.const ⊥) _ =
    ((aux_sym_6440.aux_sym_294 (aux_sym_8690.gen Λ f 𝔟 h)).step a).1 s
  rw [aux_sym_6440.aux_sym_4019]
  split_ifs
  exacts [(AuxNs4727.aux_eq_lem_3140 ..).trans (aux_sym_8690.aux_eq_lem_975 s).symm, rfl, (AuxNs4727.aux_eq_lem_3140 ..).trans (aux_sym_8690.aux_eq_lem_6889 s).symm]

variable (c c' : AuxStruct209 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem aux_sym_8781 : (aux_sym_439 s).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
omit [Infinite K] in
private theorem aux_lt_lem_1298 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.aux_lt_lem_1298 f)

private theorem aux_sym_9200 : c.aux_sym_281 (aux_sym_439 (Λ.aux_sym_196 f s)) (Λ.Q f • z) = Λ.Q f * AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) := by
  rw [AuxStruct209.aux_eq_lem_4000, mul_div_cancel₀ _ (aux_lt_lem_1298 f).ne']

private theorem aux_eq_lem_11498 : √(c.auxDef_7978 c) = aux_sym_2804 (c.auxDef_782 Λ f) := by
  rw [← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c c f, aux_sym_2604, Real.sqrt_sq (aux_sym_6881 _)]

private theorem dist_eq_lem_59 : c.auxDef_8988 c' = dist (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) := by
  rw [AuxStruct209.auxDef_8988, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c c f, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c' c' f,
    ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c c' f, aux_sym_2604, aux_sym_2604, ← dist_lem, Real.sqrt_sq dist_nonneg]

private theorem aux_eq_lem_2473 : c.aux_sym_347 (aux_sym_1536 (aux_sym_439 (Λ.aux_sym_196 f s))) = (c.auxDef_782 Λ f).aux_sym_347 s := by
  rw [AuxStruct209.aux_eq_lem_3806]
  rcases aux_sym_6708 (Λ.aux_sym_196 f s) with e | e
  · rw [e]
  · refine aux_sym_6440.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).aux_eq_lem_6979 _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_nhds_lem_139 :
    Tendsto (fun v : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 v))) cofinite (𝓝 (aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z) (c.auxDef_782 Λ f))) := by
  have := (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 Λ z) (c.auxDef_782 Λ f)).comp
    (Function.LeftInverse.injective (Λ.aux_eq_lem_7641 f)).tendsto_cofinite
  simpa only [Function.comp_def, AuxNs4528.aux_eq_lem_12057, AuxStruct209.aux_eq_lem_3806, Λ.aux_eq_lem_7641] using this

theorem aux_lem_31526 : AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) + aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z') (c.auxDef_782 Λ f) ≤ AuxNs4528.aux_sym_281 s (z ⊞₂ z') (c.auxDef_782 Λ f) := by
  have := c.aux_le_lem_10053 (aux_sym_8781 (Λ.aux_sym_196 f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_nhds_lem_139 (Λ := Λ) c f _)
  rw [← aux_sym_7451, aux_sym_9200, aux_sym_9200, AuxNs4528.eq_of_nnreal_lem_331, aux_sym_1725, ← mul_add] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

theorem aux_le_lem_9324 : AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) ≤ aux_sym_6129 z ((c.auxDef_782 Λ f).aux_sym_347 s) := by
  have := c.aux_le_lem_9326 (aux_sym_8781 (Λ.aux_sym_196 f s)) (Λ.Q f • z)
  rw [aux_sym_9200, aux_eq_lem_2473, aux_sym_1725] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

theorem dist_le_lem_237 : (AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f)) -
    (AuxNs4528.aux_sym_281 s z (c'.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c'.auxDef_782 Λ f)) ≤ dist z z' * dist (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) := by
  have := c.dist_le_lem_66 (aux_sym_8781 (Λ.aux_sym_196 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_10020.dist_eq_of_nnreal_lem, dist_eq_lem_59 (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

theorem dist_le_lem_349 : AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f) ≤ dist z z' * aux_sym_2804 (c.auxDef_782 Λ f) := by
  have := c.dist_le_lem_345 (aux_sym_8781 (Λ.aux_sym_196 f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [aux_sym_9200, aux_sym_9200, aux_sym_10020.dist_eq_of_nnreal_lem, aux_eq_lem_11498 (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

theorem aux_lem_7982 : auxDef_7301 fun z => AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) := fun z z' t ht => by
  have := c.aux_lem_17396 (aux_sym_8781 (Λ.aux_sym_196 f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← aux_sym_10020.aux_eq_lem_12994 _ _ _ ht, aux_sym_9200, aux_sym_9200, aux_sym_9200, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

theorem dist_le_lem_242 : aux_sym_6129 (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) - √(dist z z' ^ 2 + aux_sym_2804 (c.auxDef_782 Λ f) ^ 2 -
    2 * (AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f))) * aux_sym_2804 (c'.auxDef_782 Λ f) ≤
      AuxNs4528.aux_sym_281 s z' (c'.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z (c'.auxDef_782 Λ f) := by
  have := (auxDef_9156 c (Λ.Q f) (Λ.aux_lt_lem_1298 f)).aux_le_lem_8048 (aux_sym_8781 (Λ.aux_sym_196 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_eq_lem_11498 (Λ := Λ) c' f, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) _ _ f,
    ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) _ _ f, eq_of_nnreal_lem_92 c (Λ.aux_lt_lem_1298 f), eq_of_nnreal_lem_86, eq_of_nnreal_lem_86, aux_sym_2604, aux_eq_lem_14871,
    aux_sym_1725, aux_sym_10020.dist_eq_of_nnreal_lem] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (aux_lt_lem_1298 (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (aux_lt_lem_1298 f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (aux_lt_lem_1298 f)

end AuxNs768
end aux_sym_10033
end aux_sym_4249
