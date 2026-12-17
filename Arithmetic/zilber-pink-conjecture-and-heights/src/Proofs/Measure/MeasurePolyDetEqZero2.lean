module
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasurableMeasureIntegrable62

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
  rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul]
theorem aux_eq_lem_4703 (s : OnePoint K) (z : M.F) (x : aux_sym_8690 Λ M) : AuxNs4528.aux_sym_281 s z (aux_sym_6440.aux_sym_294 x) = aux_sym_8690.aux_sym_281 s z x :=
  aux_sym_6440.aux_eq_lem_6874 (aux_eq_zero_lem_596 s z) x
theorem eq_of_nnreal_lem_86 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : AuxNs4528 Λ M) :
    AuxNs4528.aux_sym_281 s z (a • ξ) = a * AuxNs4528.aux_sym_281 s z ξ :=
  aux_sym_6440.eq_of_nnreal_lem_50 (aux_eq_zero_lem_596 s z) a ξ

omit [Infinite K] in
def auxDef_9156 (c : AuxStruct209 M) (a : ℝ) (ha : 0 < a) : AuxStruct209 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem eq_of_nnreal_lem_92 (c : AuxStruct209 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (auxDef_9156 c a ha).auxDef_782 Λ f = a • c.auxDef_782 Λ f :=
  aux_sym_6440.ext (funext fun b => by
    simp only [AuxStruct209.auxDef_782, AuxNs639.aux_sym_1662, aux_sym_6440.aux_sym_10291 ha.ne']
    rfl)

omit [Infinite K] in
def auxDef_9313 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : AuxStruct209 M where
  step a := if a ≤ 0 then AuxNs4727.const ⊤ else if a ≤ 1 then 𝔟 else AuxNs4727.const ⊥
  fin := (toFinite ({AuxNs4727.const (⊤ : M.Sub Unit), 𝔟, AuxNs4727.const ⊥} : Set (AuxNs4727 M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(AuxNs4727.aux_eq_zero_lem_212 _).1, h, (AuxNs4727.aux_eq_zero_lem_212 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : AuxNs4727 M, 𝔠 ≤ AuxNs4727.const (⊤ : M.Sub Unit) := fun 𝔠 => AuxNs4727.aux_iff_lem_16.2 fun e => by
      rw [AuxNs4727.aux_eq_lem_15885]
      exact le_top
    have bot : ∀ 𝔠 : AuxNs4727 M, AuxNs4727.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => AuxNs4727.aux_iff_lem_16.2 fun e => by
      rw [AuxNs4727.aux_eq_lem_1469]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem aux_sym_6354 {f : ℕ} {𝔟 h_step_20252 : AuxNs4727 M} (e : 𝔟 = h_step_20252) (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    aux_sym_8690.gen Λ f 𝔟 h = aux_sym_8690.gen Λ f h_step_20252 h' := by subst e; rfl

theorem aux_eq_lem_3384 (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) (f : ℕ) :
    (auxDef_9313 𝔟 h).auxDef_782 Λ f = aux_sym_6440.aux_sym_294 (aux_sym_8690.gen Λ f 𝔟 h) := by
  have aux_sym_2745 : ∀ (S : M.Sub Unit) (hS : (AuxNs4727.const S).AuxNs586),
      aux_sym_8690.gen Λ f (AuxNs4727.const S) hS = aux_sym_8690.aux_sym_2745 Λ S :=
    fun S _ => aux_sym_8690.ext fun _ => AuxNs4727.aux_eq_lem_3140 S _
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [AuxStruct209.auxDef_782, AuxNs639.aux_sym_1662, aux_sym_6440.aux_sym_4019]
  split_ifs with h₀ h₁
  · rw [← aux_sym_8690.aux_eq_lem_1504, ← aux_sym_2745 _ (AuxNs4727.aux_eq_zero_lem_212 _).1]
    exact aux_sym_6354 (ite_eq_left h₀) _ _
  · exact aux_sym_6354 ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← aux_sym_8690.aux_eq_lem_16445, ← aux_sym_2745 _ (AuxNs4727.aux_eq_zero_lem_212 _).1]
    exact aux_sym_6354 ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : AuxStruct209 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem aux_sym_8781 (t : OnePoint K) : (aux_sym_439 t).det ≠ 0 := by
  rw [det_eq_lem_43]
  exact one_ne_zero

omit [Infinite K] in
private theorem aux_lt_lem_1297 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.aux_lt_lem_1298 f)

private theorem aux_sym_9200 (c : AuxStruct209 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.aux_sym_281 (aux_sym_439 (Λ.aux_sym_196 f s)) (Λ.Q f • z) = Λ.Q f * AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) := by
  rw [AuxStruct209.aux_eq_lem_4000, mul_div_cancel₀ _ (aux_lt_lem_1297 f).ne']

private theorem aux_eq_lem_11498 (c : AuxStruct209 M) (f : ℕ) : √(c.auxDef_7978 c) = aux_sym_2804 (c.auxDef_782 Λ f) := by
  rw [← AuxStruct209.aux_eq_lem_862 c c f, aux_sym_10020.aux_sym_2604, Real.sqrt_sq (aux_sym_6881 _)]

private theorem dist_eq_lem_59 : c.auxDef_8988 c' = dist (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) := by
  rw [AuxStruct209.auxDef_8988, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c c f, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c' c' f,
    ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) c c' f, aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_sym_2604, ← aux_sym_10020.dist_lem,
    Real.sqrt_sq dist_nonneg]

private theorem aux_eq_lem_2473 : c.aux_sym_347 (aux_sym_1536 (aux_sym_439 (Λ.aux_sym_196 f s))) = (c.auxDef_782 Λ f).aux_sym_347 s := by
  rw [AuxStruct209.aux_eq_lem_3806]
  rcases aux_sym_6708 (Λ.aux_sym_196 f s) with e | e
  · rw [e]
  · rw [e]
    refine aux_sym_6440.ext (funext fun a => ?_)
    simp only [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
    rw [← neg_one_smul K (aux_sym_283 _)]
    exact (c.step a).aux_eq_lem_6979 _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_nhds_lem_139 :
    Tendsto (fun v : OnePoint K => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 v))) cofinite
      (𝓝 (aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z) (c.auxDef_782 Λ f))) := by
  have lim : Tendsto (fun v => aux_sym_6129 z (c.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f v)))) cofinite
      (𝓝 (aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z) (c.auxDef_782 Λ f))) :=
    (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 Λ z) (c.auxDef_782 Λ f)).congr fun v => by
      rw [AuxNs4528.aux_eq_lem_12057, AuxStruct209.aux_eq_lem_3806]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.aux_sym_196 f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.aux_eq_lem_7907 f)
  obtain ⟨r, hr⟩ := c.tendsto_nhds_exists_lem_10 z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem aux_lem_31526 :
    AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) + aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z') (c.auxDef_782 Λ f) ≤
      AuxNs4528.aux_sym_281 s (z ⊞₂ z') (c.auxDef_782 Λ f) := by
  have hr : Tendsto (fun v => aux_sym_6129 (Λ.Q f • z') (c.aux_sym_347 (aux_sym_283 v))) cofinite
      (𝓝 (Λ.Q f * aux_sym_6129 (AuxNs4528.aux_sym_2745 Λ z') (c.auxDef_782 Λ f))) := by
    simpa only [aux_sym_10020.aux_sym_1725] using (tendsto_nhds_lem_139 c f z').const_mul (Λ.Q f : ℝ)
  have h := AuxStruct209.aux_le_lem_10053 (aux_sym_8781 (Λ.aux_sym_196 f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← aux_sym_10020.aux_sym_7451, aux_sym_9200, aux_sym_9200, ← mul_add] at h
  exact le_of_mul_le_mul_left h (aux_lt_lem_1297 f)

theorem aux_le_lem_9324 : AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) ≤ aux_sym_6129 z ((c.auxDef_782 Λ f).aux_sym_347 s) := by
  have h := AuxStruct209.aux_le_lem_9326 (aux_sym_8781 (Λ.aux_sym_196 f s)) c (Λ.Q f • z)
  rw [aux_sym_9200, aux_eq_lem_2473, aux_sym_10020.aux_sym_1725] at h
  exact le_of_mul_le_mul_left h (aux_lt_lem_1297 f)

theorem dist_le_lem_237 : (AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f)) -
    (AuxNs4528.aux_sym_281 s z (c'.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c'.auxDef_782 Λ f)) ≤
      dist z z' * dist (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) := by
  have h := AuxStruct209.dist_le_lem_66 (aux_sym_8781 (Λ.aux_sym_196 f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_10020.dist_eq_of_nnreal_lem, dist_eq_lem_59] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (aux_lt_lem_1297 f)

theorem dist_le_lem_349 :
    AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f) ≤ dist z z' * aux_sym_2804 (c.auxDef_782 Λ f) := by
  have h := AuxStruct209.dist_le_lem_345 (aux_sym_8781 (Λ.aux_sym_196 f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [aux_sym_9200, aux_sym_9200, aux_sym_10020.dist_eq_of_nnreal_lem, aux_eq_lem_11498] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (aux_lt_lem_1297 f)

theorem aux_lem_7982 : auxDef_7301 fun z => AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) := by
  intro x y t ht
  beta_reduce
  have h := AuxStruct209.aux_lem_17396 (aux_sym_8781 (Λ.aux_sym_196 f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← aux_sym_10020.aux_eq_lem_12994 _ _ _ ht, aux_sym_9200, aux_sym_9200, aux_sym_9200] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (aux_lt_lem_1297 f)

theorem dist_le_lem_242 : aux_sym_6129 (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) - √(dist z z' ^ 2 + aux_sym_2804 (c.auxDef_782 Λ f) ^ 2 -
    2 * (AuxNs4528.aux_sym_281 s z' (c.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f))) * aux_sym_2804 (c'.auxDef_782 Λ f) ≤
      AuxNs4528.aux_sym_281 s z' (c'.auxDef_782 Λ f) - AuxNs4528.aux_sym_281 s z (c'.auxDef_782 Λ f) := by
  have hQ := aux_lt_lem_1297 (Λ := Λ) f
  have h := AuxStruct209.aux_le_lem_8048 (aux_sym_8781 (Λ.aux_sym_196 f s)) (auxDef_9156 c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← AuxStruct209.aux_eq_lem_862 (Λ := Λ) _ _ f, ← AuxStruct209.aux_eq_lem_862 (Λ := Λ) _ _ f,
    aux_sym_9200, aux_sym_9200, aux_sym_9200, aux_sym_9200, eq_of_nnreal_lem_92 c (Λ.aux_lt_lem_1298 f), aux_sym_10020.aux_sym_1725,
    aux_sym_10020.aux_sym_2604, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.dist_eq_of_nnreal_lem, eq_of_nnreal_lem_86, eq_of_nnreal_lem_86, aux_eq_lem_11498 c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end AuxNs768
end aux_sym_10033
end aux_sym_4249
