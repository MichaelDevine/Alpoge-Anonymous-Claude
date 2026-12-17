import Proofs.Scheme.SchemeIntermediateFieldKaehler

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs5503

theorem aux_lem_23510 {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : AuxNs2477 O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem aux_iff_lem_1376 {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = aux_sym_5398 z) {f : Y.functionField} : AuxNs5534 z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ aux_sym_5398 z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [AuxNs5534, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : AuxStruct308} {K : Type} [Field K] [CharZero K] (φ : Φ.aux_sym_2892 K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem aux_decl_105 (hO : O.toSubring = aux_sym_5398 z) {f : Φ.K} (hf : f ∈ aux_sym_5398 (φ.i z)) :
    ∃ f', algHomDef_4 φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ AuxNs5534 (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (aux_sym_6007.fld_1574 φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (aux_iff_lem_1376 hO).symm.trans h3⟩

omit [CharZero K] in
theorem aux_eq_lem_5044 (hO : O.toSubring = aux_sym_5398 z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : AuxNs564 (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, algHomDef_4 φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => aux_decl_105 φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def AuxNs4576 (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.AuxNs215 (Φ.c (aux_sym_234 φ.q)) f e → algHomDef_4 φ.q f f' → algHomDef_4 φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    algHomDef_4 φ.q (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q)) κ ∧ (∀ f ∈ aux_sym_5398 z, ∃ e ∈ aux_sym_5398 z, d f = e * (κ * l)) ∧
      ∃ f ∈ aux_sym_5398 z, ∃ e, AuxNs5534 z e ∧ d f = e * (κ * l)

theorem aux_lem_4866 (hd : d ≠ 0) : ∃ l, AuxNs4576 φ d l := by
  obtain ⟨ϑ, aux_sym_4395⟩ := aux_sym_6007.fld_2780 _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun aux_sym_7933 => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (aux_sym_4395.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := aux_sym_6007.aux_sym_9771 K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := aux_sym_6007.fld_1381 _ K φ ϑ aux_sym_4395 z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', aux_sym_7933, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, aux_sym_5270, hκ, h, f, hf, e, he, h'⟩ := aux_sym_6007.fld_1381 _ K φ ϑ aux_sym_4395 z
    refine ⟨κ, aux_sym_5270, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem aux_sym_90 (h : φ.i z ∉ Set.range Φ.z) : aux_sym_234 φ.q ∉ Set.range Φ.z := fun m => by
  rw [(aux_sym_6007.fld_1574 φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem aux_sym_363 (x : φ.C.AuxStruct13) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (aux_sym_6007.fld_667 K φ.C).1]

omit [CharZero K] in
theorem aux_sym_243 {l f₀ : φ.C.field} (hl : AuxNs4576 φ d l) (h₀ : algHomDef_4 φ.q (Φ.f (aux_sym_234 φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : algHomDef_4 φ.q (u₀ * s) α)
    (hβ : algHomDef_4 φ.q (u₀ * Φ.aux_decl_95 (aux_sym_234 φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : algHomDef_4 φ.q f f')
    (ha : algHomDef_4 φ.q (u * s) a) (hb : algHomDef_4 φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (aux_sym_6007.fld_2580 _ (aux_sym_234 φ.q)).2.2.2 f (aux_sym_208 hf)
  obtain ⟨e', aux_sym_7719⟩ := ex m
  obtain rfl : g = e * Φ.c (aux_sym_234 φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((aux_iff_lem_6 h₀).1 n₀).1
  have key := aux_lem_392 (mul hα hb) (mul (pow (mul aux_sym_7719 h₀) Φ.k) (mul ha hβ)) (by
    simp only [AuxStruct323.aux_decl_95, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf aux_sym_7719, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = aux_sym_5398 z) {l f₀ κ a γ : φ.C.field} (h₀ : algHomDef_4 φ.q (Φ.f (aux_sym_234 φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : algHomDef_4 φ.q (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q)) κ) (aux_sym_5270 : κ ≠ 0) (ha : algHomDef_4 φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, algHomDef_4 φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, algHomDef_4 φ.q (u₀ * Φ.aux_decl_95 (aux_sym_234 φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (aux_sym_6713 : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : AuxNs2477 O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := aux_eq_lem_5044 φ hO hs
  obtain ⟨β, hβ, aux_sym_1920⟩ := aux_eq_lem_5044 φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => aux_lem_392 (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((aux_iff_lem_6 h₀).1 n₀).1
  have n₂ := ((aux_iff_lem_6 ha).1 a0).1
  have n₃ := (aux_sym_6007.fld_2580 Φ.toAuxStruct314 (aux_sym_234 φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    aux_lem_392 (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [AuxStruct323.aux_decl_95, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine aux_lem_23510 (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) aux_sym_6713 hγ (fun i => ?_) (fun j => ?_) mα aux_sym_1920
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero aux_sym_5270 n₀)))]
    linear_combination (e₂ j).symm

theorem aux_sym_4716 (Φ : AuxStruct308) (y : Φ.X) : ∃ g : Φ.K, AuxNs5534 y (g / Φ.f y) ∧
    (AuxNs5534 y g ∨ ∃ e e', Φ.AuxNs215 (Φ.c y) g (e * e') ∧ AuxNs5534 y e ∧ AuxNs5534 y e') := by
  have E := AuxNs2287 aux_sym_6007
  obtain ⟨ν, U, P, a, hU, h⟩ := AuxNs4174 aux_sym_6007 E (AuxNs3578 aux_sym_6007 (AuxNs1153 aux_sym_6007) E)
    Φ.toAuxStruct323
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [AuxStruct314.AuxNs215] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (aux_sym_6007.fld_2580 Φ.toAuxStruct314 y).1]

end AuxNs5503
open AuxNs5503

theorem aux_lem_21754 (_h : AuxStruct219) : derivationDef_129 := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := aux_lem_4866 φ hd
  obtain ⟨co, -, E⟩ := AuxNs2287 aux_sym_6007 Φ.toAuxStruct323
  have gen := (aux_sym_6007.fld_1574 φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (aux_iff_lem_6 h₀).2 ((E _).2.2 (aux_sym_90 φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (aux_sym_234 φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := aux_sym_288 hs
  obtain ⟨β₀, hβ₀, j₀, aux_sym_1391⟩ := aux_sym_288 hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, aux_sym_363 φ x, gen ▸ (aux_sym_6007.fld_2316 _ K φ).1 _, aux_sym_90 φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, aux_sym_1391⟩,
    fun u f g f' a b i j => aux_sym_243 φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have h_step_53953 : ∀ f, f ∈ aux_sym_5398 z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, aux_sym_5270, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, aux_sym_9440, aux_sym_692⟩ := aux_decl_105 φ hO (E (φ.i z)).1
  have sp : aux_sym_234 φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have aux_sym_1945 : AuxNs5534 (aux_sym_234 φ.q) (Φ.f (φ.i z) / Φ.f (aux_sym_234 φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((aux_iff_lem_6 (mul ha (aux_decl_130 h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ aux_sym_1945))
  obtain ⟨g, hg, hg'⟩ := aux_sym_4716 Φ (φ.i z)
  obtain ⟨w, hw, aux_sym_4542, aux_sym_6707⟩ := aux_decl_105 φ hO hg.2.1
  have aux_sym_3055 := aux_sym_6707.2 hg
  have aux_sym_6643 : w ≠ 0 := fun e => by simp [e] at aux_sym_3055
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((aux_iff_lem_6 ha).1 a0).1
  have aux_sym_9042 : algHomDef_4 φ.q g (w * a) := eg ▸ mul hw ha
  have aux_sym_4203 : O.valuation (w * a) = O.valuation a := by rw [map_mul, aux_sym_3055, one_mul]
  refine ⟨κ * l, w * a, mul_mem aux_sym_4542 aux_sym_9440, size φ hO h₀ n₀ hκ aux_sym_5270 ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero aux_sym_5270 hl.1) (mul_ne_zero aux_sym_6643 a0)) (by rw [map_div₀, map_div₀, aux_sym_4203]), fun f hf => ?_,
    ⟨f, (h_step_53953 f).1 hf, by rw [h₂, map_mul, (aux_iff_lem_1376 hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((h_step_53953 f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((h_step_53953 e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, aux_sym_2424⟩
    · obtain ⟨g', v, -, aux_sym_10248⟩ := aux_decl_105 φ hO u.2.1
      exact absurd (aux_lem_392 aux_sym_9042 v rfl ▸ aux_sym_10248.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := aux_decl_105 φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := aux_decl_105 φ hO aux_sym_2424.2.1
      rw [hl.2.1 g _ _ _ ?_ aux_sym_9042 (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 aux_sym_2424, one_mul, one_mul]
      rw [AuxStruct314.AuxNs215] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (aux_sym_6007.fld_2580 Φ.toAuxStruct314 _).1]
  · rw [aux_sym_4203, ((O.valuation_le_one_iff _).2 aux_sym_9440).lt_iff_ne, Ne, aux_sym_692, (E _).2, not_not]

end aux_sym_5167.AuxNs99.aux_sym_5586
