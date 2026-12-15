import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace MatrixLinearValueNs

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def valDef_20 (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem val_iff_lem_334 (f : F) : valDef_20 σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (val_iff_lem_466 V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem matrix_linear_iff_lem_262 (a b : (V.comap (σ : F →+* F)).ValueGroup) : valDef_20 σ V a ≤ valDef_20 σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [val_iff_lem_334, val_iff_lem_334]
  exact (val_iff_lem_416 V (σ : F →+* F) f g).symm

theorem mono_iff_lem_2 : Monotone (valDef_20 σ V) := fun _ _ h => (matrix_linear_iff_lem_262 σ V _ _).2 h

theorem matrix_linear_iff_lem_250 {a b : (V.comap (σ : F →+* F)).ValueGroup} : valDef_20 σ V a = valDef_20 σ V b ↔ a = b := by
  simp only [le_antisymm_iff, matrix_linear_iff_lem_262]

theorem matrix_linear_eq_lem_3478 (a b : (V.comap (σ : F →+* F)).ValueGroup) : valDef_20 σ V (a * b) = valDef_20 σ V a * valDef_20 σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, val_iff_lem_334, val_iff_lem_334, val_iff_lem_334, map_mul, map_mul]

theorem val_eq_zero_lem_12 : valDef_20 σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, val_iff_lem_334, map_zero, map_zero]

theorem val_eq_lem_366 : valDef_20 σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, val_iff_lem_334, map_one, map_one]

theorem abs_eq_lem_534 (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : valDef_20 σ V (a ^ n) = valDef_20 σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_eq_lem_366]
  | succ n ih => rw [pow_succ, matrix_linear_eq_lem_3478, ih, pow_succ]

theorem matrix_linear_eq_lem_13608 (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    valDef_20 σ V (max a b) = max (valDef_20 σ V a) (valDef_20 σ V b) :=
  (mono_iff_lem_2 σ V).map_max

theorem matrix_linear_eq_lem_9168 {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    valDef_20 σ V (s.sup g) = s.sup fun i => valDef_20 σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (matrix_linear_eq_lem_13608 σ V) (by simp only [bot_eq_zero, val_eq_zero_lem_12])

end Value

section Span

theorem submodule_subset_lem_2 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem submodule_eq_lem_116 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact submodule_subset_lem_2 f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact submodule_subset_lem_2 f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : CoreArithmeticValuesNs2 Ω F F)

def matrixLinearDef_118 (ρ : ℕ) : IsMultiplicativeSpectrumPoint F ρ →+ IsMultiplicativeSpectrumPoint F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def absSchemeDef : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def matrixLinearDef_974 (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def matrixLinearDef_278 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem matrix_linear_eq_lem_4756 {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : IsMultiplicativeSpectrumPoint F ρ) :
    matrixLinearDef_118 j ρ (c • g) = matrixLinearDef_278 j V c • matrixLinearDef_118 j ρ g := by
  ext i <;> simp [matrixLinearDef_118, matrixLinearDef_278, Algebra.smul_def]

theorem matrix_linear_eq_lem_7128 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    absSchemeDef j (c • g) = matrixLinearDef_278 j V c • absSchemeDef j g := by
  ext <;> simp [absSchemeDef, matrixLinearDef_278, Algebra.smul_def]

def IsMatrixLinearEqPred980 (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem matrix_linear_eq_lem_6416 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : matrixLinearDef_974 τ ρ (c • v) = IsMatrixLinearEqPred980 τ h c • matrixLinearDef_974 τ ρ v := by
  ext i; simp [matrixLinearDef_974, IsMatrixLinearEqPred980, Subring.smul_def]

theorem submodule_iff_lem_110 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := submodule_subset_lem_2 (IsMatrixLinearEqPred980 τ.symm h') (matrixLinearDef_974 τ.symm ρ) (matrix_linear_eq_lem_6416 τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [matrixLinearDef_974, Set.image_image, e] using this
  · intro hw
    exact submodule_subset_lem_2 (IsMatrixLinearEqPred980 τ h) (matrixLinearDef_974 τ ρ) (matrix_linear_eq_lem_6416 τ h) A ⟨w, hw, rfl⟩

end Maps

section h_step_hyp_33996

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : CoreArithmeticValuesNs2 Ω F F}

theorem matrix_linear_eq_lem_11406 (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    (sum_eq_lem_1098 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := by
  simp only [sum_eq_lem_1098, Finset.coe_image, Set.image_image]; rfl

theorem matrix_linear_eq_lem_11996 (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    (subsetLogPrice (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) : Set (IsMultiplicativeSpectrumPoint F ρ)) = matrixLinearDef_118 j ρ '' (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) := by
  simp only [subsetLogPrice, Finset.coe_image, Set.image_image]; rfl

theorem matrix_linear_iff_lem_244 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (MatrixLinearBaseNs Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ core_arithmetic_mem_lem_4 b (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) ↔ v ∈ core_arithmetic_mem_lem_4 b' d := by
  have e : ∀ i : MatrixLinearBaseNs Ω F ρ, (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [MatrixLinearBaseNs.matrix_linear_eq_lem_120]
  simp only [core_arithmetic_mem_lem_4, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, matrix_linear_eq_lem_11406, submodule_iff_lem_110 j.τ h]

theorem abs_eq_lem_4 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    core_arithmetic_mem_lem_4 b (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) = (j.τ ∘ ·) '' core_arithmetic_mem_lem_4 b' d := by
  ext v
  constructor
  · intro core_arithmetic_eq_lem_15176
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (matrix_linear_iff_lem_244 h d _).1 (by rw [e]; exact core_arithmetic_eq_lem_15176), e⟩
  · rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact (matrix_linear_iff_lem_244 h d v).2 core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_lem_12848 (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem matrix_linear_eq_of_matrix_lem_178 (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (h_step_hyp_60028 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, h_step_hyp_60028]

variable (j) in
theorem matrix_linear_eq_lem_12692 (V : ValuationSubring F) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    mvpoly_poly_ideal_mem_lem_34 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V = valDef_20 j.σ V (mvpoly_poly_ideal_mem_lem_34 d (V.comap (j.σ : F →+* F))) := by
  rw [mvpoly_poly_ideal_mem_lem_34, mvpoly_poly_ideal_mem_lem_34, matrix_linear_eq_lem_9168, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (val_iff_lem_334 _ _ _).symm

variable (j) in
theorem matrix_linear_eq_lem_10968 (V : ValuationSubring F) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    sumDef_8 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V = valDef_20 j.σ V (sumDef_8 d (V.comap (j.σ : F →+* F))) := by
  rw [sumDef_8, sumDef_8, matrix_linear_eq_lem_9168, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (val_iff_lem_334 _ _ _).symm

theorem inj_card_abs_le_lem (hj : E.ArtinGaloisNs22 L t j) (V : ValuationSubring F) :
    absDef_436 t E V = valDef_20 j.σ V (absDef_436 t E (V.comap (j.σ : F →+* F))) := by
  rw [absDef_436, absDef_436, abs_eq_lem_534, matrix_linear_eq_lem_13608, val_eq_lem_366, val_iff_lem_334, j.comm, hj.base]

theorem val_eq_lem_206 (hj : E.ArtinGaloisNs22 L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = valDef_20 j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [matrix_linear_eq_lem_9168]
  exact Finset.sup_congr rfl fun q hq => by rw [val_iff_lem_334, hj.l q hq]

theorem matrix_linear_eq_lem_14054 (hj : E.ArtinGaloisNs22 L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.complexAnalyticDef_2 V i = j.σ (E.complexAnalyticDef_2 (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.complexAnalyticDef_2, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem matrix_linear_prop_lem_2472 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : MatrixLinearNs622 b V) : MatrixLinearNs622 b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end h_step_hyp_33996

section CombinatoricsGraphNs704

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : CoreArithmeticValuesNs2 Ω F F}

theorem matrix_linear_lt_lem_106 {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : matrixLinearDef_118 j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [matrixLinearDef_118, up, j.comm]

theorem matrix_linear_prop_lem_452 (hj : E.ArtinGaloisNs22 L t j) {n : ℕ} {d : Finset (MatrixLinearBaseNs Ω F ρ)} (h : ConvexMeasureNs1540 E n d) :
    ConvexMeasureNs1540 E n (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [MatrixLinearBaseNs.matrix_linear_eq_lem_120] using hc⟩
  · rw [matrix_linear_eq_lem_11406, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), matrixLinearDef_974 j.τ ρ (c • m) = j.τ c • matrixLinearDef_974 j.τ ρ m := fun c m => by
      ext; simp [matrixLinearDef_974]
    have e : matrixLinearDef_974 j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [matrixLinearDef_974]
    exact submodule_subset_lem_2 (fun c : Ω => j.τ c) (matrixLinearDef_974 j.τ ρ) hT (sum_eq_lem_1098 d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [matrix_linear_eq_lem_12692, val_eq_lem_206 hj, ← abs_eq_lem_534, ← abs_eq_lem_534, h1]
    · rw [matrix_linear_eq_lem_10968, val_eq_lem_206 hj, ← abs_eq_lem_534, ← abs_eq_lem_534, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (matrix_linear_iff_lem_262 j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [val_iff_lem_334, ← matrix_linear_eq_lem_12692] at this
      simpa [MatrixLinearBaseNs.matrix_linear_eq_lem_120, matrix_linear_eq_lem_14054 hj V k, map_sub, map_mul] using this

theorem matrix_linear_prop_lem_1824 (hj : E.ArtinGaloisNs22 L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F} (hF : ConvexMeasureNs1206 t E b' d (V.comap (j.σ : F →+* F))) :
    ConvexMeasureNs1206 t E b (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, mvpoly_poly_submodule_exists_lem_6⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (matrix_linear_iff_lem_244 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [matrix_linear_eq_lem_11406]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← val_iff_lem_334, hvu, matrix_linear_eq_lem_12692]
  · rw [matrix_linear_eq_lem_11996, submodule_eq_lem_116 (matrixLinearDef_278 j V) (matrixLinearDef_118 j ρ) (matrix_linear_eq_lem_4756 j V) mvpoly_poly_submodule_exists_lem_6, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, abs_eq_lem_4 h d, Set.image_image]
    simp only [matrix_linear_lt_lem_106, map_div₀]
    rfl
  · have := congrArg (valDef_20 j.σ V) heq
    rw [matrix_linear_eq_lem_3478, matrix_linear_eq_lem_3478, abs_eq_lem_534, abs_eq_lem_534, val_iff_lem_334, val_iff_lem_334, ← inj_card_abs_le_lem hj, ← val_eq_lem_206 hj, map_mul] at this
    exact this

theorem matrix_linear_lt_lem_166 (hj : E.ArtinGaloisNs22 L t j) (g : IsMultiplicativeSpectrumPoint F ρ) : rho E.κ (matrixLinearDef_118 j ρ g) = absSchemeDef j (rho E.κ g) := by
  ext <;> simp [rho, matrixLinearDef_118, absSchemeDef, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem matrix_linear_eq_lem_10812 (hj : E.ArtinGaloisNs22 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    absSchemeDef j (s • matrixDef_2 E.a E.X.D f) = j.σ s • matrixDef_2 E.a E.X.D (j.σ f) := by
  ext <;> simp [absSchemeDef, matrixDef_2, hj.a, hD, map_div₀]

theorem matrix_linear_prop_lem_1344 (hj : E.ArtinGaloisNs22 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (MatrixLinearBaseNs Ω F ρ)}
    {V : ValuationSubring F} (hL : IsSubmoduleAbsExistsPred42 E d (V.comap (j.σ : F →+* F))) : IsSubmoduleAbsExistsPred42 E (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := submodule_subset_lem_2 (matrixLinearDef_278 j V) (absSchemeDef j) (matrix_linear_eq_lem_7128 j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j i₀).g = matrixLinearDef_118 j ρ i₀.g := rfl
  rw [e, matrix_linear_lt_lem_166 hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', matrix_linear_eq_lem_10812 hj hD _ _⟩

theorem matrix_linear_prop_lem_338 (hj : E.ArtinGaloisNs22 L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : ArtinGaloisDefsNs6 L t}
    (hm : b.ConvexMeasureNs1152 j.τ b') {n : ℕ} {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hF : PolynomialRingsNs232 L t E n b'.1 d) :
    PolynomialRingsNs232 L t E n b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨matrix_linear_prop_lem_452 hj hF.adm, fun V hV => matrix_linear_prop_lem_1824 hj h (hF.coreArithmeticDef_826 _ (matrix_linear_prop_lem_2472 h hV)),
    fun V hV => matrix_linear_prop_lem_1344 hj hD (hF.log _ (matrix_linear_prop_lem_2472 h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.prop_fld_1032
  refine ⟨c, ?_⟩
  rw [abs_eq_lem_4 h]
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have := hc v core_arithmetic_eq_lem_15176
  rw [h, map_mul, map_sub, hj.base, hj.const, ← matrix_linear_eq_lem_12848 j.τ _ _ hj.κ] at this
  exact this

theorem matrix_linear_prop_lem_2590 (hj : E.ArtinGaloisNs22 L t j) {b b' : ArtinGaloisDefsNs6 L t} (hm : b.ConvexMeasureNs1152 j.τ b') {d : Finset (MatrixLinearBaseNs Ω F ρ)}
    {z y : ℝ} (hP : IsSubmoduleMatrixDetExistsPred4 E b'.1 d z y) : IsSubmoduleMatrixDetExistsPred4 E b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have diff_det_eq_of_matrix_lem_6 : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(matrix_linear_iff_lem_244 h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [abs_eq_lem_4 h]
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, submodule_iff_lem_110 j.τ h]
    exact h1 v core_arithmetic_eq_lem_15176
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, matrix_linear_eq_of_matrix_lem_178 j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [diff_det_eq_of_matrix_lem_6]
    exact (map_ne_zero _).2 h3
  · rw [diff_det_eq_of_matrix_lem_6, diff_det_eq_of_matrix_lem_6, ← h, ← h]
    exact h4

end CombinatoricsGraphNs704

end MatrixLinearValueNs

open MatrixLinearValueNs in
theorem matrix_linear_eq_lem_4878 : IsArtinGaloisEqPred1134 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.val_fld_1538 Ω F E.X j hj.x).1
  exact ⟨matrix_linear_prop_lem_338 hj hD hm, fun z y hP => matrix_linear_prop_lem_2590 hj hm hP⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
