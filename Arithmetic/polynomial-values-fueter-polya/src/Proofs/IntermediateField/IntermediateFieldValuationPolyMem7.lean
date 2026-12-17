module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
namespace AuxNs6340

open Polynomial IntermediateField Module AuxNs3019.AuxNs6255

variable {K : Type} [Field K] [Algebra ℚ K]

theorem aux_sym_8037 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} (ha : a ∈ O)
    (g : ℚ[X]) : aeval a g ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO _) (O.pow_mem ha _)

theorem eval₂_mem {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a b : K} (ha : a ∈ O)
    (hb : b ∈ O) (S : ℚ[X][X]) : S.eval₂ (aeval a : ℚ[X] →ₐ[ℚ] K).toRingHom b ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => O.mul_mem _ _ (aux_sym_8037 hO ha _) (O.pow_mem hb _)

omit [Algebra ℚ K] in
theorem aux_lt_lem_218 {O : ValuationSubring K} {z : K} (hz : z⁻¹ ∉ O) : O.valuation z < 1 := by
  by_contra h
  rw [not_lt] at h
  exact hz ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))

theorem alg_hom_lem_98 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {c : ℚ}
    (hc : c ≠ 0) : O.valuation (algebraMap ℚ K c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have aux_sym_8036 : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).2 hc
  have hpos : 0 < O.valuation (algebraMap ℚ K c) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 aux_sym_8036
  rw [map_inv₀ (algebraMap ℚ K), map_inv₀ O.valuation] at h2
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem aeval_eq_lem_40 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} {c : ℚ}
    (ha : a ∈ O) (hac : O.valuation (a - algebraMap ℚ K c) < 1) {g : ℚ[X]} (hg : g.eval c ≠ 0) :
    O.valuation (aeval a g) = 1 := by
  obtain ⟨W, hW⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := g)
  have e : aeval a g = algebraMap ℚ K (g.eval c) + (a - algebraMap ℚ K c) * aeval a W := by
    have := congrArg (aeval a) hW
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hu := alg_hom_lem_98 hO hg
  have aux_sym_6200 := (O.valuation_le_one_iff _).2 (aux_sym_8037 hO ha W)
  rw [e, Valuation.map_add_eq_of_lt_left, hu]
  rw [hu, map_mul]
  calc O.valuation (a - algebraMap ℚ K c) * O.valuation (aeval a W)
      ≤ O.valuation (a - algebraMap ℚ K c) * 1 := mul_le_mul' le_rfl aux_sym_6200
    _ < 1 := by rwa [mul_one]

def valuationLaurentAlgHomDef (ι : K →ₐ[ℚ] LaurentSeries ℚ) : ValuationSubring K :=
  (Valued.v : Valuation (LaurentSeries ℚ) (WithZero (Multiplicative ℤ))).valuationSubring.comap ι.toRingHom

theorem valuation_iff_of_laurent_alg_hom_lem {ι : K →ₐ[ℚ] LaurentSeries ℚ} {u : K} :
    u ∈ valuationLaurentAlgHomDef ι ↔ Valued.v (ι u) ≤ 1 := by
  rw [valuationLaurentAlgHomDef, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  rfl

theorem alg_hom_mem_of_laurent_lem_3 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (c : ℚ) : algebraMap ℚ K c ∈ valuationLaurentAlgHomDef ι := by
  rw [valuation_iff_of_laurent_alg_hom_lem, ι.commutes]
  have h : algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) := by
    rw [HahnSeries.ofPowerSeries_C]
    exact congrArg (· c) (Subsingleton.elim (algebraMap ℚ (LaurentSeries ℚ)) HahnSeries.C)
  exact (LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨_, h.symm⟩

theorem exp_lt_lem_9 : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem of_valuation_laurent_lem {ι : K →ₐ[ℚ] LaurentSeries ℚ} {z : K} (hz : z ≠ 0)
    (aux_sym_6589 : Valued.v (ι z) ≤ WithZero.exp (-1 : ℤ)) : z⁻¹ ∉ valuationLaurentAlgHomDef ι := by
  intro h
  rw [valuation_iff_of_laurent_alg_hom_lem] at h
  have h1 : Valued.v (ι z⁻¹) * Valued.v (ι z) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hz, map_one, map_one]
  have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι z⁻¹) * Valued.v (ι z) := h1.symm
      _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' h aux_sym_6589
      _ = WithZero.exp (-1 : ℤ) := one_mul _
  exact absurd h2 (not_le.2 exp_lt_lem_9)

theorem valuation_exp_le_of_laurent_lem {f : LaurentSeries ℚ} (hf : 0 < f.orderTop) :
    Valued.v f ≤ WithZero.exp (-1 : ℤ) := by
  refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℚ (D := 1)).2 fun n hn => ?_
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt ?_ hf)
  exact_mod_cast (Int.lt_add_one_iff.mp hn : n ≤ 0)

theorem aux_sym_10156 {π u : K} {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (hπ : π ∈ O)
    (hu : IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) u) : u ∈ O :=
  (aux_sym_5167.aux_sym_9420.aux_sym_431.aux_sym_9064 π u).2 hu O hO hπ

theorem of_poly_lem_140 {P : ℚ[X][X]} {x y : K} (x₀ : ℚ) (hP : P.Monic) (hm : AuxNs6188 P x y) :
    IsIntegral (Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)) y := by
  set R₀ := Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)
  have hx : x ∈ R₀ := by
    have e : x = (x - algebraMap ℚ K x₀) + algebraMap ℚ K x₀ := by ring
    rw [e]
    exact R₀.add_mem (Algebra.subset_adjoin rfl) (R₀.algebraMap_mem x₀)
  let φ : ℚ[X] →+* R₀ := (aeval (⟨x, hx⟩ : R₀)).toRingHom
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map]
  convert hm.root using 2
  exact RingHom.ext fun g => by simp [φ]

theorem aux_lem_28128 (𝓑 : AuxNs143 ℚ K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin ℚ ({𝓑.t} : Set K)) (𝓑.ω l) := by
  set R₀ := Algebra.adjoin ℚ ({𝓑.t} : Set K)
  let M : Submodule R₀ K := Submodule.span R₀ (Set.range fun l => (𝓑.ω l : K))
  have hgen : ∀ l l', (𝓑.ω l : K) * 𝓑.ω l' ∈ M := by
    intro l l'
    rw [𝓑.mul_eq]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : aeval 𝓑.t (𝓑.table l l' a) ∈ R₀ := aeval_mem_adjoin_singleton ℚ _
    have e : aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a = (⟨_, hmem⟩ : R₀) • (𝓑.ω a : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hmul : ∀ u v, u ∈ M → v ∈ M → u * v ∈ M := by
    intro u v hu aux_sym_6589
    have h := Submodule.mul_mem_mul hu aux_sym_6589
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact hgen a b
  have aux_sym_3753 : (1 : K) ∈ M := by
    rw [← 𝓑.fld_2087]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra aux_sym_3753 hmul) (Submodule.fg_span (Set.finite_range _)) _
    (Submodule.subset_span ⟨l, rfl⟩)

def aux_sym_9082 (P : ℚ[X][X]) (x₀ y₀ : ℚ) : ℚ[X] := P.map (evalRingHom x₀) /ₘ (X - C y₀)

theorem eval_eq_of_poly_lem_20 (P : ℚ[X][X]) (x₀ y₀ : ℚ) : (P.map (evalRingHom x₀)).eval y₀ = P.evalEval x₀ y₀ := by
  rw [evalEval, eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, eval_add, hp, hq]
  | monomial n a => simp

theorem eq_of_poly_lem_138 {P : ℚ[X][X]} {x₀ y₀ : ℚ} (aux_sym_5102 : P.evalEval x₀ y₀ = 0) :
    (X - C y₀) * aux_sym_9082 P x₀ y₀ = P.map (evalRingHom x₀) :=
  mul_divByMonic_eq_iff_isRoot.2 (by rw [IsRoot, eval_eq_of_poly_lem_20, aux_sym_5102])

theorem eval_ne_zero_of_poly_lem_6 {P : ℚ[X][X]} {x₀ y₀ : ℚ} (aux_sym_5102 : P.evalEval x₀ y₀ = 0)
    (aux_sym_2511 : (derivative P).evalEval x₀ y₀ ≠ 0) : (aux_sym_9082 P x₀ y₀).eval y₀ ≠ 0 := by
  have h := congrArg (fun g => (derivative g).eval y₀) (eq_of_poly_lem_138 aux_sym_5102)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, derivative_map, eval_eq_of_poly_lem_20] at h
  rwa [h]

theorem poly_alg_hom_exists_lem_2 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} (hm : AuxNs6188 P x y)
    (aux_sym_5102 : P.evalEval x₀ y₀ = 0) : ∃ S : ℚ[X][X], (y - algebraMap ℚ K y₀) * aeval y (aux_sym_9082 P x₀ y₀) =
      (x - algebraMap ℚ K x₀) * S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  have hdvd : C (X - C x₀) ∣ P - P.map (C.comp (evalRingHom x₀)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    simpa [coeff_map] using X_sub_C_dvd_sub_C_eval (a := x₀) (p := P.coeff i)
  obtain ⟨S, hS⟩ := hdvd
  refine ⟨-S, ?_⟩
  set e := (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom
  have key : e.comp (C.comp (evalRingHom x₀)) = (algebraMap ℚ K).comp (evalRingHom x₀) :=
    RingHom.ext fun g => by simp [e]
  have hr : eval₂ e y P = 0 := hm.root
  have h1 := congrArg (fun F => F.eval₂ e y) hS
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, hr, key, zero_sub] at h1
  calc (y - algebraMap ℚ K y₀) * aeval y (aux_sym_9082 P x₀ y₀) = aeval y ((X - C y₀) * aux_sym_9082 P x₀ y₀) := by simp
    _ = eval₂ ((algebraMap ℚ K).comp (evalRingHom x₀)) y P := by
      rw [eq_of_poly_lem_138 aux_sym_5102, aeval_def, eval₂_map]
    _ = _ := by
      rw [eval₂_neg, mul_neg, ← neg_eq_iff_eq_neg.2 h1.symm]
      simp [e]

def aux_sym_7742 (π : K) : Submodule ℚ K where
  carrier := {u | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → π ∈ O → u ∈ O}
  add_mem' ha hb O hO hπ := O.add_mem _ _ (ha O hO hπ) (hb O hO hπ)
  zero_mem' O _ _ := O.zero_mem
  smul_mem' c u hu O hO hπ := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) (hu O hO hπ)

def aux_sym_1962 (π : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (π⁻¹ ∈ O → f ∈ O) ∧ (π⁻¹ ∉ O → π ^ n * f ∈ O)}
  add_mem' ha hb O hO := ⟨fun h => O.add_mem _ _ ((ha O hO).1 h) ((hb O hO).1 h),
    fun h => by rw [mul_add]; exact O.add_mem _ _ ((ha O hO).2 h) ((hb O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => O.zero_mem, fun _ => by rw [mul_zero]; exact O.zero_mem⟩
  smul_mem' c f hf O hO := ⟨fun h => by rw [Algebra.smul_def]; exact O.mul_mem _ _ (hO c) ((hf O hO).1 h),
    fun h => by rw [Algebra.smul_def, mul_left_comm]; exact O.mul_mem _ _ (hO c) ((hf O hO).2 h)⟩

theorem aux_iff_lem_690 (π : K) (n : ℕ) (f : K) : f ∈ aux_sym_1962 π n ↔
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ n ∈ O) := by
  have e : f / π⁻¹ ^ n = π ^ n * f := by rw [inv_pow, div_inv_eq_mul, mul_comm]
  simp only [e]
  constructor
  · intro hf O hO
    by_cases h : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 h)
    · exact Or.inr ⟨h, (hf O hO).2 h⟩
  · intro hf O hO
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hf O hO with h' | h'
      · exact h'
      · exact absurd h h'.1
    · rcases hf O hO with h' | h'
      · have hπ : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left h
        exact O.mul_mem _ _ (O.pow_mem hπ n) h'
      · exact h'.2

theorem aux_mem_lem_885 {π f : K} {n : ℕ} (hf : f ∈ aux_sym_1962 π n) : π ^ n * f ∈ aux_sym_7742 π := by
  intro O hO hπ
  by_cases h : π⁻¹ ∈ O
  · exact O.mul_mem _ _ (O.pow_mem hπ n) ((hf O hO).1 h)
  · exact (hf O hO).2 h

def aux_sym_1769 (π : K) (𝓑 : AuxNs143 ℚ K) (n : ℕ) : Submodule ℚ K :=
  Submodule.span ℚ (Set.range fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2)

theorem linear_map_le_of_poly_aeval_lem {π : K} (𝓑 : AuxNs143 ℚ K) (ht : 𝓑.t = π)
    (hint : ∀ f : K, IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval π (c l) * 𝓑.ω l) (n : ℕ) :
    aux_sym_7742 π ≤ aux_sym_1769 π 𝓑 n ⊔ (aux_sym_7742 π).map (LinearMap.mulLeft ℚ (π ^ n)) := by
  subst ht
  intro u hu
  obtain ⟨c, rfl⟩ := hint u ((aux_sym_5167.aux_sym_9420.aux_sym_431.aux_sym_9064 _ _).1 hu)
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  by_cases hi : i < n
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(⟨i, hi⟩, l), rfl⟩)
  · refine Submodule.mem_sup_right ⟨𝓑.t ^ (i - n) * 𝓑.ω l, fun O hO ht => ?_, ?_⟩
    · exact O.mul_mem _ _ (O.pow_mem ht _) (aux_sym_10156 hO ht (aux_lem_28128 𝓑 l))
    · simp only [LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hi)]

theorem finrank_le_lem_6 (π : K) (𝓑 : AuxNs143 ℚ K) (n : ℕ) : finrank ℚ (aux_sym_1769 π 𝓑 n) ≤ n * (𝓑.m + 1) := by
  have h := finrank_range_le_card (R := ℚ) fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h

theorem finrank_linear_map_le_of_submodule_lem {E L : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup L] [Module ℚ L]
    [FiniteDimensional ℚ L] (S H : Submodule ℚ E) [FiniteDimensional ℚ S] (h_step_8873 : H ≤ S) (φ : L →ₗ[ℚ] E)
    (hφ : ∀ v, φ v ∈ S) :
    finrank ℚ L + finrank ℚ H ≤ finrank ℚ (LinearMap.ker (H.mkQ ∘ₗ φ)) + finrank ℚ S := by
  set χ := H.mkQ ∘ₗ S.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker χ
  have h2 := LinearMap.finrank_range_add_finrank_ker (H.mkQ ∘ₗ φ)
  have aux_sym_5181 : finrank ℚ (LinearMap.ker χ) = finrank ℚ H := by
    have e : LinearMap.ker χ = H.comap S.subtype := by
      ext v
      simp [χ]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe h_step_8873).finrank_eq
  have hle : LinearMap.range (H.mkQ ∘ₗ φ) ≤ LinearMap.range χ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨φ v, hφ v⟩, rfl⟩
  have := Submodule.finrank_mono hle
  omega

theorem aux_lem_7380 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : AuxNs6188 P x y) (hB : laurentDef_15 ι x y x₀ y₀) (aux_sym_5293 : x - algebraMap ℚ K x₀ ≠ 0) :
    x - algebraMap ℚ K x₀ ∈ valuationLaurentAlgHomDef ι ∧ (valuationLaurentAlgHomDef ι).valuation (x - algebraMap ℚ K x₀) < 1 ∧
      (valuationLaurentAlgHomDef ι).valuation (y - algebraMap ℚ K y₀) < 1 ∧ y ∈ valuationLaurentAlgHomDef ι := by
  have aux_sym_681 : Valued.v (ι (x - algebraMap ℚ K x₀)) = WithZero.exp (-1 : ℤ) := by
    rw [hB.1]
    exact LaurentSeries.valuation_single_zpow ℚ 1
  have hπ : x - algebraMap ℚ K x₀ ∈ valuationLaurentAlgHomDef ι := valuation_iff_of_laurent_alg_hom_lem.2 (aux_sym_681.le.trans exp_lt_lem_9.le)
  refine ⟨hπ, aux_lt_lem_218 (of_valuation_laurent_lem aux_sym_5293 aux_sym_681.le), ?_,
    aux_sym_10156 (alg_hom_mem_of_laurent_lem_3 ι) hπ (of_poly_lem_140 x₀ hP hm)⟩
  by_cases h0 : y - algebraMap ℚ K y₀ = 0
  · rw [h0, map_zero]
    exact zero_lt_one
  · exact aux_lt_lem_218 (of_valuation_laurent_lem h0 (valuation_exp_le_of_laurent_lem hB.2.1))

theorem eq_zero_of_poly_alg_hom_lem_3 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {π h r : K} (hπ : π ∈ O)
    (h_step_13317 : O.valuation π < 1) (aux_sym_5293 : π ≠ 0) (hh : O.valuation h = 1) (hr : r ∈ O) {j e : ℕ} {p : ℚ[X]}
    (hp : p ∈ degreeLT ℚ j) (heq : π ^ (j + e) * r = h ^ (j + e) * π ^ e * aeval π p) : p = 0 := by
  by_contra hp0
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hq hdvd
  set k := rootMultiplicity 0 p
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp0 hq
  have h_step_12378 : q.eval 0 ≠ 0 := fun h0 => hdvd (X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero]))
  have hkj : k < j := by
    have h1 : p.natDegree = k + q.natDegree := by
      rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) aux_sym_2439, natDegree_X_pow]
    have h2 : p.natDegree < j := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
  rw [hq, map_mul, map_pow, aeval_X] at heq
  have e2 : π ^ (e + k) * (π ^ (1 + i) * r) = π ^ (e + k) * (h ^ (k + 1 + i + e) * aeval π q) := by
    calc _ = π ^ (k + 1 + i + e) * r := by ring
      _ = _ := by rw [heq]; ring
  have aux_sym_6589 := congrArg O.valuation (mul_left_cancel₀ (pow_ne_zero _ aux_sym_5293) e2)
  have hQ : O.valuation (aeval π q) = 1 :=
    aeval_eq_lem_40 hO hπ (by rwa [map_zero, sub_zero]) h_step_12378
  rw [map_mul, map_mul, map_pow, map_pow, hh, hQ, one_pow, mul_one] at aux_sym_6589
  have h_step_48368 := (O.valuation_le_one_iff _).2 hr
  have hlt : O.valuation π ^ (1 + i) * O.valuation r < 1 := by
    rw [pow_add, pow_one]
    calc O.valuation π * O.valuation π ^ i * O.valuation r ≤ O.valuation π * 1 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' h_step_13317.le i)) h_step_48368
      _ < 1 := by rwa [mul_one, mul_one]
  exact absurd aux_sym_6589 (ne_of_lt hlt)

theorem of_poly_laurent_lem_2 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : AuxNs6188 P x y) (aux_sym_5102 : P.evalEval x₀ y₀ = 0) (hB : laurentDef_15 ι x y x₀ y₀)
    (aux_sym_5293 : x - algebraMap ℚ K x₀ ≠ 0) {j e : ℕ} {f r : K} {p : ℚ[X]}
    (hf : f ∈ aux_sym_1962 (x - algebraMap ℚ K x₀) (j + e)) (hr : r ∈ aux_sym_7742 (x - algebraMap ℚ K x₀))
    (heq : (x - algebraMap ℚ K x₀) ^ (j + e) * f = aeval y (aux_sym_9082 P x₀ y₀) ^ (j + e) *
      (x - algebraMap ℚ K x₀) ^ e * aeval (x - algebraMap ℚ K x₀) p + (x - algebraMap ℚ K x₀) ^ (j + e) * r) :
    laurentAlgHomDef_7 ι j f := by
  set π := x - algebraMap ℚ K x₀ with h_step_19126
  set h := aeval y (aux_sym_9082 P x₀ y₀)
  have e1 : π ^ j * f = h ^ (j + e) * aeval π p + π ^ j * r := by
    apply mul_left_cancel₀ (pow_ne_zero e aux_sym_5293)
    calc π ^ e * (π ^ j * f) = π ^ (j + e) * f := by ring
      _ = _ := by rw [heq]; ring
  have aux_sym_3465 := alg_hom_mem_of_laurent_lem_3 ι
  obtain ⟨h_step_29517, h_step_34414, hylt, h_step_54420⟩ := aux_lem_7380 hP hm hB aux_sym_5293
  have hB' := hB.2.2 (valuationLaurentAlgHomDef ι) aux_sym_3465 h_step_34414 hylt
  refine ⟨?_, fun O hO => ?_⟩
  · have hmem : π ^ j * f ∈ valuationLaurentAlgHomDef ι := by
      rw [e1]
      exact add_mem (mul_mem (pow_mem (aux_sym_8037 aux_sym_3465 h_step_54420 _) _) (aux_sym_8037 aux_sym_3465 h_step_29517 _))
        (mul_mem (pow_mem h_step_29517 _) (hr _ aux_sym_3465 h_step_29517))
    have h0 := (hB' _).1 hmem
    rw [map_mul, map_pow, hB.1, HahnSeries.single_pow, one_pow] at h0
    by_cases aux_sym_706 : ι f = 0
    · rw [aux_sym_706, HahnSeries.order_zero]
      omega
    · rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) aux_sym_706,
        HahnSeries.order_single one_ne_zero] at h0
      simp only [nsmul_eq_mul, mul_one] at h0
      omega
  · by_cases hinv : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 hinv)
    have aux_sym_10996 : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left hinv
    have h_step_33697 : y ∈ O := aux_sym_10156 hO aux_sym_10996 (of_poly_lem_140 x₀ hP hm)
    by_cases hy : O.valuation (y - algebraMap ℚ K y₀) < 1
    · exact Or.inr (hB.2.2 O hO (aux_lt_lem_218 hinv) hy)
    left
    have hy1 : O.valuation (y - algebraMap ℚ K y₀) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem h_step_33697 (hO y₀))) (not_lt.1 hy)
    have hy0 : y - algebraMap ℚ K y₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy1
      exact zero_ne_one hy1
    have h_step_14552 : (y - algebraMap ℚ K y₀)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hy1, inv_one])
    obtain ⟨S, hS⟩ := poly_alg_hom_exists_lem_2 (x₀ := x₀) (y₀ := y₀) hm aux_sym_5102
    have h_step_30374 : x ∈ O := by simpa [π] using O.add_mem _ _ aux_sym_10996 (hO x₀)
    have h_step_18087 := O.mul_mem _ _ (eval₂_mem hO h_step_30374 h_step_33697 S) h_step_14552
    have h_step_21191 : h = π * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) := by
      rw [← mul_assoc, ← hS, mul_comm (y - algebraMap ℚ K y₀) h, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
    have e2 : f = π ^ e * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) ^ (j + e) *
        aeval π p + r := by
      apply mul_left_cancel₀ (pow_ne_zero j aux_sym_5293)
      rw [e1, h_step_21191]
      ring_nf
    rw [e2]
    exact add_mem (mul_mem (mul_mem (pow_mem aux_sym_10996 _) (pow_mem h_step_18087 _)) (aux_sym_8037 hO aux_sym_10996 _)) (hr O hO aux_sym_10996)

end AuxNs6340

open Polynomial IntermediateField Module AuxNs3019.AuxNs6255 AuxNs6340 in
theorem aux_lem_27472 (reduced : AuxNs3019.AuxNs6255.AuxNs6020) (aux_sym_2536 : AuxNs3019.AuxNs6255.finrankSubmoduleAlgHomDef) :
    AuxNs6340 := by
  intro K _ _ P x y x₀ y₀ ι hP hm aux_sym_5102 aux_sym_2511 hK hB j
  set π := x - algebraMap ℚ K x₀ with h_step_19126
  have h_step_35391 : Transcendental ℚ π := fun h => hm.transcendental (by
    have e : x = π + algebraMap ℚ K x₀ := by simp [π]
    rw [e]
    exact h.add (isAlgebraic_algebraMap x₀))
  have aux_sym_5293 : π ≠ 0 := h_step_35391.ne_zero
  have hπi : Transcendental ℚ π⁻¹ := fun h => h_step_35391 (IsAlgebraic.inv_iff.1 h)
  obtain ⟨n₀, hn₀⟩ := aux_sym_2536 ℚ K hK π⁻¹ hπi
  obtain ⟨𝓑, h_step_7644, h_step_38435, -⟩ := reduced ℚ K hK π h_step_35391
  set n := j + n₀ with hn
  have h_step_20507 := hn₀ n (by omega) (aux_sym_1962 π n) (aux_iff_lem_690 π n)
  have hadj : ℚ⟮π⁻¹⟯ = ℚ⟮π⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ℚ π)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ℚ π⁻¹)))
  have hd : finrank ℚ⟮π⟯ K = 𝓑.m + 1 := by
    rw [← h_step_7644, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [hadj, hd] at h_step_20507
  have aux_sym_3465 := alg_hom_mem_of_laurent_lem_3 ι
  obtain ⟨h_step_29517, h_step_34414, hylt, h_step_54420⟩ := aux_lem_7380 hP hm hB aux_sym_5293
  set A := (aux_sym_7742 π).map (LinearMap.mulLeft ℚ (π ^ n))
  set h := aeval y (aux_sym_9082 P x₀ y₀)
  let β : degreeLT ℚ j →ₗ[ℚ] K :=
    LinearMap.mulLeft ℚ (h ^ n * π ^ n₀) ∘ₗ (aeval π).toLinearMap ∘ₗ (degreeLT ℚ j).subtype
  let φ : aux_sym_1962 π n →ₗ[ℚ] K ⧸ A := A.mkQ ∘ₗ LinearMap.mulLeft ℚ (π ^ n) ∘ₗ (aux_sym_1962 π n).subtype
  set aux_sym_5898 := (aux_sym_1769 π 𝓑 n).map A.mkQ
  set aux_sym_5258 := LinearMap.range (A.mkQ ∘ₗ β)
  have h_step_31253 := linear_map_le_of_poly_aeval_lem 𝓑 h_step_7644 h_step_38435 n
  have h_step_13382 : ∀ u ∈ aux_sym_7742 π, A.mkQ u ∈ aux_sym_5898 := by
    intro u hu
    obtain ⟨s, hs, a, ha, rfl⟩ := Submodule.mem_sup.1 (h_step_31253 hu)
    rw [map_add, Submodule.mkQ_apply A a, (Submodule.Quotient.mk_eq_zero A).2 ha, add_zero]
    exact Submodule.mem_map_of_mem hs
  have hβ : ∀ p, β p ∈ aux_sym_7742 π := by
    intro p O hO aux_sym_10996
    have h_step_33697 := aux_sym_10156 hO aux_sym_10996 (of_poly_lem_140 x₀ hP hm)
    exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem (aux_sym_8037 hO h_step_33697 _) _) (O.pow_mem aux_sym_10996 _)) (aux_sym_8037 hO aux_sym_10996 _)
  have h_step_8873 : aux_sym_5258 ≤ aux_sym_5898 := by
    rintro _ ⟨p, rfl⟩
    exact h_step_13382 _ (hβ p)
  have h_step_28861 : ∀ v, φ v ∈ aux_sym_5898 := fun v => h_step_13382 _ (aux_mem_lem_885 v.2)
  have h_step_29782 : (valuationLaurentAlgHomDef ι).valuation h = 1 :=
    aeval_eq_lem_40 aux_sym_3465 h_step_54420 hylt (eval_ne_zero_of_poly_lem_6 aux_sym_5102 aux_sym_2511)
  have hinj : Function.Injective (A.mkQ ∘ₗ β) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    obtain ⟨r, hr, hr'⟩ := hp
    exact Subtype.ext (eq_zero_of_poly_alg_hom_lem_3 aux_sym_3465 h_step_29517 h_step_34414 aux_sym_5293 h_step_29782 (hr _ aux_sym_3465 h_step_29517) (e := n₀) p.2 hr')
  have h_step_53716 : finrank ℚ aux_sym_5258 = j := by
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv ℚ j).finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℚ (aux_sym_1769 π 𝓑 n) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have h_step_43592 : finrank ℚ aux_sym_5898 ≤ n * (𝓑.m + 1) := (Submodule.finrank_map_le _ _).trans (finrank_le_lem_6 π 𝓑 n)
  refine ⟨(LinearMap.ker (aux_sym_5258.mkQ ∘ₗ φ)).map (aux_sym_1962 π n).subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    by_cases hfin : FiniteDimensional ℚ (aux_sym_1962 π n)
    · have hc := finrank_linear_map_le_of_submodule_lem aux_sym_5898 aux_sym_5258 h_step_8873 φ h_step_28861
      rw [h_step_53716] at hc
      omega
    · rw [Module.finrank_of_not_finite hfin] at h_step_20507
      have : j ≤ n * (𝓑.m + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
      omega
  · rintro _ ⟨v, aux_sym_6589, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at aux_sym_6589
    obtain ⟨p, hp⟩ := aux_sym_6589
    have hp' := (Submodule.Quotient.eq A).1 hp
    obtain ⟨r, hr, hr'⟩ := hp'
    refine of_poly_laurent_lem_2 (p := (p : ℚ[X])) hP hm aux_sym_5102 hB aux_sym_5293 v.2 (neg_mem hr) ?_
    have e : π ^ n * r = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) - π ^ n * v := hr'
    show π ^ n * (v : K) = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) + π ^ n * -r
    rw [mul_neg, e]
    ring
end AuxNs3019.AuxNs3895
