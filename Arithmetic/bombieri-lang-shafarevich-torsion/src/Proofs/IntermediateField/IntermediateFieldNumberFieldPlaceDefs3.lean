import Proofs.NumberField.NumberFieldPlaceFinrank14
import Proofs.IntermediateField.IntermediateFieldPolySubringLt
import Proofs.NumberField.NumberFieldPadicMatrix2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open NumberField Height Module AuxNs ENNReal
noncomputable section

structure aux_sym_349 where
  F : IntermediateField ℚ aux_sym_7787
  fin : FiniteDimensional ℚ F
instance (K : aux_sym_349) : NumberField K.F := { to_finiteDimensional := K.fin }
def aux_sym_349.gen {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) : aux_sym_349 := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem aux_sym_349.aux_sym_6336 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) (i : ι) : x i ∈ (aux_sym_349.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def aux_sym_349.aux_decl_213 (K K' : aux_sym_349) : aux_sym_349 := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def aux_decl_372 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) : ℝ :=
  logHeight (fun i => (⟨x i, aux_sym_349.aux_sym_6336 x i⟩ : (aux_sym_349.gen x).F)) / finrank ℚ (aux_sym_349.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem place_ring_hom_eq_of_number_field_lem {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem finrank_ring_hom_eq_of_number_field_lem_4 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem finrank_alg_hom_eq_of_number_field_lem_14 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have h_step_44602 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun h_step_44602 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [h_step_44602]
    exact smul_ne_zero hc0 ha
  have aux_sym_989 : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have h_step_14704 : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have h_step_49532 : b' ≠ 0 := fun h => h_step_14704 (by simp [h]; rfl)
  have h_step_26873 : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one aux_sym_989
  have eL := absNorm_mul_finprod_finitePlace_eq_one h_step_49532
  rw [h_step_26873, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← h_step_44602,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq h_step_14704, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    place_ring_hom_eq_of_number_field_lem, place_ring_hom_eq_of_number_field_lem]
  have h_step_4221 := finrank_ring_hom_eq_of_number_field_lem_4 (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at h_step_4221
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [h_step_4221]
  push_cast
  rw [mul_pow, inv_pow]

theorem finrank_alg_hom_eq_of_number_field_lem_11 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, finrank_alg_hom_eq_of_number_field_lem_14,
    Real.log_pow]

theorem aux_eq_lem_7967 (K : aux_sym_349) (x : ι → K.F) :
    aux_decl_372 (fun i => (x i : aux_sym_7787)) = logHeight x / finrank ℚ K.F := by
  set K₀ := aux_sym_349.gen (fun i => (x i : aux_sym_7787))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, aux_sym_349.aux_sym_6336 _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := finrank_alg_hom_eq_of_number_field_lem_11 (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, aux_sym_349.aux_sym_6336 _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have h_step_47541 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, aux_sym_349.aux_sym_6336 _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem aux_le_lem_7207 (x : ι → aux_sym_7787) : 0 ≤ aux_decl_372 x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem aux_eq_lem_2850 (x : ι → aux_sym_7787) {c : aux_sym_7787} (hc : c ≠ 0) : aux_decl_372 (c • x) = aux_decl_372 x := by
  let y : Option ι → aux_sym_7787 := fun o => o.elim c x
  let K := aux_sym_349.gen y
  let x' : ι → K.F := fun i => ⟨x i, aux_sym_349.aux_sym_6336 y (some i)⟩
  let c' : K.F := ⟨c, aux_sym_349.aux_sym_6336 y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := aux_eq_lem_7967 K (c' • x')
  have h2 := aux_eq_lem_7967 K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem aux_eq_lem_15969 (x : ι → aux_sym_7787) (n : ℕ) : aux_decl_372 (fun i => x i ^ n) = n * aux_decl_372 x := by
  let y : ι → (aux_sym_349.gen x).F := fun i => ⟨x i, aux_sym_349.aux_sym_6336 x i⟩
  have h := aux_eq_lem_7967 (aux_sym_349.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem aux_sym_10840 (c : aux_sym_7787) : aux_decl_372 (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [aux_decl_372, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (aux_sym_349.gen fun _ : ι => c).F := ⟨c, aux_sym_349.aux_sym_6336 _ i₀⟩
    have hy : (fun i => (⟨c, aux_sym_349.aux_sym_6336 (fun _ : ι => c) i⟩ : (aux_sym_349.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [aux_decl_372, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem aux_eq_lem_14068 {x : ι → aux_sym_7787} {y : ι' → aux_sym_7787} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_decl_372 (fun p : ι × ι' => x p.1 * y p.2) = aux_decl_372 x + aux_decl_372 y := by
  set K : aux_sym_349 := (aux_sym_349.gen x).aux_decl_213 (aux_sym_349.gen y)
  have aux_sym_4537 : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (aux_sym_349.gen x).F ≤ _) (aux_sym_349.aux_sym_6336 x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (aux_sym_349.gen y).F ≤ _) (aux_sym_349.aux_sym_6336 y j)
  set x' : ι → K.F := fun i => ⟨x i, aux_sym_4537 i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : aux_decl_372 x = logHeight x' / finrank ℚ K.F := aux_eq_lem_7967 K x'
  have e2 : aux_decl_372 y = logHeight y' / finrank ℚ K.F := aux_eq_lem_7967 K y'
  have aux_sym_7858 : aux_decl_372 (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    aux_eq_lem_7967 K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, aux_sym_7858, logHeight_fun_mul_eq hx' hy', add_div]
end

def aux_sym_122 : Type := {O : ValuationSubring aux_sym_7787 // O ≠ ⊤}
abbrev aux_sym_122.v (O : aux_sym_122) := O.1.valuation
def aux_sym_122.aux_sym_78 (O : aux_sym_122) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : aux_sym_7787) < 1}
theorem aux_le_lem_7618 (O : ValuationSubring aux_sym_7787) {x : aux_sym_7787}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem aux_iff_lem_1115 (K : aux_sym_349) (O : aux_sym_122) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : aux_sym_7787) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : aux_sym_7787) ≤ 1 :=
    aux_le_lem_7618 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F aux_sym_7787))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F aux_sym_7787).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : aux_sym_7787) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : aux_sym_7787, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, aux_sym_1930, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : aux_sym_7787) < 1 := by
    have h1 := aux_le_lem_7618 O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact aux_sym_1930 (by exact_mod_cast this)

theorem aux_iff_lem_1565 (K : aux_sym_349) (O : aux_sym_122) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (aux_sym_6589 : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : aux_sym_7787) < 1) (x y : K.F) :
    O.v (x : aux_sym_7787) ≤ O.v (y : aux_sym_7787) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F aux_sym_7787)
  have hw (z : K.F) : w z = O.v (z : aux_sym_7787) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    aux_le_lem_7618 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F aux_sym_7787))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have aux_sym_1538 : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((aux_sym_6589 d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, aux_sym_1538, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((aux_sym_6589 a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem place_iff_lem_8 (K : aux_sym_349) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem aux_iff_lem_1293 (K : aux_sym_349) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : aux_sym_122, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : aux_sym_7787) < 1 := by
  let f : (v.valuation K.F).integer →+* aux_sym_7787 :=
    (algebraMap K.F aux_sym_7787).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : aux_sym_7787) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : aux_sym_7787) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : aux_sym_7787) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : aux_sym_7787), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem aux_lem_8555 (K : aux_sym_349) : ∃ ρ : aux_sym_122 → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v aux_sym_6589 using aux_iff_lem_1115 K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := aux_iff_lem_1293 K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (aux_sym_6589 O a).trans (hO a).symm)
  · exact (place_iff_lem_8 K (v O) x y).trans (aux_iff_lem_1565 K O (v O) (aux_sym_6589 O) x y).symm
def aux_sym_349.aux_sym_81 (K : aux_sym_349) : aux_sym_122 → FinitePlace K.F := (aux_lem_8555 K).choose
theorem aux_sym_349.aux_surjective_lem_48 (K : aux_sym_349) : Function.Surjective K.aux_sym_81 := (aux_lem_8555 K).choose_spec.1
theorem aux_sym_349.aux_lem_6753 (K : aux_sym_349) (O : aux_sym_122) (x y : K.F) : K.aux_sym_81 O x ≤ K.aux_sym_81 O y ↔ O.v x ≤ O.v y := (aux_lem_8555 K).choose_spec.2 O x y
theorem aux_sym_349.aux_iff_lem_428 (K : aux_sym_349) (O : aux_sym_122) (n : ℕ) :
    K.aux_sym_81 O (n : K.F) < 1 ↔ O.v (n : aux_sym_7787) < 1 := by
  have h := K.aux_lem_6753 O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : aux_sym_7787)) = (n : aux_sym_7787) := by simp
  have h1 : (((1 : K.F) : aux_sym_7787)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem aux_sym_349.aux_eq_lem_4162 (K : aux_sym_349) (O : aux_sym_122) : aux_sym_1999 (K.aux_sym_81 O) = O.aux_sym_78 := by
  unfold aux_sym_1999 aux_sym_122.aux_sym_78
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, aux_sym_349.aux_iff_lem_428]
theorem aux_sym_122.aux_lt_lem_1018 (O : aux_sym_122) : ∃ n : ℕ, 0 < n ∧ O.v (n : aux_sym_7787) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have aux_sym_6589 : ∀ n : ℕ, 0 < n → O.v (n : aux_sym_7787) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have h_step_54988 : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : aux_sym_7787) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact aux_sym_6589 _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact aux_sym_6589 _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at h_step_54988
  exact (O.1.valuation_le_one_iff x).1 h_step_54988

theorem aux_sym_122.aux_lem_29943 (O : aux_sym_122) : O.aux_sym_78.Prime ∧ ∀ n : ℕ, O.v (n : aux_sym_7787) < 1 ↔ O.aux_sym_78 ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : aux_sym_7787) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.aux_sym_78 ∈ {n : ℕ | 0 < n ∧ O.v (n : aux_sym_7787) < 1} :=
    Nat.sInf_mem (aux_sym_122.aux_lt_lem_1018 O)
  have hdvd : ∀ n : ℕ, O.v (n : aux_sym_7787) < 1 ↔ O.aux_sym_78 ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.aux_sym_78 < O.aux_sym_78 := Nat.mod_lt _ hmem.1
      have aux_sym_6589 : O.v ((n % O.aux_sym_78 : ℕ) : aux_sym_7787) < 1 := by
        have hsub : ((n % O.aux_sym_78 : ℕ) : aux_sym_7787) = n - O.aux_sym_78 * (n / O.aux_sym_78 : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.aux_sym_78
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, aux_sym_6589⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty aux_sym_122 := by
  let K : aux_sym_349 := aux_sym_349.gen fun _ : Unit => (0 : aux_sym_7787)
  obtain ⟨ρ, hρ, -⟩ := aux_lem_8555 K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem aux_lem_29426 (c : aux_sym_7787) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring aux_sym_7787, (N : aux_sym_7787) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : aux_sym_7787) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def aux_sym_349.wt (K : aux_sym_349) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, aux_decl_299 w) / finrank ℚ K.F
def aux_decl_22 (T : Set aux_sym_122) : ℝ≥0∞ :=
  ⨅ (K : aux_sym_349) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.aux_sym_81 O ∈ W), ENNReal.ofReal (K.wt W)
theorem aux_sym_349.eq_of_number_field_place_lem {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem aux_sym_349.place_finset_iff_lem {K K' : aux_sym_349} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.aux_sym_81 O ∈ W' ↔ K.aux_sym_81 O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : aux_sym_7787) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := place_finrank_iff_lem_2 (F := K.F) (F' := K'.F)
  choose s hs1 aux_sym_4074 using hs
  have hρ : ∀ O : aux_sym_122, ρ (K'.aux_sym_81 O) = K.aux_sym_81 O := fun O => by
    apply aux_sym_349.eq_of_number_field_place_lem
    intro x y
    rw [aux_sym_349.aux_lem_6753, ← hcoe x, ← hcoe y, ← aux_sym_349.aux_lem_6753, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.aux_sym_81 O)) x) (apply_nonneg (ρ (K'.aux_sym_81 O)) y)
      (hm _).1.ne').symm
  have h_step_45958 : ∀ w', aux_decl_299 w' = m w' * aux_decl_299 (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : aux_sym_1999 w' = aux_sym_1999 (ρ w') := by
      unfold aux_sym_1999
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold aux_decl_299
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ aux_sym_8036 =>
      Finset.disjoint_left.2 fun w' h1 h2 => aux_sym_8036 (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, aux_decl_299 w' = finrank K.F K'.F * ∑ w ∈ W, aux_decl_299 w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← aux_sym_4074 w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [h_step_45958, (hs1 w w').1 hw']
    have h_step_5677 : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_step_47541 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold aux_sym_349.wt
    rw [hsum, ← h_step_5677, Nat.cast_mul]
    field_simp
theorem ennreal_eq_of_place_finset_lem (K : aux_sym_349) (W : Finset (FinitePlace K.F)) : aux_decl_22 {O | K.aux_sym_81 O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, h_step_46199⟩ := aux_sym_349.place_finset_iff_lem (K' := K.aux_decl_213 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', h_step_39128⟩ := aux_sym_349.place_finset_iff_lem (K' := K.aux_decl_213 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← h_step_46199, ← h_step_39128]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.aux_decl_213 K').aux_surjective_lem_48 w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold aux_sym_349.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (log_le_of_place_lem_11 w).2.2.le
theorem aux_le_lem_6711 {T T' : Set aux_sym_122} (h : T ⊆ T') : aux_decl_22 T ≤ aux_decl_22 T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem le_of_place_finset_lem_4 (K : aux_sym_349) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold aux_sym_349.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (log_le_of_place_lem_11 w).2.2.le)

theorem aux_le_lem_1034 (T T' : Set aux_sym_122) : aux_decl_22 (T ∪ T') ≤ aux_decl_22 T + aux_decl_22 T' := by
  classical
  simp only [aux_decl_22]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := aux_sym_349.place_finset_iff_lem (K' := K.aux_decl_213 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := aux_sym_349.place_finset_iff_lem (K' := K.aux_decl_213 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.aux_decl_213 K').aux_sym_81 O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.aux_decl_213 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (le_of_place_finset_lem_4 _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem aux_eq_zero_lem_805 : aux_decl_22 ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (aux_sym_349.gen (Fin.elim0 : Fin 0 → aux_sym_7787))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [aux_sym_349.wt]
theorem aux_ne_lem_77 {N : ℕ} (h : 0 < N) : aux_decl_22 {O | O.v (N : aux_sym_7787) ≠ 1} ≠ ⊤ := by
  let K : aux_sym_349 := aux_sym_349.gen (fun _ : Fin 0 => (0 : aux_sym_7787))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have h_step_54789 : O.v ((N : K.F) : aux_sym_7787) < 1 := by
    have hle : O.v (N : aux_sym_7787) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.aux_sym_81 O 1 ≤ K.aux_sym_81 O (N : K.F) := by
    rw [K.aux_lem_6753]
    simpa using h_step_54789
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def aux_sym_122.aux_sym_3254 (O : aux_sym_122) : Subfield aux_sym_7787 := (poly_subfield_eq_zero_of_prime_lem O.1 O.aux_sym_78 O.aux_lem_29943.1 ((O.aux_lem_29943.2 _).2 dvd_rfl)).choose
theorem aux_sym_122.aux_lem_15232 (O : aux_sym_122) : (∀ a ∈ O.aux_sym_3254, O.v a < 1 → O.v a ≤ O.v (O.aux_sym_78 : aux_sym_7787)) ∧
    ∀ (χ : Polynomial aux_sym_7787) a, χ.Monic → (∀ i, χ.coeff i ∈ O.aux_sym_3254 ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.aux_sym_3254 :=
  (poly_subfield_eq_zero_of_prime_lem O.1 O.aux_sym_78 O.aux_lem_29943.1 ((O.aux_lem_29943.2 _).2 dvd_rfl)).choose_spec
theorem aux_mem_lem_1031 {O : ValuationSubring aux_sym_7787} {M N : ℕ} {c : aux_sym_7787}
    (hM : (M : aux_sym_7787) * c ∈ O) (h : M ∣ N) : (N : aux_sym_7787) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : aux_sym_7787), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem aux_mem_lem_1497 {O : ValuationSubring aux_sym_7787} {N : ℕ} {c : aux_sym_7787}
    (hc : (N : aux_sym_7787) * c ∈ O) (hN : O.valuation (N : aux_sym_7787) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem lt_of_finset_lem_21 {ι : Type} (s : Finset ι) (c : ι → aux_sym_7787) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring aux_sym_7787), ∀ i ∈ s, (N : aux_sym_7787) * c i ∈ O := by
  choose f aux_sym_706 hf using aux_lem_29426
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => aux_sym_706 _, fun O i hi =>
    aux_mem_lem_1031 (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem aux_lt_lem_724 (a : aux_sym_7787) : ∃ N : ℕ, 0 < N ∧ ∀ O : aux_sym_122, O.v (N : aux_sym_7787) = 1 → a ∈ O.aux_sym_3254 := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial aux_sym_7787 := (minpoly ℚ a).map (algebraMap ℚ aux_sym_7787) with hχ
  set d : aux_sym_7787 := χ.derivative.eval a with hd
  have aux_sym_6653 : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := lt_of_finset_lem_21 χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := aux_lem_29426 d
  obtain ⟨N₃, hN₃, h₃⟩ := aux_lem_29426 d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact aux_mem_lem_1497 (aux_mem_lem_1031 (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have h_step_52063 : d ∈ O.1 := aux_mem_lem_1497
    (aux_mem_lem_1031 (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have h_step_41111 : d⁻¹ ∈ O.1 := aux_mem_lem_1497
    (aux_mem_lem_1031 (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have aux_sym_6589 : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 h_step_52063)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ aux_sym_6653, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 h_step_41111
      _ = O.v d := mul_one _
  refine O.aux_lem_15232.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ aux_sym_6589
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def auxDef_8983 (a : aux_sym_7787) : ℝ := (aux_decl_22 {O | a ∉ O.aux_sym_3254}).toReal
theorem aux_ne_lem_55 (a : aux_sym_7787) : aux_decl_22 {O | a ∉ O.aux_sym_3254} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := aux_lt_lem_724 a
  refine ne_top_of_le_ne_top (aux_ne_lem_77 hN) (aux_le_lem_6711 ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem ennreal_eq_lem_2 (a : aux_sym_7787) : ENNReal.ofReal (auxDef_8983 a) = aux_decl_22 {O | a ∉ O.aux_sym_3254} :=
  ENNReal.ofReal_toReal (aux_ne_lem_55 a)
theorem i_union_sum_le_of_finset_lem_4 {ι : Type} (s : Finset ι) (T : ι → Set aux_sym_122) :
    aux_decl_22 (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, aux_decl_22 (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_805]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (aux_le_lem_1034 _ _).trans (add_le_add le_rfl ih)

theorem ennreal_sum_le_lem_3 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) :
    aux_decl_22 {O | ∃ i, x i ∉ O.aux_sym_3254} ≤ ENNReal.ofReal (∑ i, auxDef_8983 (x i)) := by
  have h_step_10179 : {O : aux_sym_122 | ∃ i, x i ∉ O.aux_sym_3254} = ⋃ i ∈ (Finset.univ : Finset ι), {O : aux_sym_122 | x i ∉ O.aux_sym_3254} := by
    ext O
    simp
  calc aux_decl_22 {O | ∃ i, x i ∉ O.aux_sym_3254}
      ≤ ∑ i, aux_decl_22 {O | x i ∉ O.aux_sym_3254} := h_step_10179 ▸ i_union_sum_le_of_finset_lem_4 _ _
    _ = ∑ i, ENNReal.ofReal (auxDef_8983 (x i)) := by simp only [ennreal_eq_lem_2]
    _ = ENNReal.ofReal (∑ i, auxDef_8983 (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem sum_le_of_subfield_lem {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) {a : aux_sym_7787} (h : ∀ E : Subfield aux_sym_7787, (∀ i, x i ∈ E) → a ∈ E) :
    auxDef_8983 a ≤ ∑ i, auxDef_8983 (x i) := by
  have hsub : {O : aux_sym_122 | a ∉ O.aux_sym_3254} ⊆ {O : aux_sym_122 | ∃ i, x i ∉ O.aux_sym_3254} := by
    intro O hO
    by_contra aux_sym_8036
    exact hO (h O.aux_sym_3254 fun i => by
      by_contra hi
      exact aux_sym_8036 ⟨i, hi⟩)
  have hle : ENNReal.ofReal (auxDef_8983 a) ≤ ENNReal.ofReal (∑ i, auxDef_8983 (x i)) := by
    rw [ennreal_eq_lem_2]
    exact (aux_le_lem_6711 hsub).trans (ennreal_sum_le_lem_3 x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem le_of_intermediate_field_lem_3 (K : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, auxDef_8983 a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, auxDef_8983 (b i : aux_sym_7787), fun a ha => sum_le_of_subfield_lem (fun i => (b i : aux_sym_7787)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : aux_sym_7787) * (b i : aux_sym_7787) := by
    have h := congrArg (fun y : K => (y : aux_sym_7787)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem aux_sym_2048 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) : Real.log |(discr (aux_sym_349.gen x).F : ℝ)| ≤
    (finrank ℚ (aux_sym_349.gen x).F : ℝ) ^ 3 * ∑ i, auxDef_8983 (x i) := by
  classical
  have hx : ∀ (E : Subfield aux_sym_7787), (∀ i, x i ∈ E) → ∀ a ∈ (aux_sym_349.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize aux_sym_349.gen x = K at hx ⊢
  have aux_sym_1531 := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (AuxNs5023.AuxNs1361.aux_lem_14424 K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, aux_sym_1531⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_1531)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 aux_sym_7858 using fun p : s => place_lt_of_prime_lem (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (ennreal_eq_of_place_finset_lem K (Finset.univ.image w)).ge.trans ((aux_le_lem_6711 fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.aux_lem_6753 O 1 (y p)).2 (by simpa using l))
    have a2 := O.aux_lem_15232.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.aux_eq_lem_4162 O, ← hp, e1] at a2
    exact (aux_sym_7858 p).not_ge (hp ▸ (K.aux_lem_6753 O (y p) (p : ℕ)).2 (by simpa using a2))).trans (ennreal_sum_le_lem_3 x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [aux_sym_349.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, aux_decl_299 (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (log_le_of_place_lem_11 (w p)).2.1.trans (log_le_of_place_lem_11 (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [auxDef_8983]; push_cast; ring


end
end aux_sym_10583
