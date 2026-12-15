module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.MatrixLinear.MatrixLinearNs1810AbelianHeightsPrime
public import Proofs.ArtinGalois.MatrixLinearNs1810ArtinGaloisMem
public import Proofs.MatrixLinear.MatrixLinearNs1810MatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial AbcStatement

namespace MatrixLinearNs1810

theorem polynomial_rings_eq_zero_lem_228 (P : Pair) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0) {F : Type} [Field F] [NumberField F]
    (z : Fin (P.M + 1) → F) : P.IsPrimeSpectrumIdealNormIdealLtPred4 z = 0 := by
  obtain ⟨j₀, -⟩ := P.proper
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ ∀ j, ∃ b, v.valuation F (aeval z (P.g j)) < v.valuation F (z b) ^ P.deg j := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 j₀
    rw [(hg j₀).1, (hg j₀).2] at hb
    simp at hb
  simp [Pair.IsPrimeSpectrumIdealNormIdealLtPred4, h]

theorem polynomial_rings_not_lem_16 (h_step_hyp_53104 : IsSumLePred70) (P : Pair) (hn : 0 < P.n) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0)
    (f : Fin (P.n + 1) → P.K) (hf : ∀ i, P.IsSumProdExistsPred2 1 0 (f i))
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0)
    (hspec : ∃ (F' : Type) (_ : Field F') (_ : NumberField F'),
      ∀ A : Subalgebra ℚ P.K, A.FG → Nonempty (A →ₐ[ℚ] F')) : False := by
  obtain ⟨F', _, _, hF'⟩ := hspec
  obtain ⟨U, hU⟩ := h_step_hyp_53104 P 1 f hn hf hind F' 0
  obtain ⟨φ⟩ := hF' U.A U.fg
  have h := hU φ
  rw [polynomial_rings_eq_zero_lem_228 P hg] at h
  exact lt_irrefl _ h

variable {C : Type} [Field C] [CharZero C] {r N : ℕ}

def SchemesCurvesStruct8 (y : Fin (r + 1) → C) (γ : Fin N → C) : IntermediateField ℚ C :=
  IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ))

theorem polynomial_rings_mem_lem_98 (y : Fin (r + 1) → C) (γ : Fin N → C) (l : Fin (r + 1)) :
    y l ∈ SchemesCurvesStruct8 y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inl l, rfl⟩

theorem polynomial_rings_mem_lem_638 (y : Fin (r + 1) → C) (γ : Fin N → C) (j : Fin N) :
    γ j ∈ SchemesCurvesStruct8 y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩

open Classical in
def artinGaloisDef_50 (y : Fin (r + 1) → C) (γ : Fin N → C) (matrix_det_prod_ne_zero_lem : Fin (N + 1) × Fin (r + 1)) : C :=
  (Fin.cons 1 γ : Fin (N + 1) → C) matrix_det_prod_ne_zero_lem.1 * if y matrix_det_prod_ne_zero_lem.2 = 0 then 1 else y matrix_det_prod_ne_zero_lem.2

theorem matrix_linear_mem_lem_1166 (y : Fin (r + 1) → C) (γ : Fin N → C) (matrix_det_prod_ne_zero_lem : Fin (N + 1) × Fin (r + 1)) :
    artinGaloisDef_50 y γ matrix_det_prod_ne_zero_lem ∈ SchemesCurvesStruct8 y γ := by
  refine mul_mem ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) matrix_det_prod_ne_zero_lem.1
    · simpa using one_mem _
    · simpa using polynomial_rings_mem_lem_638 y γ j
  · split_ifs
    · exact one_mem _
    · exact polynomial_rings_mem_lem_98 y γ _

theorem witt_subspace_ne_zero_lem_272 {y : Fin (r + 1) → C} {γ : Fin N → C} (hγ : ∀ j, γ j ≠ 0) (matrix_det_prod_ne_zero_lem : Fin (N + 1) × Fin (r + 1)) :
    artinGaloisDef_50 y γ matrix_det_prod_ne_zero_lem ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) matrix_det_prod_ne_zero_lem.1
    · simp
    · simpa using hγ j
  · split_ifs with h
    · exact one_ne_zero
    · exact h

def cardDef_6 (o : Fin (r + 1)) : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
  let e : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
    (finCongr (by ring)).trans finProdFinEquiv.symm
  e.trans (Equiv.swap (e 0) (0, o))

theorem polynomial_rings_eq_lem_7410 (o : Fin (r + 1)) : cardDef_6 (N := N) o 0 = (0, o) := by
  simp [cardDef_6]

theorem matrix_linear_eq_zero_lem_1102 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    artinGaloisDef_50 y γ (0, o) = 1 := by
  simp [artinGaloisDef_50, hyo]

theorem artin_galois_eq_lem_10368 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i => artinGaloisDef_50 y γ (cardDef_6 o i)) = SchemesCurvesStruct8 y γ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact matrix_linear_mem_lem_1166 y γ _
  · rintro _ ⟨l | j, rfl⟩
    · by_cases hl : y l = 0
      · simp [hl]
      · refine IntermediateField.subset_adjoin _ _ ⟨(cardDef_6 o).symm (0, l), ?_⟩
        simp [artinGaloisDef_50, hl]
    · refine IntermediateField.subset_adjoin _ _ ⟨(cardDef_6 o).symm (j.succ, o), ?_⟩
      simp [artinGaloisDef_50, hyo]

theorem polynomial_rings_eq_lem_4728 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨artinGaloisDef_50 y γ (cardDef_6 o i), matrix_linear_mem_lem_1166 y γ _⟩ : SchemesCurvesStruct8 y γ)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨artinGaloisDef_50 y γ (cardDef_6 o i), matrix_linear_mem_lem_1166 y γ _⟩ : SchemesCurvesStruct8 y γ))).map (SchemesCurvesStruct8 y γ).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (artin_galois_eq_lem_10368 γ hyo).symm ▸ z.2
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := hz
  exact (Subtype.ext h_eq_hyp_7932 : z' = z) ▸ hz'

def mvpoly_poly_eq_lem_28 (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (hyo : y o = 1) (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) (SchemesCurvesStruct8 y γ) (Derivation ℚ (SchemesCurvesStruct8 y γ) (SchemesCurvesStruct8 y γ))) : Pair where
  K := SchemesCurvesStruct8 y γ
  M := N * (r + 1) + r
  x i := ⟨artinGaloisDef_50 y γ (cardDef_6 o i), matrix_linear_mem_lem_1166 y γ _⟩
  x_zero := Subtype.ext (by simp [polynomial_rings_eq_lem_7410, matrix_linear_eq_zero_lem_1102 γ hyo])
  x_ne i h := witt_subspace_ne_zero_lem_272 hγ _ (congrArg Subtype.val h)
  adjoin_x := polynomial_rings_eq_lem_4728 γ hyo
  n := n
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def mvpolyPolyDef_1234 (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (b : Fin (N * (r + 1) + r + 1)) :
    Subalgebra ℚ C :=
  Algebra.adjoin ℚ (Set.range fun i => artinGaloisDef_50 y γ (cardDef_6 o i) / artinGaloisDef_50 y γ (cardDef_6 o b))

theorem polynomial_rings_iff_lem_188 {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin n) (SchemesCurvesStruct8 y γ) (Derivation ℚ (SchemesCurvesStruct8 y γ) (SchemesCurvesStruct8 y γ)))
    (b : Fin (N * (r + 1) + r + 1)) (z : SchemesCurvesStruct8 y γ) :
    z ∈ (mvpoly_poly_eq_lem_28 y γ o hyo hγ deriv_sum_eq_of_coeff_lem).artin_galois_eq_lem_7100 b ↔ (z : C) ∈ mvpolyPolyDef_1234 y γ o b := by
  have mvpoly_poly_coeff_eq_lem_106 : (Algebra.adjoin ℚ (Set.range fun i => (mvpoly_poly_eq_lem_28 y γ o hyo hγ deriv_sum_eq_of_coeff_lem).x i / (mvpoly_poly_eq_lem_28 y γ o hyo hγ deriv_sum_eq_of_coeff_lem).x b)).map
      (SchemesCurvesStruct8 y γ).val = mvpolyPolyDef_1234 y γ o b := by
    refine (AlgHom.map_adjoin _ _).trans (congrArg _ (Set.ext fun w => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  constructor
  · intro hz
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [← mvpoly_poly_coeff_eq_lem_106] at hz
    obtain ⟨z', hz', h_eq_hyp_7932⟩ := hz
    exact (Subtype.ext h_eq_hyp_7932 : z' = z) ▸ hz'

theorem polynomial_rings_eq_zero_lem_242 {t : C} (ht : IsAlgebraic ℚ t) (h0 : t ≠ 0) : t ∈ Algebra.adjoin ℚ {t⁻¹} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht.inv]
  simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t⁻¹)

open Classical in
theorem polynomial_rings_eq_zero_lem_34 (y : Fin (r + 1) → C) (γ : Fin N → C) (j j' : Fin (N + 1)) (l l' : Fin (r + 1)) :
    artinGaloisDef_50 y γ (j, l) / artinGaloisDef_50 y γ (j', l') =
      ((Fin.cons 1 γ : Fin (N + 1) → C) j / (Fin.cons 1 γ : Fin (N + 1) → C) j') *
        ((if y l = 0 then 1 else y l) / if y l' = 0 then 1 else y l') := by
  simp only [artinGaloisDef_50]
  ring

theorem polynomial_rings_exists_lem_750 {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) (h_le_hyp_11354 : ∀ j, IsAlgebraic ℚ (γ j)) (b : Fin (N * (r + 1) + r + 1)) :
    (∀ j, γ j ∈ mvpolyPolyDef_1234 y γ o b) ∧ ∃ c, y c ≠ 0 ∧ ∀ l, y l / y c ∈ mvpolyPolyDef_1234 y γ o b := by
  classical
  obtain ⟨⟨j', l'⟩, hb⟩ : ∃ p, cardDef_6 (N := N) o b = p := ⟨_, rfl⟩
  have gen : ∀ matrix_det_prod_ne_zero_lem, artinGaloisDef_50 y γ matrix_det_prod_ne_zero_lem / artinGaloisDef_50 y γ (j', l') ∈ mvpolyPolyDef_1234 y γ o b := fun matrix_det_prod_ne_zero_lem =>
    Algebra.subset_adjoin ⟨(cardDef_6 o).symm matrix_det_prod_ne_zero_lem, by simp [hb]⟩
  set g : Fin (N + 1) → C := Fin.cons 1 γ with hg
  have hg0 : ∀ j, g j ≠ 0 := fun j => Fin.cases (by simp [hg]) (fun j => by simpa [hg] using hγ j) j
  have hga : ∀ j, IsAlgebraic ℚ (g j) := fun j => Fin.cases (by simpa [hg] using isAlgebraic_one)
    (fun j => by simpa [hg] using h_le_hyp_11354 j) j
  have hu0 : (if y l' = 0 then (1 : C) else y l') ≠ 0 := by split_ifs with h <;> simp [h]
  have hinv : (g j')⁻¹ ∈ mvpolyPolyDef_1234 y γ o b := by
    have := gen (0, l')
    rw [polynomial_rings_eq_zero_lem_34, div_self hu0, mul_one] at this
    simpa [hg] using this
  have hj' : g j' ∈ mvpolyPolyDef_1234 y γ o b :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv) (polynomial_rings_eq_zero_lem_242 (hga j') (hg0 j'))
  have h_ne_zero_hyp_298 : ∀ j, g j ∈ mvpolyPolyDef_1234 y γ o b := by
    intro j
    have h1 := gen (j, l')
    rw [polynomial_rings_eq_zero_lem_34, div_self hu0, mul_one] at h1
    have := mul_mem h1 hj'
    rwa [div_mul_cancel₀ _ (hg0 j')] at this
  refine ⟨fun j => by simpa [hg] using h_ne_zero_hyp_298 j.succ, ?_⟩
  by_cases hl' : y l' = 0
  · refine ⟨o, by simp [hyo], fun l => ?_⟩
    rw [hyo, div_one]
    by_cases hl : y l = 0
    · rw [hl]; exact zero_mem _
    · have := gen (j', l)
      rw [polynomial_rings_eq_zero_lem_34, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this
  · refine ⟨l', hl', fun l => ?_⟩
    by_cases hl : y l = 0
    · rw [hl, zero_div]; exact zero_mem _
    · have := gen (j', l)
      rw [polynomial_rings_eq_zero_lem_34, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {k : Type} [Field k] [Algebra k C] {σ : Type} (S : Subalgebra ℚ C)
    (hk : ∀ t : k, algebraMap k C t ∈ S) {v : σ → C} (core_arithmetic_eq_lem_15176 : ∀ l, v l ∈ S) (c : MvPolynomial σ k) : aeval v c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp => simpa using mul_mem hp (core_arithmetic_eq_lem_15176 l)

section Transfer
variable {E : Type} [Field E] [CharZero E] [Algebra E C]

theorem sum_mem_lem_2000 {R A M ι : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem core_arithmetic_eq_lem_266 (K₀ : IntermediateField ℚ C) (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e))
    (δ : Derivation ℚ K₀ K₀) : ∃ Δ : Derivation E C C, ∀ t : K₀, Δ (t : C) = (δ t : C) := by
  obtain ⟨h_step_hyp_61374, h₀⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := ℚ) (C := K₀) (K := C) δ
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := E) (K := C) h_step_hyp_61374
    fun e => MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 h_step_hyp_61374 (hE e)
  exact ⟨v, fun t => (core_arithmetic_eq_lem_15176 _).trans (h₀ t)⟩

theorem sum_eq_lem_1888 (K₀ : IntermediateField ℚ C) {m : ℕ} {t : Fin m → K₀} (ht : IsTranscendenceBasis ℚ t)
    (b' : Basis (Fin m) K₀ (Derivation ℚ K₀ K₀)) (hb' : ∀ i j, b' i (t j) = if i = j then 1 else 0)
    (u : Derivation ℚ C C) (s : K₀) : u (s : C) = ∑ i, u (t i : C) * (b' i s : C) := by
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := K₀) (K := C) ht
  have key : ∀ (D : Derivation ℚ K₀ C) (s : K₀), D s = ∑ i, D (t i) * b i s := by
    intro D s
    let ev : K₀ → (Derivation ℚ K₀ C →ₗ[C] C) := fun s =>
      { toFun := fun D => D s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrep : ∀ j, b.repr D j = D (t j) := by
      intro j
      have h := congrArg (ev (t j)) (b.sum_repr D)
      simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, hb, smul_eq_mul] at h
      simpa using h
    have h := congrArg (ev s) (b.sum_repr D)
    simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h
    rw [← h]
    simp [hrep]
  have h_mem_hyp_3858 : ∀ i, ((b' i s : K₀) : C) = b i s := by
    intro i
    have := key ((Algebra.linearMap K₀ C).compDer (b' i)) s
    simp [Derivation.coe_comp, hb'] at this
    simpa using this
  have := key (u.compAlgebraMap K₀) s
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [IntermediateField.algebraMap_apply] at this
  rw [this]
  simp [h_mem_hyp_3858]

theorem polynomial_rings_prop_of_sum_lem_22 (K₀ : IntermediateField ℚ C)
    (hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤)
    (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e)) {p m' : ℕ} (V : Fin p → Fin m' → K₀) (z : Fin m' → K₀)
    (coeff_ne_zero_of_val_lem : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0)
    (h_scheme_eq_hyp_10 : ∀ D, MatrixLinearNs836 (fun (D : Derivation E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0) :
    (∃ D : Derivation ℚ K₀ K₀, D ≠ 0) ∧ (∀ D : Derivation ℚ K₀ K₀, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0) ∧
      ∀ D : Derivation ℚ K₀ K₀, (∀ u : Derivation ℚ K₀ K₀, ∃ s : Derivation ℚ K₀ K₀,
        ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0 := by
  obtain ⟨m, ξ, hξ⟩ := hfg
  obtain ⟨n, t, ht⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (E := ℚ) (C := K₀) (K := K₀) hξ
  obtain ⟨b', hb'⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := K₀) (K := K₀) ht
  have hres : ∀ (u : Derivation E C C) (s : K₀), u (s : C) = ∑ i, u (t i : C) * (b' i s : C) :=
    fun u s => sum_eq_lem_1888 K₀ ht b' hb' (u.restrictScalars ℚ) s
  have hW : ∀ (Δ : Derivation E C C) (δ : Derivation ℚ K₀ K₀), (∀ s : K₀, Δ (s : C) = (δ s : C)) →
      ∀ i, ∑ l, (V i l : C) * Δ (z l : C) = ((∑ l, V i l * δ (z l) : K₀) : C) := by
    intro Δ δ h i
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [h]
  have h_le_hyp_8298 : ∀ (u : Derivation E C C) i,
      ∑ l, (V i l : C) * u (z l : C) = ∑ j, u (t j : C) * ((∑ l, V i l * b' j (z l) : K₀) : C) := by
    intro u i
    have h1 : ∀ l, (V i l : C) * u (z l : C) = ∑ j, (V i l : C) * (u (t j : C) * (b' j (z l) : C)) :=
      fun l => by rw [hres u (z l), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [IntermediateField.coe_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    obtain ⟨D, hD⟩ := coeff_ne_zero_of_val_lem
    refine hD (hinj D (funext fun i => ?_))
    rw [h_le_hyp_8298]
    simp [h (b' _)]
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := core_arithmetic_eq_lem_266 K₀ hE δ
    have h0 : Δ = 0 := hinj Δ (funext fun i => by rw [hW Δ δ hΔ i, hδ i]; simp)
    ext s
    rw [← hΔ, h0]
    simp
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := core_arithmetic_eq_lem_266 K₀ hE δ
    choose S hS using fun j => hδ (b' j)
    choose B hB using fun j => core_arithmetic_eq_lem_266 K₀ hE (b' j)
    choose B' hB' using fun j => core_arithmetic_eq_lem_266 K₀ hE (S j)
    have h0 : Δ = 0 := by
      refine h_scheme_eq_hyp_10 Δ fun u => ⟨∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j), funext fun i => ?_⟩
      show Δ (∑ l, (V i l : C) * u (z l : C)) =
        ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C)
      have hR : ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C) =
          ∑ j, (Δ (u (t j : C)) * ((∑ l, V i l * b' j (z l) : K₀) : C) +
            u (t j : C) * ((∑ l, V i l * S j (z l) : K₀) : C)) := by
        simp_rw [sum_mem_lem_2000, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hW _ _ (hB j) i, ← hW _ _ (hB' j) i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hR, h_le_hyp_8298 u i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, hΔ, hS j i, smul_eq_mul, smul_eq_mul]
      ring
    ext s
    rw [← hΔ, h0]
    simp

end Transfer

theorem polynomial_rings_prop_of_mvpoly_poly_lem_664 (h_step_hyp_53104 : IsSumLePred70) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    {E C : Type} [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] {o : Fin (r + 1)} {y : Fin (r + 1) → C} (hy : ω.IsAbelianHeightsEqZeroPred8 o y) {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (coeff_ne_zero_of_val_lem : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ a, lam i a • ω.value_2 a o y D) = 0 → D = 0)
    (h_scheme_eq_hyp_10 : ∀ D, MatrixLinearNs836 (fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value_2 a o y D) D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (hd : IsMvpolyPolyExistsPred158 F y) : False := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let matrixLinearDef_962 := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (matrixLinearDef_962 i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let h_step_hyp_54090 : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (h_step_hyp_54090 j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, h_step_hyp_54090, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have h_le_hyp_11354 : ∀ j, IsAlgebraic ℚ (γ j) := fun j => hE _
  have h_step_hyp_46566 : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, h_step_hyp_54090, h]⟩
  have val_fld_4140 : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := h_step_hyp_46566 (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← matrixLinearDef_962.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using h_step_hyp_46566 (Fin.castAdd _ i)
  have hyo : y o = 1 := hy.2.1
  set K₀ := SchemesCurvesStruct8 y γ with hK₀
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => polynomial_rings_mem_lem_638 y γ j)
  have hV : ∀ i l, ∑ a, algebraMap E C (lam i a) * aeval y (ω.c a o l) ∈ K₀ := fun i l =>
    sum_mem fun a _ => mul_mem (hGK (val_fld_4140 i a))
      (artin_galois_mem_of_mvpoly_poly_lem_90 K₀.toSubalgebra (fun t => hGK (hk t)) (polynomial_rings_mem_lem_98 y γ) _)
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let z : Fin (r + 1) → K₀ := fun l => ⟨y l, polynomial_rings_mem_lem_98 y γ l⟩
  have h_le_hyp_4532 : ∀ D : Derivation E C C,
      (fun i => ∑ a, lam i a • ω.value_2 a o y D) = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    simp only [PolynomialRingsNs1216.value_2, Algebra.smul_def, Finset.mul_sum, V, z, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, polynomial_rings_eq_lem_4728 γ hyo⟩
  obtain ⟨h_nonempty_hyp_30, h_step_hyp_3516, h_step_hyp_42880⟩ := polynomial_rings_prop_of_sum_lem_22 K₀ hfg hE V z coeff_ne_zero_of_val_lem
    (fun D hD => hinj D (by rw [h_le_hyp_4532]; exact hD)) (fun D hD => h_scheme_eq_hyp_10 D (by rw [funext h_le_hyp_4532]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨n, deriv_sum_eq_of_coeff_lem, J, hn, -, hind⟩ := matrix_linear_exists_of_sum_lem_6 hK V z h_nonempty_hyp_30 h_step_hyp_3516 h_step_hyp_42880
  refine polynomial_rings_not_lem_16 h_step_hyp_53104 (mvpoly_poly_eq_lem_28 y γ o hyo hγ deriv_sum_eq_of_coeff_lem) hn (fun _ => ⟨rfl, rfl⟩)
    (fun s => (Matrix.of fun i j => ∑ l, V (J s i) l * deriv_sum_eq_of_coeff_lem j (z l)).det) (fun s => ?_) hind ?_
  · refine matrix_det_eq_of_prime_sum_lem (mvpoly_poly_eq_lem_28 y γ o hyo hγ deriv_sum_eq_of_coeff_lem) 
      (fun (i : Fin n) (D : Derivation ℚ K₀ K₀) => ∑ l, V (J s i) l * D (z l)) fun b q i => ?_
    obtain ⟨h_step_hyp_3590, c, hc0, hc⟩ := polynomial_rings_exists_lem_750 hyo hγ h_le_hyp_11354 b
    have h_cont_hyp_150 : Algebra.adjoin ℚ (Set.range γ) ≤ mvpolyPolyDef_1234 y γ o b :=
      Algebra.adjoin_le (Set.range_subset_iff.2 h_step_hyp_3590)
    have hsK : ∀ l, y l / y c ∈ K₀ := fun l =>
      div_mem (polynomial_rings_mem_lem_98 y γ l) (polynomial_rings_mem_lem_98 y γ c)
    have h_le_hyp_12520 : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈
        mvpolyPolyDef_1234 y γ o b := fun l =>
      sum_mem fun a _ => mul_mem (h_cont_hyp_150 (val_fld_4140 _ a)) (artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun t => h_cont_hyp_150 (hk t)) hc _)
    have hRK : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈ K₀ :=
      fun l => sum_mem fun a _ => mul_mem (hGK (val_fld_4140 _ a)) (artin_galois_mem_of_mvpoly_poly_lem_90 K₀.toSubalgebra (fun t => hGK (hk t)) hsK _)
    refine ⟨r + 1, fun l => ⟨_, hRK l⟩, fun l => ⟨_, hsK l⟩, fun l => ⟨1, ?_, ?_⟩,
      fun l => (polynomial_rings_iff_lem_188 hyo hγ deriv_sum_eq_of_coeff_lem b ⟨_, hsK l⟩).2 (hc l), fun D => ?_⟩
    · exact (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top
    · exact mul_mem (Subtype.mem _) ((polynomial_rings_iff_lem_188 hyo hγ deriv_sum_eq_of_coeff_lem b ⟨_, hRK l⟩).2 (h_le_hyp_12520 l))
    · obtain ⟨D', rfl⟩ : ∃ D' : Derivation ℚ K₀ K₀, D' = D := ⟨D, rfl⟩
      obtain ⟨Δ, hΔ⟩ := core_arithmetic_eq_lem_266 K₀ hE D'
      apply Subtype.val_injective
      have h1 := congrFun (h_le_hyp_4532 Δ) (J s i)
      have h2 : ∀ a, ω.value_2 a o y Δ = ∑ l, aeval (fun j => y j / y c) (ω.c a c l) * Δ (y l / y c) := by
        intro a
        have := PolynomialRingsNs1216.sum_mem_lem_1618 hρ hy hc0 a (Δ.restrictScalars k)
        simpa [hΛ c, Derivation.coe_restrictScalars] using this
      show ((∑ l, V (J s i) l * D' (z l) : K₀) : C) =
        ((∑ l, (⟨_, hRK l⟩ : K₀) * D' ⟨y l / y c, hsK l⟩ : K₀) : C)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
      rw [← h1]
      simp only [Algebra.smul_def, h2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  · refine artin_galois_prop_of_mvpoly_poly_lem_26 F y hd h_step_hyp_54090 (SchemesCurvesStruct8 y γ).val.toRingHom fun t => ?_
    obtain ⟨t, rfl⟩ : ∃ t' : K₀, t' = t := ⟨t, rfl⟩
    have ht : (t : C) ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ)) := t.2
    rw [IntermediateField.mem_adjoin_iff_div] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := ht
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hb
    by_cases hQ : aeval (Sum.elim y γ) Q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      change (t : C) * _ = _
      rw [hab, hQ]
      simp
    · exact ⟨P, Q, hQ, by change (t : C) * _ = _; rw [hab]; exact div_mul_cancel₀ _ hQ⟩

end MatrixLinearNs1810

theorem polynomial_rings_eq_lem_2338 : MatrixLinearNs1810 := by
  intro h_step_hyp_53104 k _ _ r ι ρ hρ ω hΛ E C _ _ _ _ _ _ _ o y hy p lam w coeff_ne_zero_of_val_lem hinj h_scheme_eq_hyp_10 F hF hd
  exact MatrixLinearNs1810.polynomial_rings_prop_of_mvpoly_poly_lem_664 h_step_hyp_53104 hρ ω hΛ hy lam coeff_ne_zero_of_val_lem hinj h_scheme_eq_hyp_10 F hd

end Corollaries.LogCotangent
