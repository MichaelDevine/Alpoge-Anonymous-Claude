import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
import Proofs.PolynomialRings.PolynomialRingsNsNorm

namespace PolynomialRingsNs
open MvPolynomial NumberField Height Filter
noncomputable section

structure ArtinGaloisNs56 (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ] where
  val : ℕ → Φ → ArtinGaloisStruct462
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap ArtinGaloisStruct462 Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield ArtinGaloisStruct462, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def ideal_prime_eq_zero_lem (K : Subfield ArtinGaloisStruct462) (c : ArtinGaloisStruct462) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem polynomial_rings_eq_lem_5984 {K : Subfield ArtinGaloisStruct462} {c : ArtinGaloisStruct462} (h : c ∈ K) : (ideal_prime_eq_zero_lem K c : ArtinGaloisStruct462) = c := by simp [ideal_prime_eq_zero_lem, h]
@[simp] theorem polynomial_rings_exists_lem_228 {K : Subfield ArtinGaloisStruct462} (c : K) : ideal_prime_eq_zero_lem K c = c := by simp [ideal_prime_eq_zero_lem]
theorem artin_galois_mem_lem_324 (s : Finset ArtinGaloisStruct462) : ∃ K : Subfield ArtinGaloisStruct462, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set ArtinGaloisStruct462)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set ArtinGaloisStruct462)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set ArtinGaloisStruct462) hc⟩
theorem polynomial_rings_eq_lem_4282 (K K' : Subfield ArtinGaloisStruct462) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ ArtinGaloisStruct462 := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ ArtinGaloisStruct462 := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem convex_measure_prop_lem_20 {σ : Type} (K : Subfield ArtinGaloisStruct462) (A : MvPolynomial σ ArtinGaloisStruct462) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (ideal_prime_eq_zero_lem K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, polynomial_rings_eq_lem_5984 (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev ArtinGaloisLocNs (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) ArtinGaloisStruct462

instance h_step_hyp_46604 (U : Ultrafilter ℕ) : Algebra ArtinGaloisStruct462 (ArtinGaloisLocNs U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ ArtinGaloisStruct462)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_368 (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → ArtinGaloisStruct462) (A : MvPolynomial ι ArtinGaloisStruct462) :
    aeval (fun i => ((fun n => w n i : ℕ → ArtinGaloisStruct462) : ArtinGaloisLocNs U)) A = ((fun n => eval (w n) A : ℕ → ArtinGaloisStruct462) : ArtinGaloisLocNs U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_828 {ι : Type} {A : MvPolynomial ι ArtinGaloisStruct462} {m : ℕ} (h : A.IsHomogeneous m) (c : ArtinGaloisStruct462)
    (y : ι → ArtinGaloisStruct462) : eval (fun i => c * y i) A = c ^ m * eval y A := matrix_linear_eq_lem_5798 h c y

theorem polynomial_rings_eq_lem_6746 {L κ : Type} [Field L] [Algebra ArtinGaloisStruct462 L] {F : IntermediateField ArtinGaloisStruct462 L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map ArtinGaloisStruct462 (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, core_arithmetic_eq_lem_15176, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ core_arithmetic_eq_lem_15176

namespace ArtinGaloisNs56
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (σ : ArtinGaloisNs56 U Φ)

theorem tensor_liouville_eq_zero_lem_2 : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem artin_galois_eq_zero_lem_6 : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def polynomialRingsDef_16 : Φ →ₐ[ArtinGaloisStruct462] ArtinGaloisLocNs U where
  toFun u := ((fun n => σ.val n u : ℕ → ArtinGaloisStruct462) : ArtinGaloisLocNs U)
  map_one' := Germ.coe_eq.2 σ.tensor_liouville_eq_zero_lem_2
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.artin_galois_eq_zero_lem_6
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem artin_galois_mem_lem_6 (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.polynomialRingsDef_16 a)
theorem abs_ne_zero_lem (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.polynomialRingsDef_16 a)
theorem artin_galois_eq_zero_lem_8 (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.polynomialRingsDef_16 a i)
theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.artin_galois_eq_zero_lem_6
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem poly_eventually_lem_4 (t : Φ) (p : Polynomial ArtinGaloisStruct462) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap ArtinGaloisStruct462 Φ c) (t ^ i), σ.const c, σ.artin_galois_eq_zero_lem_8 t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def polynomialRingsDef_34 (K : Subfield ArtinGaloisStruct462) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.tensor_liouville_eq_zero_lem_2.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.artin_galois_eq_zero_lem_6.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.artin_galois_mem_lem_6 a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.abs_ne_zero_lem a] with n h1 h2 using h2 ▸ inv_mem h1

def core_arithmetic_eq_lem_4396 (K : Subfield ArtinGaloisStruct462) (n : ℕ) (u : Φ) : K := ideal_prime_eq_zero_lem K (σ.val n u)

def PolynomialRingsNs640 {ι : Type} (y : ι → Φ) (z : ℕ → ι → ArtinGaloisStruct462) : Prop :=
  ∀ᶠ n in U, ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem polynomial_rings_iff_lem_16 {K : Subfield ArtinGaloisStruct462} {c : ArtinGaloisStruct462} : algebraMap ArtinGaloisStruct462 Φ c ∈ σ.polynomialRingsDef_34 K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem polynomial_rings_ne_zero_lem_4 {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.polynomialRingsDef_16).2 hu (Germ.coe_eq.2 h)
theorem mvpoly_poly_mem_lem_304 {ι : Type} (y : ι → Φ) (A : MvPolynomial ι ArtinGaloisStruct462) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.polynomialRingsDef_16 A).trans (polynomial_rings_eq_of_mvpoly_poly_lem_368 U (fun n i => σ.val n (y i)) A))
theorem primePrimeDef {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι ArtinGaloisStruct462, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.mvpoly_poly_mem_lem_304 y A, σ.artin_galois_eq_zero_lem_6] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_26 {K : Subfield ArtinGaloisStruct462} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.polynomialRingsDef_34 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n (aeval y (map K.subtype A)) = eval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, core_arithmetic_eq_lem_4396, polynomial_rings_eq_lem_5984 h2]
  filter_upwards [key, σ.mvpoly_poly_mem_lem_304 y (map K.subtype A)] with n h1 h2
  rw [core_arithmetic_eq_lem_4396, h2, h1]
  exact polynomial_rings_exists_lem_228 _
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_4 {K : Subfield ArtinGaloisStruct462} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.polynomialRingsDef_34 K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n (aeval y A) = aeval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) A := by
  have h := σ.polynomial_rings_eventually_of_mvpoly_poly_lem_26 y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ ArtinGaloisStruct462), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_6 {K : Subfield ArtinGaloisStruct462} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.polynomialRingsDef_34 K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n (aeval y (map K.subtype A)) = eval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) A := σ.polynomial_rings_eventually_of_mvpoly_poly_lem_26 y hy A
theorem PolynomialRingsNs640.coeff_deg_eq_zero_of_mvpoly_poly_lem_2 {σ : ArtinGaloisNs56 U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → ArtinGaloisStruct462} (h : σ.PolynomialRingsNs640 y z)
    {A : MvPolynomial ι ArtinGaloisStruct462} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.mvpoly_poly_mem_lem_304 y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, polynomial_rings_eq_of_mvpoly_poly_lem_828 hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.artin_galois_eq_zero_lem_6] with n h1 h2 using h1.2 h2
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.polynomial_rings_ne_zero_lem_4 coeff_ne_zero_of_val_lem))).exists
    exact h3 (h1.1 h2)
theorem log_height_tendsto_eq_lem {t : Φ} (ht : Transcendental ArtinGaloisStruct462 t) (K : Subfield ArtinGaloisStruct462) [NumberField K] (hK : t ∈ σ.polynomialRingsDef_34 K) :
    Tendsto (fun n => logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n t ≠ c := fun c => by
    have h0 : t + -algebraMap ArtinGaloisStruct462 Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.polynomial_rings_ne_zero_lem_4 h0, σ.add t (-algebraMap ArtinGaloisStruct462 Φ c), σ.artin_galois_mem_lem_6 (algebraMap ArtinGaloisStruct462 Φ c),
      σ.const c] with n a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 e
    rw [a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, ← e, core_arithmetic_eq_lem_4396, polynomial_rings_eq_lem_5984 a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem polynomial_rings_le_lem [MatrixLinearNs232 ArtinGaloisStruct462 Φ] {t : Φ} (ht : Transcendental ArtinGaloisStruct462 t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], (∀ g ∈ G, g ∈ σ.polynomialRingsDef_34 K) →
      ∀ᶠ n in U, logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n u) ≤ c * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) := by
  classical
  have := matrix_linear_eq_lem_1434 ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial ArtinGaloisStruct462, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval ArtinGaloisStruct462 t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap ArtinGaloisStruct462 Φ))), fun K _ hG => ?_⟩
  have cardSumDef_10 := hG t (Finset.mem_insert_self _ _)
  have h_step_hyp_31588 := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.polynomial_rings_iff_lem_16.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have IsPolyCoeffNatDegLePred6 : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => log_height_nat_deg_le_of_poly_lem (q i)
  obtain ⟨C0, val_fld_5594⟩ := log_height_sum_ne_zero_lem_2 (K := K) (n := d)
  filter_upwards [cardSumDef_10, h_step_hyp_31588, eventually_all.2 fun i => σ.poly_eventually_lem_4 t (p i), σ.polynomial_rings_ne_zero_lem_4 hlast,
    σ.sum_mem_lem_4 Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.artin_galois_eq_zero_lem_6,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.artin_galois_eq_zero_lem_8 u i,
    (σ.log_height_tendsto_eq_lem ht K cardSumDef_10).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288
  have mvpoly_poly_eq_lem_1986 : ∀ i, K.subtype ((q i).eval (σ.core_arithmetic_eq_lem_4396 K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← polynomial_rings_eq_lem_5984 a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have polynomial_rings_eq_lem_4406 : (q (Fin.last d)).eval (σ.core_arithmetic_eq_lem_4396 K n t) ≠ 0 := fun e => polynomial_rings_le_lem_1128 (by rw [← mvpoly_poly_eq_lem_1986, e, map_zero])
  have polynomial_rings_eq_lem_3516 := val_fld_5594 (fun i => (q i).eval (σ.core_arithmetic_eq_lem_4396 K n t)) (σ.core_arithmetic_eq_lem_4396 K n u) (fun e => polynomial_rings_eq_lem_4406 (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, polynomial_rings_exists_lem_148] at polynomial_rings_le_lem_1056
      rw [map_zero, map_sum, polynomial_rings_le_lem_1056]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, mvpoly_poly_eq_lem_1986, a7, core_arithmetic_le_lem_6554, Subfield.coe_subtype, core_arithmetic_eq_lem_4396, polynomial_rings_eq_lem_5984 a2]))
  have polynomial_rings_exists_lem_690 := (log_height_sum_le_lem_6 (fun i => (q i).eval (σ.core_arithmetic_eq_lem_4396 K n t)) polynomial_rings_eq_lem_4406).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.core_arithmetic_eq_lem_4396 K n t)
    have c2 := hC (Fin.last d) (σ.core_arithmetic_eq_lem_4396 K n t)
    have matrix_linear_eq_lem_12938 := logHeight₁_mul_le ((q i).eval (σ.core_arithmetic_eq_lem_4396 K n t)) ((q (Fin.last d)).eval (σ.core_arithmetic_eq_lem_4396 K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at matrix_linear_eq_lem_12938
    rw [IsPolyCoeffNatDegLePred6] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at polynomial_rings_exists_lem_690
  linarith
end ArtinGaloisNs56

theorem polynomial_rings_eq_lem_6866 {A : MatrixLinearNs2040 ArtinGaloisStruct462 2} (hA : PolynomialRingsNs232 A) : MvpolyPolyStruct90 {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y') = ⊤ := by
    refine polynomial_rings_eq_lem_6746 y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range y')) (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y')))⟩
  have : FaithfulSMul ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent ArtinGaloisStruct462 fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ArtinGaloisStruct462 y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) ArtinGaloisStruct462 := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra ArtinGaloisStruct462 M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr ArtinGaloisStruct462 (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (polynomial_rings_eq_of_mvpoly_poly_lem_828 hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem polynomial_rings_exists_lem_742 (U : Ultrafilter ℕ) (K : Subfield ArtinGaloisStruct462) [NumberField K] {ι : Type} (w : ℕ → ι → ArtinGaloisStruct462)
    (hw : ∀ n i, w n i ∈ K) (g : ArtinGaloisLocNs U)
    (hg : g ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range fun i => ((fun n => w n i : ℕ → ArtinGaloisStruct462) : ArtinGaloisLocNs U))) :
    ∃ (K' : Subfield ArtinGaloisStruct462) (f : ℕ → ArtinGaloisStruct462), NumberField K' ∧ (f : ArtinGaloisLocNs U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := artin_galois_mem_lem_324 {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, polynomial_rings_eq_lem_4282 K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, polynomial_rings_eq_lem_4282 K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem convex_measure_eq_zero_lem_962 {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield ArtinGaloisStruct462) [NumberField K] (z : ℕ → Fin (N + 1) → ArtinGaloisStruct462)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → ArtinGaloisStruct462, ∀ᶠ n in U, ∀ c : ArtinGaloisStruct462, z n ≠ c • p)
    (W : Set (MatrixLinearNs2040 ArtinGaloisStruct462 N)) (hW : IsMvpolyPolyMvpolyExistsPred10 W) (hd : MvpolyPolyStruct90 W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : ArtinGaloisNs1088 ArtinGaloisStruct462 N) (σ : ArtinGaloisNs56 U P.Φ), σ.PolynomialRingsNs640 P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → ArtinGaloisStruct462 := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → ArtinGaloisLocNs U := fun i => ((fun n => w n i : ℕ → ArtinGaloisStruct462) : ArtinGaloisLocNs U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range y) = ⊤ := polynomial_rings_eq_lem_6746 y le_rfl
  have matrix_linear_mem_lem_1702 : Algebra.trdeg ArtinGaloisStruct462 Φ ≤ 1 := hd (ArtinGaloisLocNs U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (polynomial_rings_eq_of_mvpoly_poly_lem_368 U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_828 hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i, Transcendental ArtinGaloisStruct462 (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : ArtinGaloisStruct462, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, matrix_linear_ne_lem_2.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : MatrixLinearNs232 ArtinGaloisStruct462 Φ := matrix_linear_prop_lem_1282 y htop matrix_linear_mem_lem_1702 matrix_linear_eq_zero_lem_1390
  choose K' f hK' hf hfK using fun u : Φ =>
    polynomial_rings_exists_lem_742 U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap ArtinGaloisStruct462 Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, polynomial_rings_eq_lem_4282 _ _, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v core_arithmetic_eq_lem_15176).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem prime_spectrum_ideal_prop_lem {N : ℕ} {U : Ultrafilter ℕ} (f : ArtinGaloisNs82 ArtinGaloisStruct462 N) {P' P : ArtinGaloisNs1088 ArtinGaloisStruct462 N} (σ' : ArtinGaloisNs56 U P'.Φ) (σ : ArtinGaloisNs56 U P.Φ)
    {z' z : ℕ → Fin (N + 1) → ArtinGaloisStruct462} (h' : σ'.PolynomialRingsNs640 P'.y z') (h : σ.PolynomialRingsNs640 P.y z)
    (hz : ∀ᶠ n in U, z n = f.matrix_linear_exists_lem_20 (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.matrix_linear_exists_lem_20 P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.matrix_linear_exists_lem_20 P'.y P.b) = σ'.val n (f.matrix_linear_exists_lem_20 P'.y i) := by
    filter_upwards [h', h, hz, σ.tensor_liouville_eq_zero_lem_2, eventually_all.2 fun i => σ'.mvpoly_poly_mem_lem_304 P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have mvpoly_poly_eq_lem_1986 : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.matrix_linear_exists_lem_20 P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', ArtinGaloisNs82.matrix_linear_exists_lem_20, ArtinGaloisNs82.matrix_linear_exists_lem_20, a3 i]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_828 (f.hom i) c' _
    have polynomial_rings_eq_lem_4406 := mvpoly_poly_eq_lem_1986 P.b
    rw [P.one, a2, mul_one] at polynomial_rings_eq_lem_4406
    refine ⟨fun h0 => hc (by rw [polynomial_rings_eq_lem_4406, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← mvpoly_poly_eq_lem_1986 i, polynomial_rings_eq_lem_4406]
    ring
  have coeff_ne_zero_of_val_lem : f.matrix_linear_exists_lem_20 P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.artin_galois_eq_zero_lem_6).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.polynomialRingsDef_16 ((f.matrix_linear_exists_lem_20 P'.y P.b)⁻¹ * f.matrix_linear_exists_lem_20 P'.y i) = σ.polynomialRingsDef_16 (P.y i) := fun i => by
    have h1 : σ.polynomialRingsDef_16 (P.y i) * σ'.polynomialRingsDef_16 (f.matrix_linear_exists_lem_20 P'.y P.b) = σ'.polynomialRingsDef_16 (f.matrix_linear_exists_lem_20 P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.polynomialRingsDef_16).2 coeff_ne_zero_of_val_lem)]
  have hmem : ∀ u, σ.polynomialRingsDef_16 u ∈ σ'.polynomialRingsDef_16.range := fun u => by
    have h1 : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range P.y) ≤ σ'.polynomialRingsDef_16.fieldRange.comap σ.polynomialRingsDef_16 :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.polynomialRingsDef_16 := σ'.polynomialRingsDef_16.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.matrix_linear_exists_lem_20 P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end PolynomialRingsNs
