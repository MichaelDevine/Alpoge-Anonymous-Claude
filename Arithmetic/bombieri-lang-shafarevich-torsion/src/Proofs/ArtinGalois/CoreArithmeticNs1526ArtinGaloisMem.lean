import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart7
import Proofs.WittSubspace.CoreArithmeticNs1526NormNeZero
import Proofs.WittSubspace.CoreArithmeticNs1526PrimeNormIff

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open SchemesCurvesGaloisNs4

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (CoreArithmeticNs2216 f)} {φ : CoreArithmeticNs2216 f →+* AlgebraicNumbers}

theorem artin_galois_mem_lem_756 {K : AlgClosureLoc10} {z w : AlgebraicNumbers} (S : Subalgebra ℚ AlgebraicNumbers) (hK : ∀ a ∈ K, a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem artin_galois_mem_lem_706 {K : AlgClosureLoc10} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ AlgebraicNumbers) (hβ : ∀ i, (β i : AlgebraicNumbers) ∈ S)
    (a : AlgebraicNumbers) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem norm_le_of_prime_lem_104 {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) {a : AlgebraicNumbers}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem ArtinGaloisNs766.norm_exists_of_prime_lem_16 (h : ArtinGaloisNs766 Z φ) {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p)
    (γ : RingAut AlgebraicNumbers) {t : CoreArithmeticNs2216 f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (coreArithmeticDef_2522 Z v)) - φ (coreArithmeticDef_2522 Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.witt_subspace_iff_lem.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem ArtinGaloisNs766.artin_galois_iff_lem_508 (h : ArtinGaloisNs766 Z φ) {K : AlgClosureLoc10} [NumberField K] {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → CoreArithmeticNs2216 f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : CoreArithmeticNs2216 f} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (φ δ)) :
    IsCoreArithmeticMemPred50 Z κ δ x y ↔ IsPrimeNormEqPred K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (mvpolyPolyDerivDef_4 f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut AlgebraicNumbers) (r : CoreArithmeticNs2216 f), (∀ a, γ (φ a) = φ (artin_galois_eq_lem_36 r a)) →
      (artin_galois_eq_lem_36 r x * y = x * artin_galois_eq_lem_36 r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.witt_subspace_iff_of_inj_lem hw δ₀ int).1 u p ι unit
      have := fr _ (norm_le_of_prime_lem_104 ι
        (h.witt_subspace_iff_lem.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.witt_subspace_iff_of_inj_lem hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut AlgebraicNumbers → Subalgebra ℚ AlgebraicNumbers := fun σ =>
    AlgHom.equalizer (σ : AlgebraicNumbers →+* AlgebraicNumbers).toRatAlgHom (AlgHom.id ℚ AlgebraicNumbers)
  have hγ : γ ∈ CoreArithmeticNs92 K := artin_galois_mem_lem_706 β (E γ) fun i => show γ (β i : AlgebraicNumbers) = β i by rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : AlgClosureLoc10 := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := norm_exists_lem_252 (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => artin_galois_mem_lem_756 (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := artin_galois_mem_lem_756 φ.toRatAlgHom.range
    (artin_galois_mem_lem_706 β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h.norm_exists_of_prime_lem_16 ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom) (ht ▸ hi)
  rw [e, ← map_sub] at core_arithmetic_eq_lem_15176
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using core_arithmetic_eq_lem_15176⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at core_arithmetic_eq_lem_15176
  exact absurd core_arithmetic_eq_lem_15176 (by norm_num)

end CoreArithmeticNs2522.CoreArithmeticNs1526
