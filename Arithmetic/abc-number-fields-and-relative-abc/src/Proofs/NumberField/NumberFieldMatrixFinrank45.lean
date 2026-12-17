import Proofs.NumberField.NumberFieldZmodDist2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

def auxDef_13837 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.aux_sym_2528 ℓ (U ⊓ U') =
      A.B.aux_sym_2528 ℓ U ⊓ A.B.aux_sym_2528 ℓ U'

def AuxNs3717 : Prop :=
  ∀ (A : AuxStruct6) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
    (∀ ℓ : Nat.Primes, (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.auxDef_9267 ℓ U U'

def logFinsetSumDef_23 : Prop :=
  ∀ (A : AuxStruct6) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.AuxNs457 U →
      A.AuxNs457 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' ≤ A.B.logDef_89 q U U'

def AuxNs5250 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.auxDef_13309 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        AuxStruct315.rel U U'

def AuxNs2250 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.auxDef_13309 ℓ a (U ⊔ U') V ≤ A.B.auxDef_13309 ℓ a U V + A.B.auxDef_13309 ℓ a U' V + A.B.auxDef_9267 ℓ U U'

def AuxNs4507 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' V : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    A.B.auxDef_13309 ℓ a V (U ⊓ U') ≤ A.B.auxDef_13309 ℓ a V U + A.B.auxDef_13309 ℓ a V U' + A.B.auxDef_9267 ℓ U U'

def AuxNs6369 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (a : A.AuxStruct4) (U U' : A.M.Sub Unit), a ≠ 0 → A.AuxNs457 U → A.AuxNs457 U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * AuxStruct315.rel U U' ≤
      A.B.auxDef_13309 ℓ a U U' + A.B.auxDef_9267 ℓ U U'

def AuxNs1377 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    aux_sym_4393 a = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    numberFieldFinrankNormDef_9 q a = ∑ ℓ ∈ (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def AuxNs3170 : Prop := AuxNs5250 → AuxNs1377 → auxDef_8580

def AuxNs3863 : Prop := AuxNs2250 → AuxNs4507 → AuxNs6369 → AuxNs1377 → logFinsetSumDef_23 →
    auxDef_14207

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_5167.aux_sym_10058.AuxNs263

theorem aux_lem_3680 (assemble : AuxNs3170) (le : AuxNs5250) (aux_sym_5544 : AuxNs1377) :
    auxDef_8580 :=
  assemble le aux_sym_5544

theorem aux_lem_9087 (assemble : AuxNs3863) (aux_sym_7760 : auxDef_13837) (summable : AuxNs3717)
    (h_step_26753 : AuxNs3717 → logFinsetSumDef_23) (sup : AuxNs3717 → AuxNs2250)
    (inf : auxDef_13837 → AuxNs3717 → AuxNs4507) (lower : AuxNs3717 → AuxNs6369)
    (aux_sym_5544 : AuxNs1377) :
    auxDef_14207 :=
  assemble (sup summable) (inf aux_sym_7760 summable) (lower summable) aux_sym_5544 (h_step_26753 summable)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_sym_7760 : auxDef_13837 := by
  intro A ℓ U U'
  have h := A.B.aux_sym_4424 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : aux_sym_9362 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [AuxStruct26.Sub.aux_lem_27450] using h

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_5167.aux_sym_10058.AuxNs263

namespace AuxNs3863

theorem log_sum_le_lem_49 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end AuxNs3863

open AuxNs3863 in
theorem aux_lem_27363 : AuxNs3863 := by
  intro sup inf lower aux_sym_5544 h_step_26753 A q a U U' V ha hU hU'
  classical
  set s := (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_step_26753 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.normLogSumDef q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a W W' :=
      fun W W' => by
    simp only [AuxNs4244.normLogSumDef, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_lem_49 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_sum_le_lem_49 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_step_30186 := (aux_sym_5544 A.F q a ha).2
    have key : numberFieldFinrankNormDef_9 q a * AuxStruct315.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_13309 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' := by
      rw [h_step_30186, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328

end

end
