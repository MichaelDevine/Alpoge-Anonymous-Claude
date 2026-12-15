import Proofs.ArtinGalois.EffectiveFormTensorLiouville22
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1816

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48 MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem inj_sum_eq_lem_6 : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def witt_subspace_eq_of_mvpoly_poly_lem (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem coeff_eq_lem_262 (a : Box n → k) (t : Box n) : (witt_subspace_eq_of_mvpoly_poly_lem a).coeff (box t) = a t := by
  simp [witt_subspace_eq_of_mvpoly_poly_lem, coeff_monomial, inj_sum_eq_lem_6.eq_iff]

theorem sum_eq_lem_2234 (a : Box n → k) (z : Fin 2 → K) :
    aeval z (witt_subspace_eq_of_mvpoly_poly_lem a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [witt_subspace_eq_of_mvpoly_poly_lem, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem witt_subspace_ne_zero_lem_88 {a : Box n → k} (h : a ≠ 0) : witt_subspace_eq_of_mvpoly_poly_lem a ≠ 0 := fun e =>
  h (funext fun t => by rw [← coeff_eq_lem_262 a t, e]; rfl)

theorem convexMeasureDef_26 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve.MatrixLinearNs1476 n z G) :
    ArtinGaloisNs80 (fun t : Box n => G.coeff (box t)) z := by
  have e : witt_subspace_eq_of_mvpoly_poly_lem (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact coeff_eq_lem_262 _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (coeff_le_lem_132 m (le 0) (le 1))
      rw [this, witt_subspace_eq_of_mvpoly_poly_lem, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← sum_eq_lem_2234, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [witt_subspace_eq_of_mvpoly_poly_lem]

def IsWittSubspaceExistsPred130 (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → Place k K) : Prop :=
  Set.range Q = measurableDef_6 X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem SchemesCurvesNs32 {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem core_arithmetic_le_lem_40 {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : ComplexAnalyticNs64}

theorem core_arithmetic_prop_lem_12 {W W' : Γ.P → Type} {y} (h : PolynomialRingsNs1110 Γ W y) (e : ∀ π, W' π → W π) :
    PolynomialRingsNs1110 Γ W' fun π x j => y π x (e π j) := PolynomialRingsNs1110.intro fun _ ρ j => h.core_arithmetic_exists_lem_24 ρ fun π => e _ (j π)

theorem pull {C X s b} (h : ArtinGaloisStruct368 Γ C X s b) (ρ : Hom Γ' Γ) : ArtinGaloisStruct368 Γ' (ρ.sumDef_12 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.core_arithmetic_prop_of_prime_lem_8, h.matrix_linear_nonempty_lem_12.pull ρ⟩

theorem polynomial_rings_eq_lem_1974 {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} (h : ArtinGaloisNs2378 n) : FewOptimal fun π => Box (n π) :=
  (FewOptimal.fin (h.add (.const 1))).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (h.add (.const 1)))

variable (normSumDef_16 : tensorLiouvilleDef_22)
include normSumDef_16

theorem artin_galois_eq_lem_6630 (wl : IsWittSubspaceExistsPred86) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : ArtinGaloisStruct368 Γ C X s b) (hL : ArtinGaloisNs2378 L) (hM : ArtinGaloisNs2378 M)
    (hξ : PolynomialRingsNs1110 Γ (fun π => Fin (M π)) ξ) (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q) :
    PolynomialRingsNs30 Γ fun π x => IsWittSubspaceExistsPred130 (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  normSumDef_16.defs.and (wl.measurableDef_6 h hL hM hQ) (normSumDef_16.defs.prop_fld_812 (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => normSumDef_16.core_arithmetic_eq_lem_20320.eq (hξ.core_arithmetic_exists_lem_24 ρ j) (normSumDef_16.pl.val (h.cur.pull ρ) (hQ.core_arithmetic_exists_lem_24 ρ j) (h.x.pull ρ)))

theorem artin_galois_eq_lem_6928 {C} {I J : Γ.P → Type} {A Q f} (h : ConvexMeasureNs1422 Γ C) (hI : FewOptimal I) (matrix_eq_zero_lem_168 : FewOptimal J)
    (hA : PolynomialRingsNs1110 Γ (fun π => I π × J π) A) (hQ : ArtinGaloisNs3060 Γ C J Q) (hf : ArtinGaloisNs2468 Γ C I f) :
    PolynomialRingsNs30 Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  normSumDef_16.defs.prop_fld_812 (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.sum_prod_mem_of_mvpoly_poly_lem matrix_eq_zero_lem_168)
    fun _ ρ j => normSumDef_16.core_arithmetic_eq_lem_20320.eq (hA.core_arithmetic_exists_lem_24 ρ j)
      (normSumDef_16.pl.val (h.pull ρ) (hQ.core_arithmetic_exists_lem_24 ρ fun π => (j π).2) (hf.core_arithmetic_exists_lem_24 ρ fun π => (j π).1))

theorem core_arithmetic_exists_lem_36 (wl : IsWittSubspaceExistsPred86) {P : Type} [PolynomialRingsNs10 P] {V κ : P → Type} {n : P → ℕ} (hn : ArtinGaloisNs2378 n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → ArtinGaloisNs1732 → Prop)
    (hS : ∀ (Γ : ComplexAnalyticNs64) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, ArtinGaloisNs2378 ρ → PolynomialRingsNs1110 Γ (fun π => V (ρ π)) y →
      ConvexMeasureNs1422 Γ C → PolynomialRingsNs30 Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, CoreArithmeticNs198 (a π) fun y => S π y C) :
    IsPolynomialRingsEqPred78 V (fun π y => ∃ C : ArtinGaloisNs1732, C.PolynomialRingsLemmasNs (2 * n π) ∧ ArtinGaloisNs80 (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, CoreArithmeticNs198 (a π) fun y => ∃ C : ArtinGaloisNs1732, C.PolynomialRingsLemmasNs (2 * n π) ∧ ArtinGaloisNs80 (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : IsMatrixLinearEqPred170 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.core_arithmetic_prop_of_prime_lem_8 ((normSumDef_16.defs.var (Γ := .ArtinGaloisStruct12 P) V).pull ρ) hC
  refine ⟨normSumDef_16.cur.ex (Γ := (ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 V)
    (R := fun π x C => ArtinGaloisNs80 (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((ArtinGaloisNs2378.const 2).mul hn)
    fun Γ ρ C hC => normSumDef_16.defs.and (wl.model hC (hn.comp ρ.core_arithmetic_prop_of_prime_lem_8)
      (core_arithmetic_prop_lem_12 ((normSumDef_16.defs.var (Γ := .ArtinGaloisStruct12 P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := normSumDef_16.cur.list _ (witt_subspace_ne_zero_lem_88 h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((sum_eq_lem_2234 _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end Arithmetic2.EffectiveForm.ArtinGaloisNs1816
