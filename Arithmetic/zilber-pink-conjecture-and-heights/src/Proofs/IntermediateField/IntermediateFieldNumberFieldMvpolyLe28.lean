import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehlerLe
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_4729.aux_sym_8837
open MvPolynomial AuxNs4961 K K.AuxNs6209
open AuxNs924 (aux_sym_8505 sum_mem_of_card_lem_2 prod_lem_103 aux_lem_24486)
open scoped Classical
variable {R : ℕ} (b : aux_sym_6058 R)
include b
theorem trace_complex_le_of_number_field_lem {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : aux_sym_1701 R p.gen) {a : E} (h : aux_sym_1701 R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have aux_sym_2443 : ∀ j, AuxNs924.aux_sym_9569^[4] (A j R) ≤ A (j + 1) R := fun j => (AuxNs924.aux_le_lem_5047 (aux_sym_7269 b)).trans_eq aux_eq_lem_3028.symm
  have a1 := prod_lem_103 (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : aux_sym_1701 (A 2 R) (a * p.basis i) := aux_sym_8505 (aux_lem_24486 (aux_sym_8505 h (aux_sym_151 le_rfl)) (aux_sym_8505 a1 (aux_sym_2443 0)) (aux_sym_2745 b (by norm_num))) (aux_sym_2443 1)
  have a3 : aux_sym_1701 (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    aux_sym_8505 (sum_mem_of_card_lem_2 (aux_sym_151 ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => aux_sym_2284 ι.toRingHom a2) (aux_sym_2443 2)
  obtain ⟨u, v⟩ := (aux_sym_1298 _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (aux_sym_255 b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (aux_sym_3081 b le_rfl)) (up le_rfl))))
theorem gen (id : auxDef_9569) (fl : auxDef_9620) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : aux_sym_7604 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | aux_sym_1601 (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (AuxNs924.aux_lem_27983 q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (aux_sym_283 s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, aux_sym_7835, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, -, aux_sym_6603⟩ := fl _ {z | aux_sym_1701 (A 9 R) z} (aux_sym_7269 b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => aux_sym_2634.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← aux_sym_2634] at aux_sym_6603
  let p := IntermediateField.adjoin.powerBasis (aux_sym_619.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y aux_sym_2778 y2 using fun i a => trace_complex_le_of_number_field_lem (aux_sym_7269 (aux_sym_7269 b)) p aux_sym_6603.1 (aux_sym_7484 (algebraMap _ ℂ) aux_sym_7014) (a := ⟨_, m a⟩)
    (aux_sym_7484 (algebraMap _ ℂ) (aux_sym_8505 (g2.2 a) (aux_sym_151 le_rfl))) i
  have aux_sym_3129 : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := aux_sym_752 s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (aux_sym_3129 i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [aux_sym_3129, show A 15 R = A 5 (A 1 (A 9 R)) by rw [aux_eq_lem_6854, aux_eq_lem_6854]]
  exact aux_sym_2778 i a

end aux_sym_4729.aux_sym_8837
