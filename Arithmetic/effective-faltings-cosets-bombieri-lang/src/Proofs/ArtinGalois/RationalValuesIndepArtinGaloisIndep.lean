module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace WittSubspaceNs1152

def ArtinGaloisIndepNs {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section ArtinGaloisIndepNs
variable {K : Type*} [Field K] {S T : Subring K}

theorem ArtinGaloisIndepNs.matrix_linear_prop_lem_36 {z : K} (h : z ∈ T) : ArtinGaloisIndepNs S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem ArtinGaloisIndepNs.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : ArtinGaloisIndepNs S T z) :
    ArtinGaloisIndepNs S' T' z := by
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbz⟩ := h
  exact ⟨b, hS hb, polynomial_rings_eq_lem_496, hT hbz⟩

theorem ArtinGaloisIndepNs.add (hST : S ≤ T) {z w : K} (hz : ArtinGaloisIndepNs S T z) (hw : ArtinGaloisIndepNs S T w) :
    ArtinGaloisIndepNs S T (z + w) := by
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_step_hyp_22396⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero polynomial_rings_eq_lem_496 hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) h_step_hyp_22396)

theorem ArtinGaloisIndepNs.mul {z w : K} (hz : ArtinGaloisIndepNs S T z) (hw : ArtinGaloisIndepNs S T w) :
    ArtinGaloisIndepNs S T (z * w) := by
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_step_hyp_22396⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero polynomial_rings_eq_lem_496 hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz h_step_hyp_22396

theorem ArtinGaloisIndepNs.core_arithmetic_eq_lem_90 {z : K} (hz : ArtinGaloisIndepNs S S z) : ArtinGaloisIndepNs S S z⁻¹ := by
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero polynomial_rings_eq_lem_496 h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem ArtinGaloisIndepNs.matrix_linear_eq_of_submodule_lem_4 (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, ArtinGaloisIndepNs S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 polynomial_rings_eq_lem_496, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end ArtinGaloisIndepNs

section Indep
variable {f : BinaryPolynomial}

theorem abs_eq_zero_of_nat_deg_lem (hd : 1 ≤ f.natDegree) {a : BinaryPolynomial} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem artin_galois_eq_zero_of_nat_deg_sum_lem (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → BinaryPolynomial)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := coeff_ne_zero_of_val_lem
    exact ⟨j, by simp [hj]⟩
  obtain ⟨ideal_zmod_eventually_lem, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have h_eq_hyp_8402 : a ideal_zmod_eventually_lem ≠ 0 := (Finset.mem_filter.1 hj0).2
  have IsPolyCoeffNatDegLePred6 : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (abs_eq_zero_of_nat_deg_lem hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have absDef_164 : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a ideal_zmod_eventually_lem).natDegree * f.natDegree + ideal_zmod_eventually_lem)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single ideal_zmod_eventually_lem] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a ideal_zmod_eventually_lem).comp f).leadingCoeff = (a ideal_zmod_eventually_lem).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a ideal_zmod_eventually_lem).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact h_eq_hyp_8402 (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [IsPolyCoeffNatDegLePred6 j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a ideal_zmod_eventually_lem).natDegree * f.natDegree + ideal_zmod_eventually_lem := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [absDef_164] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : BinaryPolynomial)

def artinGaloisDef_1182 : Subring E := ((algebraMap BinaryPolynomial E).comp ((compRingHom f).comp (mapRingHom C))).range

def artinGaloisDef_616 : Subring E := ((algebraMap BinaryPolynomial E).comp (compRingHom f)).range

def IsArtinGaloisLePred142 : Subring E := (algebraMap BinaryPolynomial E).range

theorem artin_galois_le_lem_218 : artinGaloisDef_1182 f ≤ artinGaloisDef_616 f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem artin_galois_le_lem_1542 : artinGaloisDef_616 f ≤ IsArtinGaloisLePred142 := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem artin_galois_le_lem_2138 : artinGaloisDef_1182 f ≤ IsArtinGaloisLePred142 :=
  (artin_galois_le_lem_218 f).trans (artin_galois_le_lem_1542 f)

theorem artin_galois_mem_lem_656 (q : ℚ) : algebraMap BinaryPolynomial E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap BinaryPolynomial E).comp ((C : ℚ[X] →+* BinaryPolynomial).comp C))
    (algebraMap ℚ E)) q

theorem artin_galois_mem_lem_248 {z : E} (hz : z ∈ artinGaloisDef_1182 f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [artin_galois_mem_lem_656]
    exact IntermediateField.algebraMap_mem _ q

theorem abs_mem_lem_110 {z : E} (hz : z ∈ ℚ⟮ι f⟯) : ArtinGaloisIndepNs (artinGaloisDef_1182 f) (artinGaloisDef_1182 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 ⟨X, by simp [ι]⟩
  | algebraMap q => exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 ⟨C q, by simp [artin_galois_mem_lem_656]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.core_arithmetic_eq_lem_90
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem artin_galois_prop_lem_1168 {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ArtinGaloisIndepNs (artinGaloisDef_616 f) (artinGaloisDef_616 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (abs_mem_lem_110 f q.2).mono (artin_galois_le_lem_218 f) (artin_galois_le_lem_218 f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.core_arithmetic_eq_lem_90
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem artin_galois_prop_lem_632 {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    ArtinGaloisIndepNs (artinGaloisDef_1182 f) IsArtinGaloisLePred142 z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 ⟨C X, rfl⟩
    · exact ArtinGaloisIndepNs.matrix_linear_prop_lem_36 ⟨X, rfl⟩
  | algebraMap q => exact (abs_mem_lem_110 f q.2).mono le_rfl (artin_galois_le_lem_2138 f)
  | add _ _ _ _ h1 h2 => exact h1.add (artin_galois_le_lem_2138 f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem poly_abs_mem_lem_2 (h : ℚ[X]) : algebraMap BinaryPolynomial E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap BinaryPolynomial E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [artin_galois_mem_lem_656]
    exact this

end Setup

section Main
variable {f : BinaryPolynomial}

theorem nat_deg_le_lem_160 (a : BinaryPolynomial) : a.eval₂ ((algebraMap BinaryPolynomial E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem nat_deg_eq_lem_96 {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem artin_galois_prop_of_nat_deg_lem_20 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap BinaryPolynomial E).comp C).codRestrict A (fun h => poly_abs_mem_lem_2 f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (nat_deg_eq_lem_96 hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap BinaryPolynomial E).comp C := RingHom.ext fun _ => rfl
  rw [e, nat_deg_le_lem_160, sub_eq_zero]
  rfl

theorem schemes_curves_prop_lem_6 (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, h_ne_zero_hyp_1506, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      ArtinGaloisIndepNs (artinGaloisDef_1182 f) (artinGaloisDef_1182 f) (G.coeff n : E) :=
    fun n _ => abs_mem_lem_110 f (G.coeff n).2
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbG⟩ := ArtinGaloisIndepNs.matrix_linear_eq_of_submodule_lem_4 le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : BinaryPolynomial := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap BinaryPolynomial E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := abs_eq_zero_of_nat_deg_lem hd ((map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).1 hB)
  apply h_ne_zero_hyp_1506
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : BinaryPolynomial => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left polynomial_rings_eq_lem_496
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section CoreArithmeticNs1128
variable {f : BinaryPolynomial}

abbrev artinGaloisDef_1404 (f : BinaryPolynomial) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def artinGaloisDef_604 (f : BinaryPolynomial) : ℚ[X] →+* artinGaloisDef_1404 f := ((algebraMap BinaryPolynomial E).comp C).codRestrict (artinGaloisDef_1404 f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (poly_abs_mem_lem_2 f h))

theorem artin_galois_mem_lem_900 : ι f ∈ artinGaloisDef_1404 f :=
  (artinGaloisDef_1404 f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def mvpolyPolyMvpolyDef_52 (f : BinaryPolynomial) : (artinGaloisDef_1404 f)[X] := f.map (artinGaloisDef_604 f) - C ⟨ι f, artin_galois_mem_lem_900⟩

theorem artin_galois_eq_zero_lem_616 : aeval (ι X) (mvpolyPolyMvpolyDef_52 f) = 0 := by
  rw [mvpolyPolyMvpolyDef_52, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (artinGaloisDef_1404 f) E).comp (artinGaloisDef_604 f) = (algebraMap BinaryPolynomial E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, nat_deg_le_lem_160, sub_eq_zero]
  rfl

theorem nat_deg_le_lem_184 (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (artinGaloisDef_1404 f) (ι X) :=
  ⟨mvpolyPolyMvpolyDef_52 f, (nat_deg_eq_lem_96 hf hd _ _).1, artin_galois_eq_zero_lem_616⟩

theorem matrix_linear_eq_of_lin_indep_nat_deg_lem (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (artinGaloisDef_1404 f) (ι X) = mvpolyPolyMvpolyDef_52 f := by
  classical
  obtain ⟨hm, IsPolyCoeffNatDegLePred6⟩ := nat_deg_eq_lem_96 hf hd (artinGaloisDef_604 f) ⟨ι f, artin_galois_mem_lem_900⟩
  have hint := nat_deg_le_lem_184 hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ artin_galois_eq_zero_lem_616) ?_).symm
  rw [IsPolyCoeffNatDegLePred6]
  by_contra hlt
  push Not at hlt
  set m := minpoly (artinGaloisDef_1404 f) (ι X) with h_eq_hyp_2040
  have hden : ∀ j ∈ Finset.range f.natDegree,
      ArtinGaloisIndepNs (artinGaloisDef_616 f) (artinGaloisDef_616 f) (m.coeff j : E) :=
    fun j _ => artin_galois_prop_lem_1168 f (m.coeff j).2
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, artin_galois_exists_lem_376⟩ := ArtinGaloisIndepNs.matrix_linear_eq_of_submodule_lem_4 le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (artin_galois_exists_lem_376 j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective BinaryPolynomial E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [h_eq_hyp_2040, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := artin_galois_eq_zero_of_nat_deg_sum_lem hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact polynomial_rings_eq_lem_496 this.symm

theorem artin_galois_eq_of_nat_deg_lem_4 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (artinGaloisDef_1404 f) {ι X} = ⊤ := by
  have hmem : ∀ a : BinaryPolynomial, algebraMap BinaryPolynomial E a ∈ IntermediateField.adjoin (artinGaloisDef_1404 f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (artinGaloisDef_604 f)) = algebraMap BinaryPolynomial E a := by
      rw [aeval_def, eval₂_map]
      exact nat_deg_le_lem_160 a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (nat_deg_le_lem_184 hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial) z
  exact div_mem (hmem a) (hmem b)

def IsNatDegNatDegLePred (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (artinGaloisDef_1404 f) E :=
  (Algebra.adjoin.powerBasis (nat_deg_le_lem_184 hf hd)).map
    ((Subalgebra.equivOfEq _ _ (artin_galois_eq_of_nat_deg_lem_4 hf hd)).trans Subalgebra.topEquiv)

theorem artin_galois_eq_of_nat_deg_lem_16 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (IsNatDegNatDegLePred hf hd).gen = ι X := by
  simp [IsNatDegNatDegLePred]

theorem finrank_matrix_eq_lem (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (artinGaloisDef_1404 f) E = f.natDegree := by
  rw [(IsNatDegNatDegLePred hf hd).finrank, ← (IsNatDegNatDegLePred hf hd).natDegree_minpoly,
    artin_galois_eq_of_nat_deg_lem_16, matrix_linear_eq_of_lin_indep_nat_deg_lem hf hd]
  exact (nat_deg_eq_lem_96 hf hd _ _).2

end CoreArithmeticNs1128

end WittSubspaceNs1152
end Arithmetic2.Deduction.RationalValues
