module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs6576

def AuxNs4228 {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section AuxNs4228
variable {K : Type*} [Field K] {S T : Subring K}

theorem AuxNs4228.aux_lem_528 {z : K} (h : z ∈ T) : AuxNs4228 S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem AuxNs4228.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : AuxNs4228 S T z) :
    AuxNs4228 S' T' z := by
  obtain ⟨b, hb, aux_sym_989, hbz⟩ := h
  exact ⟨b, hS hb, aux_sym_989, hT hbz⟩

theorem AuxNs4228.add (hST : S ≤ T) {z w : K} (hz : AuxNs4228 S T z) (hw : AuxNs4228 S T w) :
    AuxNs4228 S T (z + w) := by
  obtain ⟨b, hb, aux_sym_989, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_step_19795⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero aux_sym_989 hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) h_step_19795)

theorem AuxNs4228.mul {z w : K} (hz : AuxNs4228 S T z) (hw : AuxNs4228 S T w) :
    AuxNs4228 S T (z * w) := by
  obtain ⟨b, hb, aux_sym_989, hbz⟩ := hz
  obtain ⟨c, hc, hc0, h_step_19795⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero aux_sym_989 hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz h_step_19795

theorem AuxNs4228.aux_decl_130 {z : K} (hz : AuxNs4228 S S z) : AuxNs4228 S S z⁻¹ := by
  obtain ⟨b, hb, aux_sym_989, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact AuxNs4228.aux_lem_528 (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero aux_sym_989 h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem AuxNs4228.aux_lem_457 (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, AuxNs4228 S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, aux_sym_989, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 aux_sym_989, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end AuxNs4228

section Indep
variable {f : aux_sym_3199}

theorem eq_zero_of_poly_lem_28 (hd : 1 ≤ f.natDegree) {a : aux_sym_3199} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem eq_zero_of_poly_sum_lem_2 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → aux_sym_3199)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := aux_sym_8036
    exact ⟨j, by simp [hj]⟩
  obtain ⟨aux_sym_3336, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have h_step_48126 : a aux_sym_3336 ≠ 0 := (Finset.mem_filter.1 hj0).2
  have aux_sym_8921 : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (eq_zero_of_poly_lem_28 hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have aux_sym_3024 : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a aux_sym_3336).natDegree * f.natDegree + aux_sym_3336)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single aux_sym_3336] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a aux_sym_3336).comp f).leadingCoeff = (a aux_sym_3336).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a aux_sym_3336).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact h_step_48126 (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [aux_sym_8921 j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a aux_sym_3336).natDegree * f.natDegree + aux_sym_3336 := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [aux_sym_3024] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : aux_sym_3199)

def algHomSubringDef_4 : Subring E := ((algebraMap aux_sym_3199 E).comp ((compRingHom f).comp (mapRingHom C))).range

def algHomSubringDef_2 : Subring E := ((algebraMap aux_sym_3199 E).comp (compRingHom f)).range

def algHomSubringDef_5 : Subring E := (algebraMap aux_sym_3199 E).range

theorem aux_le_lem_707 : algHomSubringDef_4 f ≤ algHomSubringDef_2 f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem aux_le_lem_4451 : algHomSubringDef_2 f ≤ algHomSubringDef_5 := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem aux_le_lem_6093 : algHomSubringDef_4 f ≤ algHomSubringDef_5 :=
  (aux_le_lem_707 f).trans (aux_le_lem_4451 f)

theorem alg_hom_eq_lem_194 (q : ℚ) : algebraMap aux_sym_3199 E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap aux_sym_3199 E).comp ((C : ℚ[X] →+* aux_sym_3199).comp C))
    (algebraMap ℚ E)) q

theorem aux_mem_lem_474 {z : E} (hz : z ∈ algHomSubringDef_4 f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [alg_hom_eq_lem_194]
    exact IntermediateField.algebraMap_mem _ q

theorem aux_lem_9036 {z : E} (hz : z ∈ ℚ⟮ι f⟯) : AuxNs4228 (algHomSubringDef_4 f) (algHomSubringDef_4 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact AuxNs4228.aux_lem_528 ⟨X, by simp [ι]⟩
  | algebraMap q => exact AuxNs4228.aux_lem_528 ⟨C q, by simp [alg_hom_eq_lem_194]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.aux_decl_130
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem of_intermediate_field_lem_20 {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    AuxNs4228 (algHomSubringDef_2 f) (algHomSubringDef_2 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact AuxNs4228.aux_lem_528 ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (aux_lem_9036 f q.2).mono (aux_le_lem_707 f) (aux_le_lem_707 f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.aux_decl_130
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem aux_lem_6412 {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    AuxNs4228 (algHomSubringDef_4 f) algHomSubringDef_5 z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact AuxNs4228.aux_lem_528 ⟨C X, rfl⟩
    · exact AuxNs4228.aux_lem_528 ⟨X, rfl⟩
  | algebraMap q => exact (aux_lem_9036 f q.2).mono le_rfl (aux_le_lem_6093 f)
  | add _ _ _ _ h1 h2 => exact h1.add (aux_le_lem_6093 f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem alg_hom_mem_of_poly_lem_2 (h : ℚ[X]) : algebraMap aux_sym_3199 E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap aux_sym_3199 E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [alg_hom_eq_lem_194]
    exact this

end Setup

section Main
variable {f : aux_sym_3199}

theorem alg_hom_eval_eq_lem_2 (a : aux_sym_3199) : a.eval₂ ((algebraMap aux_sym_3199 E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem poly_eq_of_ring_hom_lem {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem of_poly_lem_154 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap aux_sym_3199 E).comp C).codRestrict A (fun h => alg_hom_mem_of_poly_lem_2 f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (poly_eq_of_ring_hom_lem hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap aux_sym_3199 E).comp C := RingHom.ext fun _ => rfl
  rw [e, alg_hom_eval_eq_lem_2, sub_eq_zero]
  rfl

theorem aux_sym_99 (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, h_step_41509, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      AuxNs4228 (algHomSubringDef_4 f) (algHomSubringDef_4 f) (G.coeff n : E) :=
    fun n _ => aux_lem_9036 f (G.coeff n).2
  obtain ⟨b, hb, aux_sym_989, hbG⟩ := AuxNs4228.aux_lem_457 le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : aux_sym_3199 := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap aux_sym_3199 E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := eq_zero_of_poly_lem_28 hd ((map_eq_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).1 hB)
  apply h_step_41509
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : aux_sym_3199 => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left aux_sym_989
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section aux_sym_2892
variable {f : aux_sym_3199}

abbrev intermediateFieldDef_70 (f : aux_sym_3199) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def intermediateFieldPolyRingHomDef_2 (f : aux_sym_3199) : ℚ[X] →+* intermediateFieldDef_70 f := ((algebraMap aux_sym_3199 E).comp C).codRestrict (intermediateFieldDef_70 f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (alg_hom_mem_of_poly_lem_2 f h))

theorem aux_mem_lem_1811 : ι f ∈ intermediateFieldDef_70 f :=
  (intermediateFieldDef_70 f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def auxDef_1783 (f : aux_sym_3199) : (intermediateFieldDef_70 f)[X] := f.map (intermediateFieldPolyRingHomDef_2 f) - C ⟨ι f, aux_mem_lem_1811⟩

theorem aeval_eq_zero_lem_22 : aeval (ι X) (auxDef_1783 f) = 0 := by
  rw [auxDef_1783, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (intermediateFieldDef_70 f) E).comp (intermediateFieldPolyRingHomDef_2 f) = (algebraMap aux_sym_3199 E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, alg_hom_eval_eq_lem_2, sub_eq_zero]
  rfl

theorem of_poly_lem_190 (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (intermediateFieldDef_70 f) (ι X) :=
  ⟨auxDef_1783 f, (poly_eq_of_ring_hom_lem hf hd _ _).1, aeval_eq_zero_lem_22⟩

theorem aux_eq_lem_276 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (intermediateFieldDef_70 f) (ι X) = auxDef_1783 f := by
  classical
  obtain ⟨hm, aux_sym_8921⟩ := poly_eq_of_ring_hom_lem hf hd (intermediateFieldPolyRingHomDef_2 f) ⟨ι f, aux_mem_lem_1811⟩
  have hint := of_poly_lem_190 hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ aeval_eq_zero_lem_22) ?_).symm
  rw [aux_sym_8921]
  by_contra hlt
  push Not at hlt
  set m := minpoly (intermediateFieldDef_70 f) (ι X) with h_step_11530
  have hden : ∀ j ∈ Finset.range f.natDegree,
      AuxNs4228 (algHomSubringDef_2 f) (algHomSubringDef_2 f) (m.coeff j : E) :=
    fun j _ => of_intermediate_field_lem_20 f (m.coeff j).2
  obtain ⟨b, hb, aux_sym_989, aux_sym_4348⟩ := AuxNs4228.aux_lem_457 le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (aux_sym_4348 j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective aux_sym_3199 E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [h_step_11530, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := eq_zero_of_poly_sum_lem_2 hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact aux_sym_989 this.symm

theorem eq_of_poly_lem_40 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (intermediateFieldDef_70 f) {ι X} = ⊤ := by
  have hmem : ∀ a : aux_sym_3199, algebraMap aux_sym_3199 E a ∈ IntermediateField.adjoin (intermediateFieldDef_70 f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (intermediateFieldPolyRingHomDef_2 f)) = algebraMap aux_sym_3199 E a := by
      rw [aeval_def, eval₂_map]
      exact alg_hom_eval_eq_lem_2 a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (of_poly_lem_190 hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_3199) z
  exact div_mem (hmem a) (hmem b)

def polySubalgebraDef (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (intermediateFieldDef_70 f) E :=
  (Algebra.adjoin.powerBasis (of_poly_lem_190 hf hd)).map
    ((Subalgebra.equivOfEq _ _ (eq_of_poly_lem_40 hf hd)).trans Subalgebra.topEquiv)

theorem eq_of_poly_lem_195 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (polySubalgebraDef hf hd).gen = ι X := by
  simp [polySubalgebraDef]

theorem finrank_eq_lem (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (intermediateFieldDef_70 f) E = f.natDegree := by
  rw [(polySubalgebraDef hf hd).finrank, ← (polySubalgebraDef hf hd).natDegree_minpoly,
    eq_of_poly_lem_195, aux_eq_lem_276 hf hd]
  exact (poly_eq_of_ring_hom_lem hf hd _ _).2

end aux_sym_2892

end AuxNs6576
end aux_sym_5167.AuxNs288.AuxNs2543
