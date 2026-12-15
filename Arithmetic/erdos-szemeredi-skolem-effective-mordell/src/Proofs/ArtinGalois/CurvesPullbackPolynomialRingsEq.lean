module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.ArtinGalois.CurvesTableMatrixSum28
public import Proofs.CoreArithmetic.CoreArithmeticNs3454CoreArithmeticEqPart2
public import Proofs.MatrixLinear.CurvesFlowMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open NumberField Module Polynomial IntermediateField Arithmetic2.V Finset

namespace ArtinGaloisPullbackNs

section h_step_hyp_25860

variable {R F : Type} [Field R] [Field F] (z : CoreArithmeticNs62 R F)

private theorem polynomial_rings_eq_lem_4206 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_mem_lem_22 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem artin_galois_mem_lem_24 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem artin_galois_mem_lem_6 {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using artin_galois_eq_zero_lem_6 z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [artin_galois_mem_lem_22 z hi' h'.1, h'.2]⟩

end h_step_hyp_25860

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def artinGaloisDef_1310 (z : CoreArithmeticNs62 R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : IsSubadditiveTensorNorm F M L) : IsSubadditiveTensorNorm R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [artin_galois_eq_zero_lem_6]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [tensor_liouville_eq_zero_lem_2]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [artin_galois_mem_lem_6 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [artin_galois_mem_lem_22 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [artin_galois_mem_lem_24 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section PolynomialRingsNs1502

private theorem sum_mem_lem_852 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem artin_galois_eq_lem_8778 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem artin_galois_mem_lem_992 {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : IsSubadditiveTensorNorm R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type} [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))

private theorem artin_galois_eq_zero_lem_924 (l : M) {u : P.L} (hu : u ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.prop_fld_2364]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [map_add, hu, core_arithmetic_eq_lem_15176, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem artin_galois_eq_lem_2402 (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.prop_fld_2364, ↓reduceIte]

private theorem matrix_eq_lem_1954 (a j : 𝓑.WittSubspaceNs16) :
    cont_has_deriv_mem_of_compact_lem P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j := by
  simp only [cont_has_deriv_mem_of_compact_lem, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.prop_fld_2364,
    Sum.inl.injEq, 𝓑.prop_fld_716, map_one]
  simp

private theorem matrix_sum_eq_lem_48 (l : M) (j : 𝓑.WittSubspaceNs16) (n : ℕ) :
    (P.pd (.inr l))^[n] (sumDef_20 P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j := by
  rw [sumDef_20, sum_mem_lem_852]
  refine sum_congr rfl fun a _ => ?_
  rw [matrix_eq_lem_1954, artin_galois_eq_lem_8778 _ (artin_galois_eq_zero_lem_924 P l (MatrixLinearFlowNs.matrix_mem_lem_32 P a j)), suppCoeffDef,
    artin_galois_eq_lem_2402]

end PolynomialRingsNs1502

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {y : K} {H : ℝ}
  {q : 𝓑.WittSubspaceNs16 → points_2 F K} {M : Type} [DecidableEq M] {x : M → points_2 F K} {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)}
  {z : CoreArithmeticNs62 P.L F}

private theorem artin_galois_mem_lem_1372 (hPl : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (j : 𝓑.WittSubspaceNs16) (b : 𝓑.WittSubspaceNs16) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem det_eq_of_matrix_lem_104 (hPl : ∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) (hN : SchemesCurvesNs390 𝓑 q) (hz : ArtinGaloisStruct94 P z (Sum.elim q x))
    (a j : 𝓑.WittSubspaceNs16) : (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j) = matrixDef_728 𝓑 q a j := by
  have hm : ∀ j b, suppCoeffDef P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (artin_galois_mem_lem_1372 hPl j b)).1
  let N : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 z.A := Matrix.of fun j b => ⟨suppCoeffDef P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => suppCoeffDef P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => value_2 (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨suppCoeffDef P (.inl j) b, hm j b⟩ = _
    rw [← polynomial_rings_eq_lem_4206 z (hm j b)]
    exact (hz.mem (.inl j) _ (artin_galois_mem_lem_1372 hPl j b)).2
  have h_step_hyp_42908 : z.φ N.det = (Matrix.of fun j b => value_2 (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have h_sum_le_hyp_20 : (N.det : P.L) ∈ z.A := N.det.2
  have core_arithmetic_exists_lem_828 : z.val (N.det : P.L) ≠ 0 := by
    rw [polynomial_rings_eq_lem_4206 z h_sum_le_hyp_20]
    exact h_step_hyp_42908 ▸ hN.2.2
  have coeff_ne_zero_of_val_lem : (N.det : P.L) ≠ 0 := fun h => core_arithmetic_exists_lem_828 (by rw [h, artin_galois_eq_zero_lem_6])
  have h_step_hyp_62490 : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ h_sum_le_hyp_20 core_arithmetic_exists_lem_828
  have h_mem_hyp_2980 : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ coeff_ne_zero_of_val_lem]; exact tensor_liouville_eq_zero_lem_2 z
    rw [artin_galois_mem_lem_24 z h_step_hyp_62490 h_sum_le_hyp_20, polynomial_rings_eq_lem_4206 z h_sum_le_hyp_20] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have h_mem_hyp_326 : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem h_step_hyp_62490 h_mem_hyp_326, ?_⟩
  rw [artin_galois_mem_lem_24 z h_step_hyp_62490 h_mem_hyp_326, h_mem_hyp_2980, polynomial_rings_eq_lem_4206 z h_mem_hyp_326, matrixDef_728, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem witt_subspace_mem_of_witt_lem_2 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : IsSubadditiveTensorNorm R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem sum_mem_lem_508 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (InfPlacePrimeCardStruct : SchemesCurvesNs258)
    (O : points_2 F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    value_2 O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, value_2 O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (InfPlacePrimeCardStruct F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end ArtinGaloisPullbackNs

open ArtinGaloisPullbackNs in
theorem artin_galois_eq_lem_9946 : ArtinGaloisPullbackNs := by
  intro InfPlacePrimeCardStruct h_step_hyp_5028 F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b prop_fld_1452
  classical
  let S' := artinGaloisDef_1310 z hz.const S
  change Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) a b ∈ S'.V _ _ _
  have h_step_hyp_28920 : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have diff_deriv_eq_lem_12 : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, core_arithmetic_eq_lem_15176⟩ := hz.mem (.inr l) _ (h_step_hyp_28920 hf r)
    exact ⟨hA, by rw [core_arithmetic_eq_lem_15176]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, IsCardProdExistsPred10 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((InfPlacePrimeCardStruct F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have matrix_linear_le_lem_796 : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := diff_deriv_eq_lem_12 hΓ.1 (r := 1) (by omega)
    simpa [𝓑.prop_fld_716] using h
  have hK : ∀ j, Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (InfPlacePrimeCardStruct F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have h_step_hyp_42908 : value_2 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : matrixSumDef_28 𝓑 e a b ∈ (q j).1 := by
      rw [matrixSumDef_28, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ h_step_hyp_42908)
    obtain ⟨hA, core_arithmetic_eq_lem_15176⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [core_arithmetic_eq_lem_15176]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have mvpoly_poly_submodule_exists_lem_6 : ∀ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [matrix_sum_eq_lem_48]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => h_step_hyp_28920 (hΓ.2.2.1 a') n
    have h_abs_hyp_36 : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = value_2 (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.WittSubspaceNs16), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (h_abs_hyp_36 a').1 (det_eq_of_matrix_lem_104 hPl hN hz a' j).1
    obtain ⟨hsA, artin_galois_eq_lem_4258⟩ := sum_mem_lem_4 z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [artin_galois_eq_lem_4258]
    have h_step_hyp_54946 : (⇑𝓑.D)^[n] (sumDef_262 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (matrixDef_728 𝓑 q a' j) := by
      rw [sumDef_262, sum_mem_lem_852]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, artin_galois_eq_lem_8778 _ (Derivation.map_algebraMap _ _)]
    have zmodDef_48 : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a' j) = value_2 (x l) ((⇑𝓑.D)^[n] (sumDef_262 𝓑 q j)) := by
      rw [h_step_hyp_54946, sum_mem_lem_508 InfPlacePrimeCardStruct (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [artin_galois_mem_lem_24 z (h_abs_hyp_36 a').1 (det_eq_of_matrix_lem_104 hPl hN hz a' j).1, (h_abs_hyp_36 a').2, (det_eq_of_matrix_lem_104 hPl hN hz a' j).2]
    rw [zmodDef_48]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (Arithmetic2.CoreArithmeticNs3454.core_arithmetic_eq_lem_9392 F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) * Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) * Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.WittSubspaceNs16) := by
    rw [hΦ, artin_galois_eq_lem_2402]
    exact witt_subspace_mem_of_witt_lem_2 S' (S'.mul_mem _ _ _ _ _ _ _ _ (diff_deriv_eq_lem_12 (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) matrix_linear_le_lem_796)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) * Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.WittSubspaceNs16) := by
    have h := (h_step_hyp_5028 P.L M L S').1 𝓑.WittSubspaceNs16 univ
      (fun j => (P.pd (.inr l))^[n] (sumDef_20 P l j) * Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.WittSubspaceNs16)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => witt_subspace_mem_of_witt_lem_2 S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (mvpoly_poly_submodule_exists_lem_6 j) (hK j)) matrix_linear_le_lem_796)
        rfl (by norm_num) le_rfl)
    exact witt_subspace_mem_of_witt_lem_2 S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := artin_galois_mem_lem_992 S' (j := n) (by omega)
  exact witt_subspace_mem_of_witt_lem_2 S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end Corollaries.Curves
