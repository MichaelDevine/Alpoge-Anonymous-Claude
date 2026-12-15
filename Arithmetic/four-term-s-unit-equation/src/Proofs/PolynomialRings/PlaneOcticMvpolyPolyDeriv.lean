import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace PolynomialRingsNs786

theorem mvpolyPolyDerivDef_2 {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set linear_recurrence_eq_lem_476 := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ linear_recurrence_eq_lem_476
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have core_arithmetic_exists_lem_758 : Cardinal.mk linear_recurrence_eq_lem_476 ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans core_arithmetic_exists_lem_758).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → linear_recurrence_eq_lem_476))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R linear_recurrence_eq_lem_476 := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R linear_recurrence_eq_lem_476 := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := linear_recurrence_eq_lem_476) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {linear_recurrence_eq_lem_476 K : Type} [Field linear_recurrence_eq_lem_476] [Field K] (σ : linear_recurrence_eq_lem_476 →+* K) (t y : K) : linear_recurrence_eq_lem_476[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def CoreArithmeticNs3170 {linear_recurrence_eq_lem_476 K : Type} [Field linear_recurrence_eq_lem_476] [Field K] (σ : linear_recurrence_eq_lem_476 →+* K) (t y : K) (linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]) : Prop :=
  y ^ 2 = linear_recurrence_eq_lem_96.eval₂ σ t ∧ ∀ A B : linear_recurrence_eq_lem_476[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem nat_deg_le_lem_4 {linear_recurrence_eq_lem_476 : Type} [Field linear_recurrence_eq_lem_476] (linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]) (G : linear_recurrence_eq_lem_476[X][X]) :
    (G %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem mvpoly_poly_eq_lem_994 {linear_recurrence_eq_lem_476 K : Type} [Field linear_recurrence_eq_lem_476] [Field K] {σ : linear_recurrence_eq_lem_476 →+* K} {t y : K} {linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]}
    (hy : y ^ 2 = linear_recurrence_eq_lem_96.eval₂ σ t) (G : linear_recurrence_eq_lem_476[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C linear_recurrence_eq_lem_96) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C linear_recurrence_eq_lem_96)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (nat_deg_le_lem_4 linear_recurrence_eq_lem_96 G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem polynomial_rings_iff_lem_430 {linear_recurrence_eq_lem_476 K : Type} [Field linear_recurrence_eq_lem_476] [Field K] {σ : linear_recurrence_eq_lem_476 →+* K} {t y : K} {linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]}
    (h : CoreArithmeticNs3170 σ t y linear_recurrence_eq_lem_96) (G : linear_recurrence_eq_lem_476[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96) = 0 := by
  rw [mvpoly_poly_eq_lem_994 h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (nat_deg_le_lem_4 linear_recurrence_eq_lem_96 G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem statement_type_bridge {linear_recurrence_eq_lem_476 K K' : Type} [Field linear_recurrence_eq_lem_476] [Field K] [Field K'] {σ : linear_recurrence_eq_lem_476 →+* K} {t y : K}
    {σ' : linear_recurrence_eq_lem_476 →+* K'} {t' y' : K'} {linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]} (h : CoreArithmeticNs3170 σ t y linear_recurrence_eq_lem_96) (h' : CoreArithmeticNs3170 σ' t' y' linear_recurrence_eq_lem_96)
    (G : linear_recurrence_eq_lem_476[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [polynomial_rings_iff_lem_430 h, polynomial_rings_iff_lem_430 h']

theorem mvpoly_poly_val_le_lem {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : ArtinGaloisNs304.ConvexMeasureNs64 f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, h_step_hyp_46168, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← h_step_hyp_46168]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem polynomial_rings_prop_lem_1122 {linear_recurrence_eq_lem_476 k K : Type} [Field linear_recurrence_eq_lem_476] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : ArtinGaloisNs304.ConvexMeasureNs64 f t y) (φ : linear_recurrence_eq_lem_476 →+* k) (linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]) (hf : linear_recurrence_eq_lem_96.map φ = f) :
    CoreArithmeticNs3170 ((algebraMap k K).comp φ) t y linear_recurrence_eq_lem_96 := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := mvpoly_poly_val_le_lem h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem witt_subspace_eq_lem_746 {linear_recurrence_eq_lem_476 k K : Type} [Field linear_recurrence_eq_lem_476] [Field k] [Field K] (τ : k →+* K) (φ : linear_recurrence_eq_lem_476 →+* k)
    (t y : K) (G : linear_recurrence_eq_lem_476[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem polynomial_rings_eq_lem_398 {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    abelianHeightsDef_30 (fun i => g (u i)) = g (abelianHeightsDef_30 u) := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem polynomial_rings_eq_lem_4656 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    abelianHeightsDef_30 (fun i => c * u i) = c ^ 8 * abelianHeightsDef_30 u := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856]
  ring

theorem tensorLiouvilleDef_6 {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (PolynomialRingsNs910 k a → PolynomialRingsNs910 k b) ∧ ((IsPolynomialRingsPropPred2 fun i => a i ^ N) → IsPolynomialRingsPropPred2 fun i => b i ^ N) ∧
      ((IsAbelianHeightsExistsPred284 fun i => b i ^ N) → IsAbelianHeightsExistsPred284 fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ derivDef_2 j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ derivDef_2 j) i := by
      ext i
      simp [hp]
    rw [this, polynomial_rings_eq_lem_4656, h, mul_zero]

theorem transfer {linear_recurrence_eq_lem_476 k L L' R : Type} [Field linear_recurrence_eq_lem_476] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra linear_recurrence_eq_lem_476 R] (φ : R →+* L) (ψ : R →+* L') (σ : linear_recurrence_eq_lem_476 →+* k)
    (e : linear_recurrence_eq_lem_476 →+* ℂ) (hφ : ∀ c, φ (algebraMap linear_recurrence_eq_lem_476 R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap linear_recurrence_eq_lem_476 R c) = algebraMap ℂ L' (e c))
    (det_exists_lem_30 : ∀ r, φ r = 0 ↔ ψ r = 0)
    (matrixLinearDef_1242 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : MatrixLinearNs232 ℂ L') (hg : genus ℂ L' ≤ 1) (hP : AbelianHeightsStruct22 ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : PolynomialRingsNs910 k fun i => φ (α i)) (hp : IsPolynomialRingsPropPred2 fun i => φ (α i) ^ N) :
    IsAbelianHeightsExistsPred284 fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, det_exists_lem_30, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : IsPolynomialRingsPropPred2 fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (det_exists_lem_30 _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (det_exists_lem_30 _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (det_exists_lem_30 _).2 this
  have hm' : PolynomialRingsNs910 ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := matrixLinearDef_1242 _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap linear_recurrence_eq_lem_476 R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), abelianHeightsDef_30 ((fun i => g (α i) ^ N) ∘ derivDef_2 j) =
      g (abelianHeightsDef_30 ((fun i => α i ^ N) ∘ derivDef_2 j)) := by
    intro S _ g
    rw [← polynomial_rings_eq_lem_398]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (det_exists_lem_30 _).2 hj

theorem mvpoly_poly_tot_deg_exists_lem {linear_recurrence_eq_lem_476 : Type} [Field linear_recurrence_eq_lem_476] (e : linear_recurrence_eq_lem_476 →+* ℂ) (P Q : linear_recurrence_eq_lem_476[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {linear_recurrence_eq_lem_476 L' : Type} [Field linear_recurrence_eq_lem_476] [Field L'] [Algebra ℂ L'] (e : linear_recurrence_eq_lem_476 →+* ℂ) (linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X])
    {t' y' : L'} (hD : ArtinGaloisNs304.ConvexMeasureNs64 (linear_recurrence_eq_lem_96.map e) t' y') (r s : linear_recurrence_eq_lem_476[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = linear_recurrence_eq_lem_96.eval₂ ((algebraMap ℂ L').comp e) t' := (polynomial_rings_prop_lem_1122 hD e linear_recurrence_eq_lem_96 rfl).1
  rw [mvpoly_poly_eq_lem_994 hy] at h hs
  rw [mvpoly_poly_eq_lem_994 hy] at h
  generalize (r %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 1 = WittSubspaceNs1172 at h
  generalize (s %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C linear_recurrence_eq_lem_96)).coeff 1 = SchemesCurvesNs650 at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := mvpoly_poly_val_le_lem hD (A1.map e - C c * A2.map e) (WittSubspaceNs1172.map e - C c * SchemesCurvesNs650.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : SchemesCurvesNs650 ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact mvpoly_poly_tot_deg_exists_lem e WittSubspaceNs1172 SchemesCurvesNs650 c hB (sub_eq_zero.1 this.2)
  · exact mvpoly_poly_tot_deg_exists_lem e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem NatDegStruct14 {linear_recurrence_eq_lem_476 : Type} [Field linear_recurrence_eq_lem_476] (e : linear_recurrence_eq_lem_476 →+* ℂ) (linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X]) (hsq : Squarefree (linear_recurrence_eq_lem_96.map e))
    (IsPolyCoeffNatDegLePred6 : (linear_recurrence_eq_lem_96.map e).natDegree = 3) (h_matrix_mem_hyp_2 : ArtinGaloisNs490) (h_eq_hyp_8192 : CombinatoricsGraphNs30) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), MatrixLinearNs232 ℂ L' ∧
      genus ℂ L' ≤ 1 ∧ ArtinGaloisNs304.ConvexMeasureNs64 (linear_recurrence_eq_lem_96.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := h_eq_hyp_8192 ℂ (linear_recurrence_eq_lem_96.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [h_matrix_mem_hyp_2 ℂ L' (linear_recurrence_eq_lem_96.map e) t' y' hsq (by omega) hD, IsPolyCoeffNatDegLePred6]

theorem matrix_linear_eventually_lem_2 {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem LinIndepSumStruct2 {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : ArtinGaloisNs304.ConvexMeasureNs64 f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := matrix_linear_eventually_lem_2 t y r hr
  obtain ⟨D, rfl⟩ := matrix_linear_eventually_lem_2 t y s hs
  exact ⟨G, D, rfl⟩

theorem MvpolyPolyStruct6 {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem polynomial_rings_eq_of_coeff_lem_12 {k : Type} [Field k] (linear_recurrence_eq_lem_476 : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ linear_recurrence_eq_lem_476) :
    ∃ P0 : linear_recurrence_eq_lem_476[X], P0.map linear_recurrence_eq_lem_476.subtype = P := by
  have : P ∈ lifts linear_recurrence_eq_lem_476.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem log_height_finrank_exists_lem_6 {k : Type} [Field k] (linear_recurrence_eq_lem_476 : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ linear_recurrence_eq_lem_476) :
    ∃ MatrixLinearNs1222 : linear_recurrence_eq_lem_476[X][X], MatrixLinearNs1222.map (mapRingHom linear_recurrence_eq_lem_476.subtype) = G := by
  have : G ∈ lifts (mapRingHom linear_recurrence_eq_lem_476.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := polynomial_rings_eq_of_coeff_lem_12 linear_recurrence_eq_lem_476 (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem polynomial_rings_eq_of_nat_deg_lem_4 (h_matrix_mem_hyp_2 : ArtinGaloisNs490) (h_eq_hyp_8192 : CombinatoricsGraphNs30) (h_step_hyp_33864 : AbelianHeightsStruct22 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (IsPolyCoeffNatDegLePred6 : f.natDegree = 3) (hD : ArtinGaloisNs304.ConvexMeasureNs64 f t y)
    (hm : PolynomialRingsNs910 k a) (hp : IsPolynomialRingsPropPred2 fun i => a i ^ N) : IsAbelianHeightsExistsPred284 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := MvpolyPolyStruct6 (ev (algebraMap k L) t y) a h0 (fun i => LinIndepSumStruct2 hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set linear_recurrence_eq_lem_476 := Subfield.closure S
  obtain ⟨e⟩ := mvpolyPolyDerivDef_2 S hS
  have hmem : ∀ x ∈ S, x ∈ linear_recurrence_eq_lem_476 := fun x hx => Subfield.subset_closure hx
  choose MatrixLinearNs1222 h_ne_zero_hyp_1506 using fun i =>
    log_height_finrank_exists_lem_6 linear_recurrence_eq_lem_476 (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := polynomial_rings_eq_of_coeff_lem_12 linear_recurrence_eq_lem_476 f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : linear_recurrence_eq_lem_96.Separable := (separable_map linear_recurrence_eq_lem_476.subtype).1
    (core_arithmetic_eq_zero_lem_46 ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have h_step_hyp_27356 : Squarefree (linear_recurrence_eq_lem_96.map e) := ((separable_map e).2 hsep).squarefree
  have h_nat_deg_le_hyp_20 : (linear_recurrence_eq_lem_96.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map linear_recurrence_eq_lem_476.subtype, core_arithmetic_eq_zero_lem_46, IsPolyCoeffNatDegLePred6]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := NatDegStruct14 e linear_recurrence_eq_lem_96 h_step_hyp_27356 h_nat_deg_le_hyp_20 h_matrix_mem_hyp_2 h_eq_hyp_8192
  have h_step_hyp_58940 := polynomial_rings_prop_lem_1122 hD linear_recurrence_eq_lem_476.subtype linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have h_step_hyp_57144 := polynomial_rings_prop_lem_1122 hD' e linear_recurrence_eq_lem_96 rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp linear_recurrence_eq_lem_476.subtype) t y (MatrixLinearNs1222 i) := fun i => by
    rw [hG i, ← h_ne_zero_hyp_1506 i, witt_subspace_eq_lem_746]
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := tensorLiouvilleDef_6 (k := k) N a _ lam hl hb
  refine witt_subspace_eq_lem_2272 (transfer (ev ((algebraMap k L).comp linear_recurrence_eq_lem_476.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') linear_recurrence_eq_lem_476.subtype e ?_ ?_ (statement_type_bridge h_step_hyp_58940 h_step_hyp_57144) (matrix_linear_prop_of_mvpoly_poly_lem_16 e linear_recurrence_eq_lem_96 hD')
    hC hg h_step_hyp_33864 N hN MatrixLinearNs1222 (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem polynomial_rings_eq_lem_2442 (h_matrix_mem_hyp_2 : ArtinGaloisNs490) (h_eq_hyp_8192 : CombinatoricsGraphNs30) (h_step_hyp_33864 : AbelianHeightsStruct22 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : PolynomialRingsNs910 k a) (hp : IsPolynomialRingsPropPred2 fun i => a i ^ N) :
    IsAbelianHeightsExistsPred284 fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have core_arithmetic_prop_lem_2620 : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have matrix_linear_mem_lem_1702 : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, core_arithmetic_prop_lem_2620 (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (core_arithmetic_prop_lem_2620 (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := MvpolyPolyStruct6 (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set linear_recurrence_eq_lem_476 := Subfield.closure S
  obtain ⟨e⟩ := mvpolyPolyDerivDef_2 S hS
  choose MatrixLinearNs1222 h_ne_zero_hyp_1506 using fun i => polynomial_rings_eq_of_coeff_lem_12 linear_recurrence_eq_lem_476 (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set linear_recurrence_eq_lem_96 : linear_recurrence_eq_lem_476[X] := X ^ 3 - C 1
  have hfC : linear_recurrence_eq_lem_96.map e = X ^ 3 - C 1 := by simp [linear_recurrence_eq_lem_96]
  have h_step_hyp_27356 : Squarefree (linear_recurrence_eq_lem_96.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have h_nat_deg_le_hyp_20 : (linear_recurrence_eq_lem_96.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := NatDegStruct14 e linear_recurrence_eq_lem_96 h_step_hyp_27356 h_nat_deg_le_hyp_20 h_matrix_mem_hyp_2 h_eq_hyp_8192
  have h_step_hyp_57144 := polynomial_rings_prop_lem_1122 hD' e linear_recurrence_eq_lem_96 rfl
  let φ : linear_recurrence_eq_lem_476[X] →+* L := eval₂RingHom ((algebraMap k L).comp linear_recurrence_eq_lem_476.subtype) t
  let ψ : linear_recurrence_eq_lem_476[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (MatrixLinearNs1222 i) := fun i => by
    rw [hG i, ← h_ne_zero_hyp_1506 i]
    simp [φ, eval₂_map]
  have det_exists_lem_30 : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply matrix_linear_mem_lem_1702
        refine ⟨r.map linear_recurrence_eq_lem_476.subtype, (Polynomial.map_ne_zero_iff linear_recurrence_eq_lem_476.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (h_step_hyp_57144.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have matrixLinearDef_1242 : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => matrix_linear_prop_of_mvpoly_poly_lem_16 e linear_recurrence_eq_lem_96 hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := tensorLiouvilleDef_6 (k := k) N a _ lam hl hb
  exact witt_subspace_eq_lem_2272 (transfer φ ψ linear_recurrence_eq_lem_476.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) det_exists_lem_30 matrixLinearDef_1242
    hC hg h_step_hyp_33864 N hN MatrixLinearNs1222 (s1 hm) (s2 hp))

end PolynomialRingsNs786

theorem PolynomialRingsNs786 : IsCoreArithmeticEqPred1330 := by
  intro h_le_hyp_4390 h_matrix_mem_hyp_2 h_eq_hyp_8192 h_step_hyp_33864 k _ _ _ L _ _ N a hN h_mem_hyp_2010 hgen hm hp
  rcases h_le_hyp_4390 k L h_mem_hyp_2010 hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, IsPolyCoeffNatDegLePred6, hD⟩
  · exact PolynomialRingsNs786.polynomial_rings_eq_lem_2442 h_matrix_mem_hyp_2 h_eq_hyp_8192 h_step_hyp_33864 N a hN t ht hm hp
  · exact PolynomialRingsNs786.polynomial_rings_eq_of_nat_deg_lem_4 h_matrix_mem_hyp_2 h_eq_hyp_8192 h_step_hyp_33864 N a hN f t y hsq IsPolyCoeffNatDegLePred6 hD hm hp

end Arithmetic2.PlaneOctic
