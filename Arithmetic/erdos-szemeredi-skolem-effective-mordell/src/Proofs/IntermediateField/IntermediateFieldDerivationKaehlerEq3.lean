module
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpoly
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs1400

open MvPolynomial

section h_step_17824
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M] {g : ℕ}

theorem det_sum_lem_6 (a : Matrix (Fin g) (Fin g) F) (v : Fin g → M) :
    exteriorPower.ιMulti F g (fun i => ∑ j, a i j • v j) = a.det • exteriorPower.ιMulti F g v := by
  classical
  let G : (Fin g → F) [⋀^Fin g]→ₗ[F] ⋀[F]^g M :=
    (exteriorPower.ιMulti F g).compLinearMap (Fintype.linearCombination F v)
  let H : (Fin g → F) [⋀^Fin g]→ₗ[F] ⋀[F]^g M :=
    Matrix.detRowAlternating.smulRight (exteriorPower.ιMulti F g v)
  have hGH : G = H := by
    refine (Pi.basisFun F (Fin g)).ext_alternating fun σ hσ => ?_
    let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have h1 : (fun i => Fintype.linearCombination F v (Pi.basisFun F (Fin g) (σ i))) = v ∘ e := by
      funext i
      simp [Fintype.linearCombination_apply, Pi.single_apply, e]
    have h2 : (fun i => Pi.basisFun F (Fin g) (σ i)) = (1 : Matrix (Fin g) (Fin g) F).submatrix e id := by
      funext i j
      simp [Pi.single_apply, Matrix.one_apply, e, eq_comm]
    show exteriorPower.ιMulti F g (fun i => Fintype.linearCombination F v (Pi.basisFun F (Fin g) (σ i))) =
      Matrix.detRowAlternating (fun i => Pi.basisFun F (Fin g) (σ i)) • exteriorPower.ιMulti F g v
    rw [h1, h2, AlternatingMap.map_perm]
    change _ = Matrix.det _ • _
    rw [Matrix.det_permute, Matrix.det_one, mul_one, Units.smul_def, ← Int.cast_smul_eq_zsmul F]
  have h3 := congrArg (fun f => f a) hGH
  change exteriorPower.ιMulti F g (fun i => Fintype.linearCombination F v (a i)) =
    Matrix.detRowAlternating a • exteriorPower.ιMulti F g v at h3
  simp only [Fintype.linearCombination_apply] at h3
  exact h3

theorem ne_zero_of_linear_map_lem_2 (v : Fin g → M) (ℓ : Fin g → M →ₗ[F] F)
    (h : ∀ i j, ℓ j (v i) = if i = j then 1 else 0) : exteriorPower.ιMulti F g v ≠ 0 := by
  classical
  intro h0
  let f : M [⋀^Fin g]→ₗ[F] F := Matrix.detRowAlternating.compLinearMap (LinearMap.pi ℓ)
  have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv f) h0
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h2
  have h1 : (fun i => LinearMap.pi ℓ (v i)) = (1 : Matrix (Fin g) (Fin g) F) := by
    funext i j
    simp [h, Matrix.one_apply]
  have h3 : f v = Matrix.det (1 : Matrix (Fin g) (Fin g) F) := by
    change Matrix.detRowAlternating (fun i => LinearMap.pi ℓ (v i)) = _
    rw [h1]; rfl
  rw [h3, Matrix.det_one] at h2
  exact one_ne_zero h2

end h_step_17824

section Relations
variable {L K ι : Type} [Field L] [Field K] [Algebra L K]

private theorem aeval_eq_of_derivation_lem_3 {M : Type} [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower L K M]
    [Fintype ι] (δ : Derivation L K M) (T : ι → K) (P : MvPolynomial ι L) :
    δ (aeval T P) = ∑ i, aeval T (pderiv i P) • δ (T i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [δ.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval T (pderiv i (p * X n)) =
        aeval T (pderiv i p) * T n + if n = i then aeval T p else 0 := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : n = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, h]
    simp only [h1, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [map_mul, aeval_X, δ.leibniz, hp, Finset.smul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private theorem eq_of_mvpoly_lem_176 [CharZero L] (P : MvPolynomial ι L) (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra H
      push_neg at H
      exact hm (Finsupp.ext fun i => (H i).symm)
    have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h2
    exact (mul_eq_zero.mp h2).resolve_right (Nat.cast_add_one_ne_zero _)

private theorem aux_sym_6705 (P : MvPolynomial ι L) (i : ι) {n : ℕ} (hP : P.totalDegree ≤ n + 1) :
    (pderiv i P).totalDegree ≤ n := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h := (le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h
  omega

theorem kaehler_lin_indep_lem [CharZero L] [Fintype ι] (T : ι → K) (hT : ¬AlgebraicIndependent L T) :
    ¬LinearIndependent K (fun i => KaehlerDifferential.D L K (T i)) := by
  classical
  have hex : ∃ n, ∃ P : MvPolynomial ι L, P ≠ 0 ∧ aeval T P = 0 ∧ P.totalDegree = n := by
    rw [algebraicIndependent_iff] at hT
    push_neg at hT
    obtain ⟨P, h_step_44540, hP0⟩ := hT
    exact ⟨_, P, hP0, h_step_44540, rfl⟩
  obtain ⟨P, hP0, h_step_44540, h_step_43576⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ Q : MvPolynomial ι L, Q.totalDegree < Nat.find hex → aeval T Q = 0 → Q = 0 :=
    fun Q hQ h_step_49029 => by
      by_contra h_step_17208
      exact Nat.find_min hex hQ ⟨Q, h_step_17208, h_step_49029, rfl⟩
  have hconst : ¬(P = C (P.coeff 0)) := by
    intro hC
    rw [hC, aeval_C, map_eq_zero_iff _ (algebraMap L K).injective] at h_step_44540
    exact hP0 (by rw [hC, h_step_44540, map_zero])
  obtain ⟨i, hi⟩ : ∃ i, pderiv i P ≠ 0 := by
    by_contra H
    push_neg at H
    exact hconst (eq_of_mvpoly_lem_176 P H)
  have aux_sym_8921 : (pderiv i P).totalDegree < Nat.find hex := by
    rcases hd : P.totalDegree with _ | m
    · exact absurd (totalDegree_eq_zero_iff_eq_C.mp hd) hconst
    · have := aux_sym_6705 P i (le_of_eq hd)
      omega
  have aux_sym_8036 : aeval T (pderiv i P) ≠ 0 := fun h => hi (aux_sym_2099 _ aux_sym_8921 h)
  have hrel : ∑ j, aeval T (pderiv j P) • KaehlerDifferential.D L K (T j) = 0 := by
    rw [← aeval_eq_of_derivation_lem_3, h_step_44540, map_zero]
  exact Fintype.not_linearIndependent_iff.mpr ⟨_, hrel, i, aux_sym_8036⟩

end Relations

section Bases
variable {L F : Type} [Field L] [Field F] [Algebra L F]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem aux_lem_14336 {g : ℕ} {T : Fin g → F} (hT : AuxNs146 L T) :
    IsTranscendenceBasis L T := by
  obtain ⟨hind, hfin⟩ := hT
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.trans (Algebra.adjoin L (Set.range T)) (IntermediateField.adjoin L (Set.range T)) F

def auxDef_6680 (hK : kaehlerSubmoduleLinIndepDef_3) [CharZero L] {ι : Type} {x : ι → F}
    (hx : IsTranscendenceBasis L x) : Module.Basis ι F Ω[F⁄L] :=
  Module.Basis.mk (hK L F ι x hx).1 (hK L F ι x hx).2.ge

theorem kaehler_eq_lem_12 (hK : kaehlerSubmoduleLinIndepDef_3) [CharZero L] {ι : Type} {x : ι → F}
    (hx : IsTranscendenceBasis L x) (i : ι) : auxDef_6680 hK hx i = KaehlerDifferential.D L F (x i) :=
  Module.Basis.mk_apply _ _ _

theorem aux_ne_zero_lem_216 (hK : kaehlerSubmoduleLinIndepDef_3) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : AlgebraicIndependent L T) : aux_sym_198 L 1 T ≠ 0 := by
  classical
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_superset (R := L) (s := Set.range T) hT.to_subtype_range
  let b := auxDef_6680 hK ht
  let τ : Fin g → t := fun j => ⟨T j, aux_sym_1270 ⟨j, rfl⟩⟩
  simp only [aux_sym_198, one_smul]
  refine ne_zero_of_linear_map_lem_2 _ (fun j => b.coord (τ j)) fun i j => ?_
  have hb : KaehlerDifferential.D L F (T i) = b (τ i) := (kaehler_eq_lem_12 hK ht (τ i)).symm
  rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have : τ i = τ j ↔ i = j := ⟨fun h => hT.injective (congrArg Subtype.val h), fun h => h ▸ rfl⟩
  simp only [this]

theorem aux_eq_lem_4848 (hK : kaehlerSubmoduleLinIndepDef_3) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : AuxNs146 L T) (ω : ⋀[F]^g Ω[F⁄L]) : ∃! ψ, ω = aux_sym_198 L ψ T := by
  classical
  have aux_sym_8993 := aux_lem_14336 hT
  let b := auxDef_6680 hK aux_sym_8993
  have hb : ∀ j, b j = KaehlerDifferential.D L F (T j) := kaehler_eq_lem_12 hK aux_sym_8993
  have aux_sym_8036 := aux_ne_zero_lem_216 hK hT.1
  simp only [aux_sym_198, one_smul] at aux_sym_8036
  refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => smul_left_injective F aux_sym_8036 (hp.symm.trans hq)
  have hmem : ω ∈ Submodule.span F (Set.range (exteriorPower.ιMulti F g (M := Ω[F⁄L]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨Matrix.det (fun i j => b.repr (v i) j), ?_⟩
    have aux_sym_6589 : ∀ i, v i = ∑ j, b.repr (v i) j • KaehlerDifferential.D L F (T j) := fun i => by
      conv_lhs => rw [← b.sum_repr (v i)]
      simp only [hb]
    calc exteriorPower.ιMulti F g v
        = exteriorPower.ιMulti F g (fun i => ∑ j, b.repr (v i) j • KaehlerDifferential.D L F (T j)) :=
          congrArg _ (funext aux_sym_6589)
      _ = _ := det_sum_lem_6 _ _
  | zero => exact ⟨0, by simp [aux_sym_198]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by simp [aux_sym_198, add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c * p, by simp [aux_sym_198, mul_smul]⟩

theorem aux_lem_9554 {g : ℕ} {T T' : Fin g → F} (hT : AuxNs146 L T)
    (hT' : AlgebraicIndependent L T') : AuxNs146 L T' := by
  classical
  have aux_sym_8993 := aux_lem_14336 hT
  have htb' : IsTranscendenceBasis L T' :=
    hT'.isTranscendenceBasis_of_trdeg_le_of_finite aux_sym_8993.cardinalMk_eq_trdeg.ge
  refine ⟨hT', ?_⟩
  haveI : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) F := hT.2
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range T')) F := htb'.isAlgebraic_field
  let K := IntermediateField.adjoin L (Set.range T)
  let K' := IntermediateField.adjoin L (Set.range T')
  let b := Module.finBasis K F
  let S : Set F := Set.range T ∪ Set.range (fun k => (b k : F))
  have hle : K ≤ (IntermediateField.adjoin K' S).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    exact fun z hz => IntermediateField.subset_adjoin K' S (Or.inl hz)
  have hS : IntermediateField.adjoin K' S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← b.sum_repr y]
    refine IntermediateField.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact IntermediateField.mul_mem _ (hle (b.repr y k).2)
      (IntermediateField.subset_adjoin K' S (Or.inr ⟨k, rfl⟩))
  haveI : Finite S := ((Set.finite_range T).union (Set.finite_range _)).to_subtype
  have hfd : FiniteDimensional K' (IntermediateField.adjoin K' S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [hS] at hfd
  exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv

theorem derivation_eq_lem_7 (hK : kaehlerSubmoduleLinIndepDef_3) [CharZero L] {g : ℕ} {T : Fin g → F}
    (hT : AuxNs146 L T) : ∃ D : Fin g → Derivation L F F,
      ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j) := by
  have aux_sym_8993 := aux_lem_14336 hT
  refine ⟨fun j => ((auxDef_6680 hK aux_sym_8993).coord j).compDer (KaehlerDifferential.D L F), fun f => ?_⟩
  conv_lhs => rw [← (auxDef_6680 hK aux_sym_8993).sum_repr (KaehlerDifferential.D L F f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kaehler_eq_lem_12]
  rfl

end Bases

theorem aux_lem_19242 (hK : kaehlerSubmoduleLinIndepDef_3) : auxDef_800 := by
  unfold auxDef_800 AuxNs1400
  intro L F _ _ _ _ g T
  refine ⟨fun φ f a h => ?_, ⟨fun hT => aux_ne_zero_lem_216 hK hT, fun h => ?_⟩,
    fun hT => ⟨aux_eq_lem_4848 hK hT, fun T' hT' => aux_lem_9554 hT hT',
      derivation_eq_lem_7 hK hT⟩⟩
  · simp only [aux_sym_198]
    rw [show (fun i => KaehlerDifferential.D L F (f i)) = fun i => ∑ j, a i j • KaehlerDifferential.D L F (T j)
      from funext h, det_sum_lem_6, smul_smul]
  · by_contra hT
    apply h
    simp only [aux_sym_198, one_smul]
    exact AlternatingMap.map_linearDependent _ _ (kaehler_lin_indep_lem T hT)

end AuxNs1400

public theorem aux_lem_14691 : auxDef_800 :=
  AuxNs1400.aux_lem_19242 AuxNs1400.aux_lem_6209

end aux_sym_5167.aux_sym_6953.Dual
