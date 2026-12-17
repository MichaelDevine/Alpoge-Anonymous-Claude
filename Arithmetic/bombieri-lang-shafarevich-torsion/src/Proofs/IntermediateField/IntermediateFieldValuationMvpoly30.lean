import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs
noncomputable section

abbrev aux_sym_8642 (V : ValuationSubring aux_sym_7787) : Type := IsLocalRing.ResidueField V

open Classical in
def localRingDef_8 (V : ValuationSubring aux_sym_7787) (a : aux_sym_7787) : aux_sym_8642 V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def mvpolyCoeffSumDef_10 {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787) : MvPolynomial ι (aux_sym_8642 V) :=
  ∑ m ∈ P.support, monomial m (localRingDef_8 V (P.coeff m))

def aux_sym_10481 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) : Ideal (MvPolynomial S.ι (aux_sym_8642 V)) :=
  Ideal.span (mvpolyCoeffSumDef_10 V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def aux_sym_9391 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) (i : S.ι) : MvPolynomial S.ι (aux_sym_8642 V) := mvpolyCoeffSumDef_10 V (S.F i)

structure MvpolyPolyAlgHomStruct (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (aux_sym_10481 S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (aux_sym_8642 V) ⧸ aux_sym_10481 S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (aux_sym_8642 V), rename Sum.inl P ∈ aux_sym_10481 S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (aux_sym_8642 V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[aux_sym_8642 V] MvPolynomial S.ι (aux_sym_8642 V)).toRingHom (X (Sum.inr j)) ∈ aux_sym_10481 S V
  maps : ∀ P ∈ aux_sym_10481 S V, bind₁ (aux_sym_9391 S V) P ∈ aux_sym_10481 S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (aux_sym_8642 V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (aux_sym_8642 V) O →
    aux_sym_10481 S V ≤ aux_sym_407 (aux_sym_8642 V) y →
    max 1 (aux_sym_9734 O fun i => aeval y (aux_sym_9391 S V (.inl i))) = max 1 (aux_sym_9734 O fun i => y (.inl i)) ^ S.d

def auxDef_14261 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V) : AuxStruct217 (aux_sym_8642 V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := aux_sym_10481 S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := aux_sym_9391 S V
  maps := h.maps
  pole := h.pole

theorem aux_lem_23617 (V : ValuationSubring aux_sym_7787) : IsAlgClosed (aux_sym_8642 V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p aux_sym_6094 hirr => ?_)
  obtain ⟨q, h_step_8780, h_step_32603, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) aux_sym_6094
  have aux_sym_8921 : (q.map (algebraMap V aux_sym_7787)).degree ≠ 0 := by
    rw [hqm.degree_map, h_step_32603]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ aux_sym_8921
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := aux_sym_7787)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V aux_sym_7787 (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V aux_sym_7787)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← h_step_8780, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem alg_hom_comap_lt_lem (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap aux_sym_7787 Ω)).valuation (p : aux_sym_7787) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : aux_sym_7787)) ∈ O.comap (algebraMap aux_sym_7787 Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap aux_sym_7787 Ω)).valuation (p : aux_sym_7787) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : aux_sym_7787))⁻¹ ∈ O.comap (algebraMap aux_sym_7787 Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : aux_sym_7787) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap aux_sym_7787 Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem local_ring_eq_lem_6 (V : ValuationSubring aux_sym_7787) (a : V) : localRingDef_8 V (a : aux_sym_7787) = IsLocalRing.residue V a := by
  simp [localRingDef_8, a.2]

theorem mvpoly_local_ring_eq_of_coeff_lem_2 {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = mvpolyCoeffSumDef_10 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold mvpolyCoeffSumDef_10
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← local_ring_eq_lem_6 V ⟨P.coeff m, hP m⟩]

theorem aeval_eq_of_mvpoly_coeff_lem {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → aux_sym_7787) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => localRingDef_8 V (w i)) (mvpolyCoeffSumDef_10 V P) = localRingDef_8 V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := mvpoly_local_ring_eq_of_coeff_lem_2 V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => localRingDef_8 V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact local_ring_eq_lem_6 V (w' i)
  have aux_sym_5848 : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, aux_sym_5848, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (aux_sym_8642 V) (aux_sym_8642 V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap aux_sym_7787 aux_sym_7787).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : aux_sym_7787) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, local_ring_eq_lem_6]

theorem aux_eq_lem_5024 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V) (w : S.ι → aux_sym_7787) (hw : ∀ i, w i ∈ V) :
    (auxDef_14261 S V h).aux_sym_387 (fun i => localRingDef_8 V (w i)) = fun i => localRingDef_8 V (S.aux_sym_387 w i) := by
  funext j
  show aeval (fun i => localRingDef_8 V (w i)) (aux_sym_9391 S V j) = localRingDef_8 V (aeval w (S.F j))
  exact aeval_eq_of_mvpoly_coeff_lem V (S.F j) (h.coef j) w hw

theorem aux_mem_lem_1874 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V) (w : S.ι → aux_sym_7787)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.aux_sym_387 w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem aux_mem_lem_2186 (S : aux_sym_10109 aux_sym_7787) (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V) (x : S.ι → aux_sym_7787) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.aux_sym_387^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact aux_mem_lem_1874 S V h _ ih i

theorem local_ring_eq_of_intermediate_field_prime_lem (K : IntermediateField ℚ aux_sym_7787) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring aux_sym_7787) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : aux_sym_7787) < 1) :
    {r : aux_sym_8642 V | ∃ a : V, (a : aux_sym_7787) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : aux_sym_8642 V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (aux_sym_8642 V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (aux_sym_8642 V) := ZMod.algebra (aux_sym_8642 V) p
  set S0 := {r : aux_sym_8642 V | ∃ a : V, (a : aux_sym_7787) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (aux_sym_8642 V), (LinearIndependent (ZMod p) fun i : t => (i : aux_sym_8642 V)) →
      (t : Set (aux_sym_8642 V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht aux_sym_1270
    have hlift : ∀ i : t, ∃ a : V, (a : aux_sym_7787) ∈ K ∧ IsLocalRing.residue V a = i := fun i => aux_sym_1270 i.2
    choose a haK aux_sym_9696 using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have h_step_4797 : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      obtain ⟨i0, aux_sym_8999⟩ := aux_sym_8036
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro aux_sym_6653; apply aux_sym_8999; rw [Finset.gcd_eq_zero_iff] at aux_sym_6653; exact aux_sym_6653 i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : aux_sym_7787)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : aux_sym_8642 V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, aux_sym_9696 i, Algebra.smul_def, map_intCast]
      have aux_sym_3246 : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => aux_sym_3246 i
      rw [hgcd] at h5
      have aux_sym_10106 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast aux_sym_10106)
    have h_step_34161 : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 h_step_4797
    have h7 := h_step_34161.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, h_step_23559, h_step_47815, h_step_8315⟩ := exists_linearIndependent (ZMod p) S0
  have h_step_11911 : b.Finite := by
    by_contra hinf
    obtain ⟨t, aux_sym_8993, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have h_step_47179 : LinearIndependent (ZMod p) fun i : t => (i : aux_sym_8642 V) := h_step_8315.comp (fun i : t => (⟨i.1, aux_sym_8993 i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t h_step_47179 (aux_sym_8993.trans h_step_23559)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← h_step_47815]; exact FiniteDimensional.span_of_finite (ZMod p) h_step_11911
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (aux_sym_8642 V)))).subset Submodule.subset_span

theorem eq_of_prime_lem_26 (S : aux_sym_10109 aux_sym_7787) (x : S.ι → aux_sym_7787) (V : ValuationSubring aux_sym_7787) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : aux_sym_7787) < 1) : {u : S.ι → aux_sym_8642 V | ∃ n, u = fun i => localRingDef_8 V (S.aux_sym_387^[n] x i)}.Finite := by
  classical
  set G : Set aux_sym_7787 := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have h_step_36023 : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have h_step_9405 : ∀ n i, S.aux_sym_387^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [AuxStruct217.aux_sym_387]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using h_step_36023 i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (local_ring_eq_of_intermediate_field_prime_lem (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : aux_sym_8642 V)
    {r : aux_sym_8642 V | ∃ a : V, (a : aux_sym_7787) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [localRingDef_8]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, h_step_9405 n i, rfl⟩
  · exact Or.inl rfl

theorem alg_hom_comap_eq_lem_6 (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (O : ValuationSubring Ω) (a c : aux_sym_7787)
    (ha : a ∈ O.comap (algebraMap aux_sym_7787 Ω)) (hc : c ∈ O.comap (algebraMap aux_sym_7787 Ω))
    (h : O.valuation (algebraMap aux_sym_7787 Ω a - algebraMap aux_sym_7787 Ω c) < 1) :
    localRingDef_8 (O.comap (algebraMap aux_sym_7787 Ω)) a = localRingDef_8 (O.comap (algebraMap aux_sym_7787 Ω)) c := by
  unfold localRingDef_8
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap aux_sym_7787 Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have aux_sym_1515 : ((u : O.comap (algebraMap aux_sym_7787 Ω)) : aux_sym_7787) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap aux_sym_7787 Ω)) : aux_sym_7787) * (((u⁻¹ : (O.comap (algebraMap aux_sym_7787 Ω))ˣ) :
      O.comap (algebraMap aux_sym_7787 Ω)) : aux_sym_7787) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap aux_sym_7787 Ω (((u⁻¹ : (O.comap (algebraMap aux_sym_7787 Ω))ˣ) : O.comap (algebraMap aux_sym_7787 Ω)) : aux_sym_7787) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap aux_sym_7787 Ω))ˣ) : O.comap (algebraMap aux_sym_7787 Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap aux_sym_7787 Ω z)) hinv
  simp only [map_mul, map_one, aux_sym_1515, map_sub] at h1
  have : O.valuation (algebraMap aux_sym_7787 Ω a - algebraMap aux_sym_7787 Ω c) *
      O.valuation (algebraMap aux_sym_7787 Ω (((u⁻¹ : (O.comap (algebraMap aux_sym_7787 Ω))ˣ) : O.comap (algebraMap aux_sym_7787 Ω)) : aux_sym_7787))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap aux_sym_7787 Ω a - algebraMap aux_sym_7787 Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem aeval_lt_of_mvpoly_alg_hom_lem_2 (ι : Type) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι aux_sym_7787) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap aux_sym_7787 Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (aux_sym_6589 : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap aux_sym_7787 Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap aux_sym_7787 Ω) →+* O :=
    ((algebraMap aux_sym_7787 Ω).comp (O.comap (algebraMap aux_sym_7787 Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap aux_sym_7787 Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, aux_sym_6589 i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, aux_sym_6589 i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem alg_hom_comap_lem_2 (S : aux_sym_10109 aux_sym_7787) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (O : ValuationSubring Ω)
    (h : MvpolyPolyAlgHomStruct S (O.comap (algebraMap aux_sym_7787 Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → aux_sym_7787)
    (hy : ∀ b, S.aux_sym_387 (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap aux_sym_7787 Ω) ∧ O.valuation (y b i - algebraMap aux_sym_7787 Ω (w b i)) < 1) (b : ℤ) :
    (fun i => localRingDef_8 (O.comap (algebraMap aux_sym_7787 Ω)) (S.aux_sym_387 (w (b + 1)) i)) =
      fun i => localRingDef_8 (O.comap (algebraMap aux_sym_7787 Ω)) (w b i) := by
  funext i
  have h_step_33697 : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap aux_sym_7787 Ω (w c j)) + algebraMap aux_sym_7787 Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.aux_sym_387 (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply alg_hom_comap_eq_lem_6 Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap aux_sym_7787 Ω (S.aux_sym_387 (w (b + 1)) i) =
        aeval (fun j => algebraMap aux_sym_7787 Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have aux_sym_7858 : algebraMap aux_sym_7787 Ω (S.aux_sym_387 (w (b + 1)) i) - algebraMap aux_sym_7787 Ω (w b i) =
        (aeval (fun j => algebraMap aux_sym_7787 Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap aux_sym_7787 Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [aux_sym_7858]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply aeval_lt_of_mvpoly_alg_hom_lem_2 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact h_step_33697 (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem aux_eq_lem_10427 {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem aux_lt_lem_174 {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := aux_eq_lem_10427 f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := aux_eq_lem_10427 f z h (b + n.factorial) i
    have e2 := aux_eq_lem_10427 f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end aux_sym_10583
