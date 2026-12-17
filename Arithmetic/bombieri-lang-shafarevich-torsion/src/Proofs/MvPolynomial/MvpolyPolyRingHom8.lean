module
public import Proofs.MvPolynomial.MvpolyPolySubmodule2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

def mvpolyProdDef_11 {η : Type} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def mvpolySumDef_42 {η : Type} (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * mvpolyProdDef_11 σ

namespace AuxNs3551

variable (P : AuxNs3551 g M)

private theorem card_eq_lem_184 : Fintype.card (aux_sym_10374 g 2) = 4 ^ g := by
  simp only [aux_sym_10374, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem aux_lem_18186 (i : P.AuxNs73) : AuxNs4854 (P.aux_sym_257 i) (P.auxDef_10981 i) := by
  rcases i with a | y
  · exact alg_hom_lem_9 (aux_lem_8698 M a)
  · exact P.fld_2574 y

private theorem aux_mem_lem_1753 (a : aux_sym_10374 g M) : algHomDef_40 M a ∈ subalgebraDef_12 g M :=
  Subalgebra.mem_map.2 ⟨aux_sym_3115 M a, aux_sym_4061 M a, rfl⟩

private theorem aux_mem_lem_1537 (i : P.AuxNs73) : P.auxDef_10981 i ∈ subfieldDef_2 g M := by
  rcases i with a | y
  · exact aux_subset_lem_195 g M (aux_mem_lem_1753 a)
  · exact P.fld_2579 y

private theorem aux_lem_24047 (i : P.AuxNs73) : IsIntegral (subalgebraDef_12 g M) (P.auxDef_10981 i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨algHomDef_40 M a, aux_mem_lem_1753 a⟩ : subalgebraDef_12 g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (aux_sym_10374 g M) ℤ →+* subalgebraDef_12 g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨algHomDef_40 M a, aux_mem_lem_1753 a⟩
    have hφ : (algebraMap (subalgebraDef_12 g M) (aux_sym_10545 g)).comp φ =
        eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem mvpoly_aeval_lt_lem_2 (Q : MvPolynomial P.AuxNs73 ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.AuxNs73 ℤ), 0 < n ∧ aeval P.auxDef_10981 G = n * aeval P.auxDef_10981 Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (aux_sym_10545 g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem aux_lem_13913 (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    (mvpolySumDef_42 (η := P.η) n).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g) := by
  unfold mvpolySumDef_42
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.aux_sym_257) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.AuxNs73 ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.aux_sym_257 (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, card_eq_lem_184, smul_eq_mul, mul_one] at h
  exact h

theorem alg_hom_aeval_lem_2 (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    aeval P.auxDef_10981 (mvpolyProdDef_11 (η := P.η) σ) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1 := by
  simp [mvpolyProdDef_11, prodDef_72, auxDef_10981, algHomDef_40, map_prod]

theorem alg_hom_aeval_eq_lem_17 (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    aeval P.auxDef_10981 (mvpolySumDef_42 (η := P.η) n) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n) := by
  simp only [mvpolySumDef_42, sumDef_171, map_sum, map_mul, alg_hom_aeval_lem_2, eq_intCast, map_intCast]

theorem mem_of_mvpoly_lem_28 {G : MvPolynomial P.AuxNs73 ℤ} (hG : G ∈ P.aux_decl_323) (m : ℕ) :
    weightedHomogeneousComponent P.aux_sym_257 m G ∈ P.aux_decl_323 := by
  exact RingHom.mem_ker.2 (aeval_eq_zero_of_mvpoly_lem_25 P.aux_lem_18186 (RingHom.mem_ker.1 hG) m)

theorem aeval_of_mvpoly_lem_45 {G : MvPolynomial P.AuxNs73 ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.aux_sym_257 d) : AuxNs4854 d (aeval P.auxDef_10981 G) := by
  exact _root_.aux_sym_5167.aux_sym_6953.aeval_of_mvpoly_lem_45 P.aux_lem_18186 hG

theorem aeval_lem_21 {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.AuxNs73 ℤ), 0 < n ∧
      aeval P.auxDef_10981 G = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F := by
  have hmem : algebraMap (aux_sym_765 g) (aux_sym_10545 g) F ∈ P.ring :=
    P.fld_1130 (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.mvpoly_aeval_lt_lem_2 Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem mvpoly_alg_hom_lt_lem_3 {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) {d : ℕ}
    (hd : AuxNs6355 d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.AuxNs73 ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.aux_sym_257 d ∧
      aeval P.auxDef_10981 G = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F := by
  obtain ⟨n, G, hn, e⟩ := P.aeval_lem_21 hF
  refine ⟨n, weightedHomogeneousComponent P.aux_sym_257 d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (aux_sym_765 g) (aux_sym_10545 g) F
  let s := insert d (Finset.range (weightedTotalDegree P.aux_sym_257 G + 1))
  let x : ℕ → aux_sym_10545 g := fun m => aeval P.auxDef_10981 (weightedHomogeneousComponent P.aux_sym_257 m G) +
    if m = d then ((-1 : ℤ) : aux_sym_10545 g) * (((n : ℤ) : aux_sym_10545 g) * y) else 0
  have hx : ∀ m ∈ s, AuxNs4854 m (x m) := by
    intro m _
    have hc := P.aeval_of_mvpoly_lem_45
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.aux_sym_257) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((alg_hom_lem_9 hd).aux_lem_101 n).aux_lem_101 (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.aux_sym_257 m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.aux_sym_257 m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have aux_sym_6647 : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := AuxNs4854.aux_eq_zero_lem_11 hx aux_sym_6647 d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aeval_mem_of_mvpoly_lem (G : MvPolynomial P.AuxNs73 ℤ) : aeval P.auxDef_10981 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aeval_mem_of_mvpoly_lem_22 (G : MvPolynomial P.AuxNs73 ℤ) :
    aeval P.auxDef_10981 G ∈ subfieldDef_2 g M ∧ IsIntegral (subalgebraDef_12 g M) (aeval P.auxDef_10981 G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.aux_mem_lem_1537 i)
  · suffices h : aeval P.auxDef_10981 G ∈ integralClosure (subalgebraDef_12 g M) (aux_sym_10545 g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.aux_lem_24047 i)

end AuxNs3551

end aux_sym_5167.aux_sym_6953
