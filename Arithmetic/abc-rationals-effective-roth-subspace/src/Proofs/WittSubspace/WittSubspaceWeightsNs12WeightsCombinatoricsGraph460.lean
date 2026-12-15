import Proofs.WittSubspace.WittSubspaceWeightsNs12EvaluationPrime202

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section combinatoricsGraphDef_460
variable (S : Type) [CommRing S]

private def combinatoricsGraphDef_460 : WittJetPolynomials.FilteredRingGrading S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem mono_iff_lem_4 {x : ℤ} {a : S} : a ∈ (combinatoricsGraphDef_460 S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem mono_eq_lem_44 : Monotone (combinatoricsGraphDef_460 S).F := fun _ _ h _ ha =>
  mono_iff_lem_4.2 ((mono_iff_lem_4.1 ha).imp_left h.trans')

private theorem mvpoly_poly_eq_zero_of_witt_lem_2 {p m : ℕ} (a : WittVector p S) : WittJetPolynomials.LinearRecurrenceNs54 (combinatoricsGraphDef_460 S) 0 m a :=
  fun _ _ => mono_iff_lem_4.2 (Or.inl (by simp))

end combinatoricsGraphDef_460

section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittJetPolynomials.FilteredRingGrading R} {m : ℕ}

private theorem witt_subspace_eq_of_witt_lem_48 (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z v)) (d : σ →₀ ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem : WittJetPolynomials.LinearRecurrenceNs54 F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem witt_subspace_prop_of_witt_lem_32 {z z' : WittVector p R} {γ δ : ℤ} (hz : WittJetPolynomials.LinearRecurrenceNs54 F γ m z)
    (hz' : WittJetPolynomials.LinearRecurrenceNs54 F γ m z') (hd : WittJetPolynomials.LinearRecurrenceNs54 F (δ + γ) m (z - z')) (k : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20 : WittJetPolynomials.LinearRecurrenceNs54 F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 (γ := k * γ) fun i hi => ?_).mul hd).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).core_arithmetic_eq_lem_216 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem witt_subspace_eq_of_witt_lem_54 (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z v)) (hz' : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (γ v) m (z' v))
    (hd : ∀ v, WittJetPolynomials.LinearRecurrenceNs54 F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20 : WittJetPolynomials.LinearRecurrenceNs54 F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).core_arithmetic_eq_lem_216 (by ring)).add
      (((witt_subspace_prop_of_witt_lem_32 (hz v) (hz' v) (hd v) k).mul (witt_subspace_eq_of_witt_lem_48 z' γ hz' b)).core_arithmetic_eq_lem_216 (by ring))

end coreArithmeticDef_2934

section weights

private theorem witt_subspace_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    deg_ne_lem p 1 J * (p : ℝ) ^ m = Finsupp.weight (primeDef_202 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← witt_subspace_eq_of_prime_lem_90 (m + 1) J]
  ring

private theorem sum_eq_lem_2478 {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem sum_le_lem_46 {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev mvpolyPolyDef_1304 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading S) (k : ℤ) :
    WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 S dep) :=
  mvpolyPolyDef_1098 Φ (k • Finsupp.weight (primeDef_202 p))

private theorem witt_mvpoly_poly_prop_lem_2 {σ : Type} {Φ : WittJetPolynomials.FilteredRingGrading S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m a) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact combinatorics_graph_mem_lem_356 w (ha j hj)

private theorem witt_subspace_mem_lem_192 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading S) (k : ℤ) (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p Φ k) (-k) m (threeSiteGhzOrWittVar p dep S l) :=
  witt_subspace_eq_lem_2724 _ l m fun v _ => combinatorics_graph_mem_lem_132 v (by simp [Finsupp.weight_single, primeDef_202])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem witt_prop_of_mvpoly_lem_6 {Φ : WittJetPolynomials.FilteredRingGrading S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, WittJetPolynomials.LinearRecurrenceNs54 Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (hc : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m (η i)) (i : ν) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)) ∧
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [sum_le_lem_46 (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (threeSiteGhzOrWittVar p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact witt_subspace_mem_lem_192 Φ _ m l
    refine ((witt_mvpoly_poly_prop_lem_2 _ (hN i d)).mul (witt_subspace_eq_of_witt_lem_48 _ _ hz d)).mono (mono_prop_lem_14 hΦ _) ?_
    rw [sum_eq_lem_2478]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (threeSiteGhzOrWittVar p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact witt_subspace_mem_lem_192 (combinatoricsGraphDef_460 S) 1 m l
    refine ((witt_mvpoly_poly_prop_lem_2 _ (mvpoly_poly_eq_zero_of_witt_lem_2 ((N i).coeff d))).mul (witt_subspace_eq_of_witt_lem_48 _ _ hz d)).mono
      (mono_prop_lem_14 mono_eq_lem_44 _) ?_
    rw [sum_eq_lem_2478]
    linarith [(key d hd).2]

private theorem witt_subspace_prop_of_witt_mvpoly_lem_90
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m (η i))
    (val_fld_128 : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m (η' i))
    (hd : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (threeSiteGhzOrWittVar p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (threeSiteGhzOrWittVar p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (threeSiteGhzOrWittVar p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1))
      (hζ : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (threeSiteGhzOrWittVar p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact witt_subspace_mem_lem_192 (combinatoricsGraphDef_460 S) 1 m l
  have h_step_hyp_42908 (v : ν ⊕ κ) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (threeSiteGhzOrWittVar p _ S) v - Sum.elim η' (threeSiteGhzOrWittVar p _ S) v) := by
    rcases v with l | l
    · exact (hd l).core_arithmetic_eq_lem_216 (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  refine ((witt_mvpoly_poly_prop_lem_2 _ (mvpoly_poly_eq_zero_of_witt_lem_2 ((N i).coeff d))).mul (witt_subspace_eq_of_witt_lem_54 _ _
      _ _ (hz η hη) (hz η' val_fld_128) h_step_hyp_42908 d)).mono (mono_prop_lem_14 mono_eq_lem_44 _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := sum_le_lem_46 (f := fun l => d (.inl l)) hl
  rw [sum_eq_lem_2478]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [sum_le_lem_46 (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem witt_exists_lem_4 : IsWittMvpolyPolyExistsPred20 := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, h_lt_hyp_1032, hη⟩ : ∃ η : ℕ → ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (threeSiteGhzOrWittVar p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p Φ (2 * c)) (-c) m (η r i) ∧
        WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [h_lt_hyp_1032] using ⟨WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20, WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20⟩
    | succ r ih =>
      rw [hη]
      exact witt_prop_of_mvpoly_lem_6 hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1304 p (combinatoricsGraphDef_460 S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [h_lt_hyp_1032] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (witt_subspace_prop_of_witt_mvpoly_lem_90 hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).core_arithmetic_eq_lem_216
        (by push_cast; ring)
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro J matrix_eq_zero_lem_168
    rcases mono_iff_lem_4.1 (coeff_iff_of_mvpoly_poly_lem.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ matrix_linear_eq_lem_7668, witt_subspace_eq_of_prime_lem_2]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (primeDef_202 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp matrix_eq_zero_lem_168)
  · refine hΦ ?_ (coeff_iff_of_mvpoly_poly_lem.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, sum_eq_lem_894]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (threeSiteGhzOrWittVar p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
    intro J matrix_eq_zero_lem_168
    rcases mono_iff_lem_4.1 (coeff_iff_of_mvpoly_poly_lem.1 ((diff (t * p ^ m) i).mvpoly_poly_eq_lem_14 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right matrix_linear_eq_lem_7668, witt_subspace_eq_of_prime_lem_2]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (primeDef_202 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp matrix_eq_zero_lem_168)

end ExplicitBounds.WittSubspaceWeightsNs12
