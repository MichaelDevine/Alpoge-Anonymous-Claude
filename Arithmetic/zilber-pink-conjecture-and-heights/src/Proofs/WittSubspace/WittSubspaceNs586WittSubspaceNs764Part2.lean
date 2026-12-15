module
public import Proofs.WittSubspace.WittSubspaceNs586WittSubspaceNs122Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)} {D : ℕ} {n : ConvexMeasureNs106 dep → ℕ → A}


variable (p c) in
structure WittSubspaceNs764 (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (CoreArithmeticNs786 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : matrix_linear_eventually_lem_106 p c D n = ∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem witt_subspace_exists_lem_6 [DecidableEq ι] (T : CoreArithmeticNs16 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ absDef_436 p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, absDef_436 p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := absDef_436 p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem WittSubspaceNs122.witt_subspace_exists_lem_112 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) : ∃ M ν, WittSubspaceNs764 p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := witt_subspace_exists_lem_6 (p := p) (matrix_linear_eventually_lem_106 p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.witt_subspace_le_lem_74 hc).prod_eq_zero_of_coeff_lem hc K M hM
  exact ⟨M, ν, hd, fun l i => h.witt_subspace_le_lem_824 _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem WittSubspaceNs764.mvpoly_poly_eq_of_matrix_lem_4 (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.tensorLiouvilleDef_10 (shift p D)).G (IsPrimeLtPred10 p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := coeff_sum_prod_mem_lem_8 (c := c) hc (prime_eq_zero_lem_26 K) core_arithmetic_eq_lem_22774 core_arithmetic_prop_lem_84
    (F := F.tensorLiouvilleDef_10 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.coeff_mem_lem_14 hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.tensorLiouvilleDef_10 _).mono (fun _ hs => CoreArithmeticNs3566.core_arithmetic_prop_lem_3514 hs) h2

theorem WittSubspaceNs764.lead (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (a : CombinatoricsGraphNs4 dep) :
    ∏ β : ConvexMeasureNs106 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.tensorLiouvilleDef_10 (shift p D)).G (IsPrimeLtPred10 p a) := by
  have hy : ∀ β, n β D ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (ArtinGaloisNs1516 p (Finsupp.single β 1)) := fun β =>
    (F.tensorLiouvilleDef_10 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.witt_subspace_mem_lem_612 β 0)
  have key := (F.tensorLiouvilleDef_10 (shift p D)).coeff_nat_deg_le_of_poly_lem (R' := IsPrimeLtPred10 p) core_arithmetic_eq_lem_24424 (fun _ _ h => ⟨h.1, h.2.le⟩)
    core_arithmetic_eq_lem_9960 Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.tensorLiouvilleDef_10 _).witt_subspace_mem_of_witt_lem core_arithmetic_eq_lem_24424 (hy β) _) fun β _ =>
      (F.tensorLiouvilleDef_10 _).matrix_linear_mem_lem_712 (R' := IsPrimeLtPred10 p) core_arithmetic_eq_lem_24424 (fun _ _ h => ⟨h.1, h.2.le⟩) core_arithmetic_eq_lem_9960 (hy β)
        (g.mvpoly_poly_eq_of_matrix_lem_4 h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem prod_mem_lem_230 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : ConvexMeasureNs106 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem prod_mem_lem_352 {S : (ConvexMeasureNs106 dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (h_exp_le_hyp_114 : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : ConvexMeasureNs106 dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [prod_mem_lem_230 fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.prod_mem_lem_16 hS _ fun l _ => F.prod_mem_lem_16 hS _ fun i hi =>
      h_exp_le_hyp_114 l i (Finset.mem_Ico.1 hi).1)
    (F.prod_mem_lem_44 _ fun l _ => F.prod_mem_lem_44 _ fun i _ => hE l _))

theorem WittSubspaceNs764.core_arithmetic_nonempty_lem (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (z : ι → ℤ) :
    ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : ConvexMeasureNs106 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        coeffSumProdDef c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.witt_prod_mem_lem_4 hc z, g.eq]
  simp only [map_prod, witt_eq_lem_82 (prime_eq_zero_lem_26 (A := A) K)]
  refine prod_mem_lem_352 (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => coeffSumProdDef c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => witt_mem_of_submodule_lem (p := p) hc.zero
      (F.matrix_linear_mem_lem_2566 (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => witt_mem_of_submodule_lem_6 (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.tensorLiouvilleDef_10 (shift p D)).witt_subspace_mem_of_witt_lem core_arithmetic_eq_lem_22774 (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.sum_le_lem_10 ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
