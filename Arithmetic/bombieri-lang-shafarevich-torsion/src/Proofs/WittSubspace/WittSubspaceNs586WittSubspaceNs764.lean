module
public import Proofs.WittSubspace.WittSubspaceNs586WittSubspaceNs122

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)} {D : ℕ} {n : ConvexMeasureNs106 dep → ℕ → A}

variable (p c) in
structure WittSubspaceNs764 (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (CoreArithmeticNs786 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : matrix_linear_eventually_lem_106 p c D n = ∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem witt_subspace_exists_lem_6 [DecidableEq ι] (T : CoreArithmeticNs16 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ absDef_436 p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => absDef_436 p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem WittSubspaceNs122.witt_subspace_exists_lem_112 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) : ∃ M ν, WittSubspaceNs764 p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := witt_subspace_exists_lem_6 (p := p) (matrix_linear_eventually_lem_106 p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.witt_subspace_le_lem_74 hc).prod_eq_zero_of_coeff_lem hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.witt_subspace_le_lem_824 _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem WittSubspaceNs764.mvpoly_poly_eq_of_matrix_lem_4 (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (IsPrimeLtPred10 p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := coeff_sum_prod_mem_lem_8 hc (prime_eq_zero_lem_26 K) core_arithmetic_eq_lem_22774 core_arithmetic_prop_lem_84 (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.tensorLiouvilleDef_10 _).mono (fun _ => CoreArithmeticNs3566.core_arithmetic_prop_lem_3514) ?_
  simpa using sub_mem (h.coeff_mem_lem_14 hc β hl) h1

theorem WittSubspaceNs764.lead (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (a : CombinatoricsGraphNs4 dep) :
    ∏ β : ConvexMeasureNs106 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.tensorLiouvilleDef_10 (shift p D)).G (IsPrimeLtPred10 p a) := by
  have hle : ∀ a s : CombinatoricsGraphNs4 dep, IsPrimeLtPred10 p a s → ArtinGaloisNs1516 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (ArtinGaloisNs1516 p (Finsupp.single β 1)) := fun β =>
    (F.tensorLiouvilleDef_10 _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.witt_subspace_mem_lem_612 β 0)
  have := (F.tensorLiouvilleDef_10 (shift p D)).coeff_nat_deg_le_of_poly_lem core_arithmetic_eq_lem_24424 hle core_arithmetic_eq_lem_9960 Finset.univ
    (fun β _ => (F.tensorLiouvilleDef_10 _).witt_subspace_mem_of_witt_lem core_arithmetic_eq_lem_24424 (hn β) (a β))
    fun β _ => (F.tensorLiouvilleDef_10 _).matrix_linear_mem_lem_712 core_arithmetic_eq_lem_24424 hle core_arithmetic_eq_lem_9960 (hn β) (g.mvpoly_poly_eq_of_matrix_lem_4 h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem prod_mem_lem_230 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : ConvexMeasureNs106 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨combinatoricsGraphDef_34 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem WittSubspaceNs764.core_arithmetic_nonempty_lem (g : WittSubspaceNs764 p c F D n M ν) (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (z : ι → ℤ) :
    ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : ConvexMeasureNs106 dep, ∏ k ∈ Finset.range (β.1.2 + 1), coeffSumProdDef c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w w' : ConvexMeasureNs106 dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => coeffSumProdDef c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : ConvexMeasureNs106 dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [prod_mem_lem_230 fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (wittDef_82 p A z) (matrix_linear_eventually_lem_106 p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => witt_eq_lem_82 (prime_eq_zero_lem_26 K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_lem_44 _ fun l _ => F.prod_mem_lem_44 _ fun i _ =>
      witt_mem_of_submodule_lem hc.zero (F.matrix_linear_mem_lem_2566 (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_mem_lem_16 mvpoly_poly_ideal_exists_lem_42 _ fun l _ => F.prod_mem_lem_16 mvpoly_poly_ideal_exists_lem_42 _ fun i hi => ?_
    refine witt_mem_of_submodule_lem_6 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.matrix_linear_mem_lem_2566 (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact mvpoly_poly_ideal_exists_lem_42 _ _ (hs.sum_le_lem_10 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.witt_prod_mem_lem_4 hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => mvpoly_poly_ideal_exists_lem_42 w w' hw) h4 h3

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
