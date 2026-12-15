import Proofs.TensorLiouville.CoreArithmeticNs2522TensorLiouvilleMatrixPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic3024Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1526MatrixSumExistsPart3
import Proofs.SchemesCurves.CoreArithmeticNs2522AbelianHeightsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs1526IdealAbsMemPart2
import Proofs.ArtinGalois.CoreArithmeticNs1526ArtinGaloisEqPart2

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open CoreArithmeticNs120 Finset Module

variable {n : ℕ} {K : schemesCurvesDef_174} {β : Basis (Fin n) ℚ K}

theorem core_arithmetic_exists_lem_1128 {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (CoreArithmeticNs2216 f)} {κ : Fin n →
    CoreArithmeticNs2216 f}
    {L : Finset (MatrixLinearBaseNs n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : SchemesCurvesStruct128 K,
      CoreArithmeticNs3336 (x.2.2.core_arithmetic_eq_lem_110 β) A →
      (IsCoreArithmeticExistsPred10 Z κ q d x y ↔ CoreArithmeticNs3336 (y.2.2.core_arithmetic_eq_lem_110 β) A)) (A : SchemesCurvesStruct128 K) :
    ((∃ x ∈ L, CoreArithmeticNs3336 (x.2.2.core_arithmetic_eq_lem_110 β) A) → ∃ w ∈ IsMatrixAbsLePred2 Z κ q d L, CoreArithmeticNs3336 (w.core_arithmetic_eq_lem_110 β) A) ∧
      ∀ w ∈ IsMatrixAbsLePred2 Z κ q d L, ∀ w' ∈ IsMatrixAbsLePred2 Z κ q d L, CoreArithmeticNs3336 (w.core_arithmetic_eq_lem_110 β) A →
        CoreArithmeticNs3336 (w'.core_arithmetic_eq_lem_110 β) A → w = w' := by
  classical
  simp only [IsMatrixAbsLePred2, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | CoreArithmeticNs3336 (x.2.2.core_arithmetic_eq_lem_110 β) A} (·.2.2.coreArithmeticDef_110) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact ExplicitConstantsForm.inj_eq_lem_534 ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem core_arithmetic_exists_of_sum_lem_6 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (coreArithmeticDef_110 β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : IsDiscrFinrankLePred2 (fun _ => b + n) D)
    (coreArithmeticDef_826 : IsDiscrFinrankExistsPred4 (fun _ => b + n) Q W) (hg : g ≤ b) (hν : detSumDef_2 T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (polynomialRingsDef_400 g q d).factorial = k)
    (hH : W ν k + 2 * artinGaloisDef_112 g k ^ 2 = H) {out}
      (eq : IsAbsSumLePred22 (IsAbsNePred18 T δ g k q d H (coreArithmeticDef_2746 T H)) = out) :
    (∀ w ∈ out, ∃ A : SchemesCurvesStruct128 K, schemesCurvesDef_674 A = g ∧ AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧
      CoreArithmeticNs3336 (w.core_arithmetic_eq_lem_110 β) A) ∧ ∀ A : SchemesCurvesStruct128 K,
      (schemesCurvesDef_674 A = g → AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ w ∈ out, CoreArithmeticNs3336 (w.core_arithmetic_eq_lem_110 β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, CoreArithmeticNs3336 (w.core_arithmetic_eq_lem_110 β) A → CoreArithmeticNs3336 (w'.core_arithmetic_eq_lem_110 β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := core_arithmetic_exists_of_sum_lem_2 (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (artin_galois_eq_of_matrix_sum_lem table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    core_arithmetic_exists_of_prime_norm_lem (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ discr_prime_norm_ne_zero_lem table)
    (fun p _ ι l => (norm_eq_of_prime_lem_40 table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, detSumDef_2]
    omega
  have matrix_linear_eq_lem_10600 := (discr_sum_le_lem table).trans hν.le
  have above {A : SchemesCurvesStruct128 K} (good : AbsStruct18 b (coreArithmeticDef_110 β δ) A) : IsArtinGaloisLePred30 (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (norm_eq_of_prime_lem_40 table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have convexMeasureDef_638 (x) (hx : x ∈ absSumDef_26 g k κ q T δ H (coreArithmeticDef_2746 T H) ζ) :
    ∃ (c : _) (A : SchemesCurvesStruct128 K), x.WittSubspaceNs φ β c ∧
      c.CoreArithmeticModelNs K ν ∧ c.ConvexMeasureNs1206 (φ ζ) q (polynomialRingsDef_400 g q d) ∧ c.ArtinGaloisNs138 A ∧ schemesCurvesDef_674 A = g ∧
        AbsStruct18 b (coreArithmeticDef_110 β δ) A :=
    have ⟨c, convex_measure_prop_lem_1812, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, h_step_hyp_35862, _⟩ := valid.core_arithmetic_exists_of_discr_finrank_lem
    ⟨c, A, convex_measure_prop_lem_1812, valid, deep, h_step_hyp_35862, dim, dim.trans_le hg,
      (norm_iff_lem_18 int valid nine h_step_hyp_35862).1 ⟨two, three⟩⟩
  have key := core_arithmetic_exists_lem_1128 (β := β) (Z := witt_subspace_eq_zero_lem f (coreArithmeticDef_2746 T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, convex_measure_prop_lem_1812, valid, deep, a, -, good⟩ := convexMeasureDef_638 x hx
    obtain ⟨c', B₀, has_deriv_deriv_eq_of_diff_lem_12, valid', h_step_hyp_8720, a', -⟩ := convexMeasureDef_638 y hy
    have i := convex_measure_prop_lem_1812.2.2 A₀ a
    have i' := has_deriv_deriv_eq_of_diff_lem_12.2.2 B₀ a'
    exact (real.combinatorics_graph_lt_lem_728 hκ convex_measure_prop_lem_1812 has_deriv_deriv_eq_of_diff_lem_12).trans ⟨fun l =>
      (i'.schemes_curves_prop_lem_350 (core_arithmetic_eq_lem_6802 K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep h_step_hyp_8720 a a' l)).schemes_curves_prop_lem_350 (p.schemes_curves_prop_lem_950 i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg matrix_linear_eq_lem_10600 (hg.trans le_self_add) (above good) valid valid' deep h_step_hyp_8720 a a'
          ((p'.schemes_curves_prop_lem_350 (i.schemes_curves_prop_lem_950 p)).schemes_curves_prop_lem_950 i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, convex_measure_prop_lem_1812, -, -, a, dim, good⟩ := convexMeasureDef_638 x (mem_filter.1 hx).1
    exact ⟨A, dim, good, convex_measure_prop_lem_1812.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      coreArithmeticDef_826 K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg matrix_linear_eq_lem_10600 (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (norm_iff_lem_18 int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem core_arithmetic_eq_lem_5812 : IsMatrixSumExistsPred24 := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : AbelianHeightsNs130 (b + n) ν (abelianHeightsDef_378 (b + n) ν (artinGaloisDef_182 e C (b + n))) :=
    abelian_heights_prop_lem_706 (core_arithmetic_eq_lem_20786 h) (core_arithmetic_dvd_lem_66 e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    core_arithmetic_exists_of_sum_lem_6 table δ₀ int (core_arithmetic_eq_lem_18584 s).core_arithmetic_eq_lem_15152 (core_arithmetic_eq_lem_24492 s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (core_arithmetic_lt_lem_824 _ _) rfl rfl rfl
      rfl
  simp only [coreArithmeticDef_612, coreArithmeticDef_820, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.schemes_curves_prop_lem_950 a).mvpoly_poly_ideal_eq_lem.trans (i.mvpoly_poly_ideal_eq_lem.trans (b.schemes_curves_prop_lem_950 p').mvpoly_poly_ideal_eq_lem)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.schemes_curves_prop_lem_350 i)

end CoreArithmeticNs2522.CoreArithmeticNs1526
