import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace CombinatoricsGraphNs622

open Arithmetic2.V.SchemeSetting

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem combinatorics_graph_prop_lem_826 {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm L K p m}
    (hω : IsRegularOn L p m S ω) : IsRegularOn L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem core_arithmetic_eq_of_zmod_lem_86 (m p : ℕ) (a f : K) (τ : Fin p → K) :
    poly_eq_lem_2 m (a • wedgeD L p τ) f = power_2 L m τ (f * a ^ m) := by
  simp only [poly_eq_lem_2, power_2]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => wedgeD L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem witt_subspace_eq_lem_342 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) :
    (X.artin_galois_eq_lem_7100 b : Set K) ⊆ X.localRing b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem combinatorics_graph_subset_of_ideal_prime_lem (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.localRing b q' ⊆ X.localRing b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem combinatorics_graph_mem_of_prime_lem_14 {n : ℕ} (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b))
    (z : Fin n → K) (hz : submodule_abs_le_of_matrix_lem (X.localRing b q) z = polynomial_rings_eq_lem_76 X b q) (i : Fin n) :
    z i ∈ X.localRing b q := by
  have hmem : z i ∈ submodule_abs_le_of_matrix_lem (X.localRing b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact witt_subspace_eq_lem_342 X b q (one_mem _)
      · exact witt_subspace_eq_lem_342 X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem combinatorics_graph_prop_lem_1246 {p m : ℕ} (X : ArtinGaloisNs80 L K) (O : ValuationSubring K)
    {ω : PluriForm L K p m} (hω : IsRegularOn L p m (O : Set K) ω) :
    (PolynomialRingsNs1372.empty X).LinearRecurrenceNs O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with h_step_hyp_39472
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [h_step_hyp_39472]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, wedgeD L p (z' a e) = wedgeD L p (z a e) := by
    intro a e
    simp only [wedgeD]
    congr 1
    funext i
    simp only [h_step_hyp_39472]
    split_ifs
    · rfl
    · simp
  have coeff_ne_zero_of_val_lem : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (coeff_ne_zero_of_val_lem a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem combinatorics_graph_prop_of_prime_lem_20 {n p m : ℕ} (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (z : Fin n → K)
    (ι : Fin (PolynomialRingsNs1372.empty X).count → Option (Fin n))
    (ω : PluriForm L K p m) (matrix_det_le_of_cont_lem : PolynomialRingsNs1616 (PolynomialRingsNs1372.empty X) b q z ι)
    (ht : IsArtinGaloisPropPred32 (PolynomialRingsNs1372.empty X) (X.localRing b q) z ι ω) :
    IsRegularOn L p m (X.localRing b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (PolynomialRingsNs1372.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => combinatorics_graph_mem_of_prime_lem_14 X b q z matrix_det_le_of_cont_lem.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end CombinatoricsGraphNs622

theorem CombinatoricsGraphNs622 : IsCoreArithmeticEqPred2624 := by
  intro h_step_hyp_23014 h_le_hyp_5486 h_eq_hyp_1094 h_step_hyp_55378 h_step_hyp_6276 h_eq_hyp_2486 hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have coeff_ne_zero_of_val_lem : Nonempty (Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := h_le_hyp_5486 L K coeff_ne_zero_of_val_lem
  rw [(h_step_hyp_6276 L K coeff_ne_zero_of_val_lem).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have diff_on_diff_exists_lem_8 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        IsSumProdExistsPred O (poly_eq_lem_2 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_eq_hyp_1094 L K X O hO
      exact (hLog L K p m O _).1 (CombinatoricsGraphNs622.combinatorics_graph_prop_lem_826 hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := h_eq_hyp_2486 L K p m ω f coeff_ne_zero_of_val_lem hind diff_on_diff_exists_lem_8
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [CombinatoricsGraphNs622.core_arithmetic_eq_of_zmod_lem_86] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_eq_hyp_1094 L K X O hO
      rw [← CombinatoricsGraphNs622.core_arithmetic_eq_of_zmod_lem_86]
      exact CombinatoricsGraphNs622.combinatorics_graph_prop_lem_826 hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have h_step_hyp_26934 : (PolynomialRingsNs1372.empty X).IsFinPlaceEqZeroPred m τ f :=
      ⟨hp, hind, fun i O hO => CombinatoricsGraphNs622.combinatorics_graph_prop_lem_1246 X O (hreg i O hO)⟩
    have htf := (h_step_hyp_55378 L K X (PolynomialRingsNs1372.empty X) n p m τ f (artin_galois_prop_lem_2262 h_step_hyp_23014 hn hX)).2 h_step_hyp_26934
    refine ⟨p, m, Arithmetic2.V.SchemeSetting.wedgeD L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, matrix_det_le_of_cont_lem, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact CombinatoricsGraphNs622.combinatorics_graph_prop_lem_826
      (CombinatoricsGraphNs622.combinatorics_graph_subset_of_ideal_prime_lem X b (q' := ⟨M, hM.isPrime⟩) hle)
      (CombinatoricsGraphNs622.combinatorics_graph_prop_of_prime_lem_20 X b _ z ι _ matrix_det_le_of_cont_lem ht)

end Arithmetic2.PolynomialRingsNs1682
