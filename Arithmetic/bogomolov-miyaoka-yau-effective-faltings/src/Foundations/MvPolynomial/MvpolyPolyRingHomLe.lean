module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq
public import Foundations.MvPolynomial.MvpolyPolyRingHomNe
public import Foundations.MvPolynomial.MvpolyPolyMatrixEq
public import Foundations.Finset.FinsetSumLe

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxNs5078

theorem poly_le_of_mvpoly_lem_18 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (aux_sym_5344 y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_finsupp_eq_zero_of_mvpoly_lem_2, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem mvpoly_poly_eq_of_alg_hom_lem {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : AuxNs2322 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    aux_sym_5344 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((aux_sym_5344 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have h_step_16070 : y ∉ {v | rk v < l} := by simp [hy]
  have h_step_30055 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((aux_sym_5344 y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (aux_sym_5344 y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h_step_30055, aux_sym_5429]
    · intro u
      by_cases huy : (u : σ) = y
      · have h_step_41015 : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, h_step_41015, mvpoly_poly_eq_lem_49, poly_eq_of_mvpoly_lem_21    h_step_16070 hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have h_step_11749 : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (aux_sym_6589 : rk v < rk (u : σ)) => (lt_trans aux_sym_6589 hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [mvpoly_poly_eq_lem_40 huy, poly_eq_of_mvpoly_lem_21 h_step_16070 h_step_11749]
  have := congrArg (fun f => f P') this
  simpa using this

end AuxNs5078

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : AuxNs5760 w N P) (h_step_17581 : AuxNs5760 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ AuxNs5760 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, AuxNs2322 rk τ → AuxNs3256 w s (τ P) → AuxNs3256 w s (τ Q) → AuxNs3256 w s' (τ R) := by
  classical
  have h_step_39093 : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        AuxNs5760 w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, AuxNs2322 rk τ → AuxNs3256 w s (τ P) → AuxNs3256 w s (τ Q) → AuxNs3256 w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply h_step_39093
    refine supported_mono ?_ hPl
    intro v aux_sym_6589
    simp only [Set.mem_ofPred_eq] at aux_sym_6589 ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (AuxNs5078.aux_sym_5344 y P).natDegree = 0
  · apply h_step_39093
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := AuxNs5078.poly_le_of_mvpoly_lem_18 u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := AuxNs5078.poly_le_of_mvpoly_lem_19 (y := y) hPN
  have h_step_2756 := AuxNs5078.poly_le_of_mvpoly_lem_19 (y := y) h_step_17581
  set F := AuxNs5078.aux_sym_5344 y P with hF
  set G := AuxNs5078.aux_sym_5344 y Q with hG
  have hsum := AuxNs5078.finset_sum_le_lem_107 (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (AuxNs5078.aux_sym_7699 (k := k) y P) (AuxNs5078.aux_sym_7699 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (AuxNs5078.aux_sym_7699 y).symm h1)
        (by simpa using map_dvd (AuxNs5078.aux_sym_7699 y).symm h2)
      simpa using hu.map (AuxNs5078.aux_sym_7699 y)
    have hP' : AuxNs5078.aux_sym_7699 (k := k) y P ≠ 0 :=
      fun h => hP ((AuxNs5078.aux_sym_7699 y).injective (h.trans (map_zero _).symm))
    have aux_sym_8036 := AuxNs5078.aux_lem_15880 hP' hrel
    have h_step_52087 : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (AuxNs5078.aux_sym_7699 y P) (AuxNs5078.aux_sym_7699 y Q)) := by
      rw [hF, hG, AuxNs5078.poly_eq_of_mvpoly_lem_3, AuxNs5078.poly_eq_of_mvpoly_lem_3, AuxNs5078.ne_of_mvpoly_lem, AuxNs5078.ne_of_mvpoly_lem,
        Polynomial.resultant_map_map]
      rfl
    rw [h_step_52087]
    intro h0
    apply aux_sym_8036
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact AuxNs5078.aux_lem_20832 (supported k {v | rk v < l}).toSubring
      (fun i => AuxNs5078.coeff_lt_of_mvpoly_lem_2 hrk hy hPl i) (fun i => AuxNs5078.coeff_lt_of_mvpoly_lem_2 hrk hy hQl i) _ _
  ·
    exact AuxNs5078.poly_of_mvpoly_coeff_lem_3 (fun i => (AuxNs5078.coeff_of_mvpoly_lem_16 hPN i).mono (Nat.sub_le _ _))
      (fun i => (AuxNs5078.coeff_of_mvpoly_lem_16 h_step_17581 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ h_step_27790 h_step_55097
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (AuxNs5078.aux_sym_5344 y (τ P)) (AuxNs5078.aux_sym_5344 y (τ Q)) F.natDegree G.natDegree := by
      rw [AuxNs5078.mvpoly_poly_eq_of_alg_hom_lem hrk hy hτ hPl, AuxNs5078.mvpoly_poly_eq_of_alg_hom_lem hrk hy hτ hQl, AuxNs5078.poly_eq_lem_131 _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact AuxNs5078.poly_finset_mem_of_mvpoly_lem_4 (fun i => AuxNs5078.coeff_of_mvpoly_lem_11 h_step_27790 i) (fun i => AuxNs5078.coeff_of_mvpoly_lem_11 h_step_55097 i) _ _

end aux_sym_6310
