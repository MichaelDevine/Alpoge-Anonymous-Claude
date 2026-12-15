module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs946
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) d _

theorem polynomial_rings_le_lem_640 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem sum_eq_lem_64 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem sum_eq_lem_1842 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.SchemesCurvesNs168 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value_2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_eq_lem_64, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.tensor_liouville_eq_lem_180, PolynomialRingsNs1216.value_2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_poly_inj_le_lem_8 _, by simp⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1024 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
    (hD : PolynomialRingsNs1504 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.SchemesCurvesNs168 o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, AlgOfSize m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : AlgOfSize (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : ArtinGaloisNs758 := { K := K, τ := T, y := y, indep := hT.1 }
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {i j : ℕ} {x : K}, i ≤ j → AlgOfSize (G^[i] m) y x → AlgOfSize (G^[j] m) y x :=
    fun hij h => h.mono (combinatorics_graph_le_lem_1586 hG hij m)
  have core_arithmetic_exists_lem_630 : ∀ {i : ℕ} {x : K}, AlgOfSize (G (G^[i] m)) y x → AlgOfSize (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have h_step_hyp_53530 : r + 1 ≤ g := hD.2.2.2.1
  have h_finrank_hyp_70 : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have h_le_hyp_11988 : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (polynomial_rings_le_lem_640 hG m)
  have hθ : AlgOfSize g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, h_step_hyp_38966.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [h_step_hyp_47262, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := K) (K := K) hT
  have matrix_linear_eq_lem_5150 : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [sum_eq_lem_64, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [sum_eq_lem_64, Derivation.smul_apply, smul_eq_mul, hr]
  have h_step_hyp_42754 : ∀ t l, AlgOfSize (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine core_arithmetic_exists_lem_630 (h_step_hyp_12012 E (G m) (b t) (ξ l) ⟨(h_finrank_hyp_70.trans (h_le_hyp_11988 1)), (h_finrank_hyp_70.trans (h_le_hyp_11988 1)), fun s => ?_⟩
      ((hξ l).mono (h_le_hyp_11988 1)))
    change AlgOfSize (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (polynomial_rings_prop_lem_778 y).mono h2
    · exact (matrix_linear_le_lem_1434 y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.value_2 (a j) o ξ (b t)
  have hM : ∀ j t, AlgOfSize (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let h_step_hyp_12174 : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval h_step_hyp_12174 (q l) := fun l => by
      rw [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ (q l) h_step_hyp_12174 rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim h_step_hyp_12174 fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : Bounded2 (G^[2] m) P := by
      have h := Bounded2.core_arithmetic_prop_lem_8 Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (mvpoly_poly_inj_le_lem_8 _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have val_fld_2938 : G m ≤ G^[2] m := by simpa using combinatorics_graph_le_lem_1586 hG (by omega : 1 ≤ 2) m
      have := polynomial_rings_le_lem_640 hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, PolynomialRingsNs1216.value_2, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine core_arithmetic_exists_lem_630 ((h_step_hyp_56674 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, mvpoly_poly_eq_lem_34 _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (h_le_hyp_11988 2))
    · exact (hξ l).mono (h_le_hyp_11988 2)
    · exact h_step_hyp_42754 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have zmodDef_48 : ∀ (D : Derivation k K K) j, ω.value_2 (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => matrix_linear_eq_lem_5150 (D.restrictScalars ℚ) x
    calc ω.value_2 (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, PolynomialRingsNs1216.value_2, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := zmodDef_48 (Φ.D i') j
    rw [Φ.tensor_liouville_eq_lem_180, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := k) (K := K) (b t) fun f =>
      MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext core_arithmetic_eq_lem_15176
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := sum_eq_lem_1842 Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.value_2 (a j) o ξ v = ω.value_2 (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [sum_eq_lem_64, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [core_arithmetic_eq_lem_15176] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have h_le_hyp_7792 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have diff_det_eq_of_matrix_lem_6 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse h_le_hyp_7792
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv h_le_hyp_7792, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have h_card_le_hyp_74 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact h_finrank_hyp_70.trans (h_le_hyp_11988 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using combinatorics_graph_le_lem_1586 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      AlgOfSize (G^[4] m) y A.det := by
    intro A hA
    refine core_arithmetic_exists_lem_630 ((h_step_hyp_56674 E (G^[3] m) (Fin Φ.n)).2 A h_card_le_hyp_74 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (matrix_linear_le_lem_1434 y).mono (by omega)
    · exact (polynomial_rings_prop_lem_778 y).mono h3
  have h_step_hyp_60946 : ∀ t, AlgOfSize (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := core_arithmetic_exists_lem_630 (h_mem_hyp_2498 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact core_arithmetic_exists_lem_630 (h_mem_hyp_2498 E (G^[5] m) _ _ hinv (mvpoly_poly_ideal_exists_lem_42 (by omega) hu)).2.1
  refine mvpoly_poly_ideal_exists_lem_42 (by omega : 7 ≤ 10) (core_arithmetic_exists_lem_630 (h_step_hyp_12012 E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨h_finrank_hyp_70.trans (h_le_hyp_11988 6), h_finrank_hyp_70.trans (h_le_hyp_11988 6), fun s => h_step_hyp_60946 s⟩ ((hξ l).mono (h_le_hyp_11988 6))))

end PolynomialRingsNs946
end Corollaries.LogCotangent
