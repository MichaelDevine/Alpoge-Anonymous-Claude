import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace MatrixLinearNs2474

def artinGaloisDef_576 {n : ℕ} (X : CoreArithmeticNs2252 n) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Unit g g' H H).1 h hb, he⟩

theorem artin_galois_prop_lem_1888 {n r : ℕ} (X : CoreArithmeticNs2252 n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.ConvexMeasureNs1988 s e) :
    X.ConvexMeasureNs1988 s' e :=
  ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

theorem matrix_linear_prop_lem_1156 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : CoreArithmeticNs2844 s τ) : CoreArithmeticNs2844 s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hg⟩

theorem polynomial_rings_le_lem_1326 {n : ℕ} (P : PolynomialRingsNs108 n) {s s' : ℕ} (h : s ≤ s') (hP : P.PolynomialRingsNs10 s) : P.PolynomialRingsNs10 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨matrix_linear_prop_lem_1156 h h1, artin_galois_prop_lem_1888 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := h4 C hC
  exact ⟨matrix_linear_prop_lem_1156 h c1, artin_galois_prop_lem_1888 _ h c2, artin_galois_prop_lem_3028 h matrix_linear_eq_lem_12938⟩

theorem mvpoly_poly_eq_lem_6 {n : ℕ} {X Y : CoreArithmeticNs2252 n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem submodule_mem_lem_324 {n N : ℕ} (X : CoreArithmeticNs2252 n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.CoreArithmeticNs524 O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.CoreArithmeticNs524 O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end MatrixLinearNs2474

theorem MatrixLinearNs2474 : IsPolynomialRingsEqPred1622 := by
  intro h_step_hyp_26678 hPow G G' hGG' h_eq_hyp_746 val_fld_5316 val_fld_6544 zmodZmodDef_176 s n P f hPs hf h_exists_hyp_20
  have hG : CoreArithmeticNs3170 G := hGG'.1
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -⟩ := h_eq_hyp_746
  have hf1 : P.CoreArithmeticNs3540 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using h_exists_hyp_20 i
  obtain ⟨N, e, h_eq_hyp_8116, h_mem_hyp_2074⟩ := val_fld_6544 s n P hPs
  have h_submodule_hyp_8 : f ∈ submodule_abs_le_of_matrix_lem e := h_mem_hyp_2074 f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have h_le_hyp_426 : s ≤ s1 := by
    have := hG.core_arithmetic_le_lem_262 2 s
    simpa [hs1] using this
  have h_le_hyp_4796 : G s ≤ s1 := by rw [hs1]; exact (hG.core_arithmetic_le_lem_36 (G s)).le
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, -, hHp⟩ := val_fld_5316 s1 n (hns.trans h_le_hyp_426)
  have h_le_hyp_6374 : ∀ C ∈ P.log, AlgOfSize s1 C.Y.τ 1 ∧ ∀ j, AlgOfSize s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : AlgOfSize s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have mvpoly_poly_coeff_eq_lem_106 := ((h_step_hyp_26678 n C.Y).1 P.B C.ι C.map).2.2.1
    have h_dvd_hyp_70 : ∀ j, AlgOfSize (G s) C.Y.τ (C.ι (e j)) := fun j => (mvpoly_poly_coeff_eq_lem_106 (G s) (e j)).mpr (h_eq_hyp_8116.2 j)
    have ha' : AlgOfSize (G s) C.Y.τ C.a := MatrixLinearNs2474.artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (h_mem_hyp_2498 (MatrixLinearNs2474.artinGaloisDef_576 C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := MatrixLinearNs2474.artin_galois_prop_lem_3028 h_le_hyp_4796 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (h_mem_hyp_2498 (MatrixLinearNs2474.artinGaloisDef_576 C.Y) (G s) C.a (C.ι (e j)) ha' (h_dvd_hyp_70 j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have h_le_hyp_10234 : Δ ≠ 0 := hΔ ▸ MatrixLinearNs2474.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 P.B.basis.1 h_ne_zero_hyp_280
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have h_norm_mem_hyp_2 : ∀ b ∈ submodule_abs_le_of_matrix_lem e, ∀ C ∈ P.log, ∀ O, SchemesCurvesSchemeNs O C.t →
      C.Y.CoreArithmeticNs524 O (G s1) (C.ι Δ) ∧ C.Y.CoreArithmeticNs524 O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have h_step_hyp_3332 : C.ι Δ = aeval C.Y.τ H := hΔ ▸ MatrixLinearNs2474.mvpoly_poly_eq_lem_6 C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (h_le_hyp_6374 C hC).1
      simpa [h_step_hyp_3332] using this
    · have hz : ∀ j, C.Y.CoreArithmeticNs524 O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((h_le_hyp_6374 C hC).2 j)
      have matrixLinearDef_1242 : ∀ x ∈ submodule_abs_le_of_matrix_lem e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := MatrixLinearNs2474.submodule_mem_lem_324 C.Y O hO.1 (G s1) _ hz _ (matrixLinearDef_1242 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, h_step_hyp_3332]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, det_eq_lem_132⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, h_eq_hyp_8328, polynomial_rings_eq_lem_496, h_step_hyp_18548, h_step_hyp_51064⟩ :=
    zmodZmodDef_176 s2 n L N P e (MatrixLinearNs2474.polynomial_rings_le_lem_1326 P (by have := (hG.core_arithmetic_le_lem_36 s).le; omega) hPs)
      (MatrixLinearNs2474.artin_galois_prop_lem_1888 _ (by omega) h_eq_hyp_8116) (by omega) f h_submodule_hyp_8 hf h_exists_hyp_20
  have hres : P.CoreArithmeticNs3540 L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ h_step_hyp_51064) (h_norm_mem_hyp_2 b h_eq_hyp_8328)
    rw [hL]
    exact this
  obtain ⟨witt_subspace_eq_lem_2272, h_le_hyp_13608⟩ : ∃ witt_subspace_eq_lem_2272, witt_subspace_eq_lem_2272 = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : AlgOfSize (G witt_subspace_eq_lem_2272) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : AlgOfSize s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, AlgOfSize (G s) P.B.τ (P.B.τ l) :=
      (h_mem_hyp_2498 (MatrixLinearNs2474.artinGaloisDef_576 P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have h_le_hyp_14746 : G s ≤ s2 := by omega
    have h_le_hyp_3316 : G s2 ≤ witt_subspace_eq_lem_2272 := by omega
    have h_le_hyp_11916 : s2 ≤ G s2 := (hG.core_arithmetic_le_lem_36 s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, AlgOfSize witt_subspace_eq_lem_2272 (MatrixLinearNs2474.artinGaloisDef_576 P.B).y (w l) := by
      intro l
      cases l with
      | none => exact MatrixLinearNs2474.artin_galois_prop_lem_3028 h_le_hyp_3316 h_step_hyp_18548
      | some i => exact MatrixLinearNs2474.artin_galois_prop_lem_3028 (by omega) (hτ i)
    have hquot : QuotOfSize witt_subspace_eq_lem_2272 w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have h_step_hyp_27468 := combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := h_step_hyp_27468.2.2.2.2.2.2.2.1 (h_step_hyp_27468.2.2.1 none) L
        have h2 := (combinatorics_graph_eq_lem_6106 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 some
        have h3 := (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Fin n) (L * 1 + G s1) witt_subspace_eq_lem_2272 _ 0).1 (by omega) h3
      · have := (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Fin n) witt_subspace_eq_lem_2272 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (h_step_hyp_56674 (MatrixLinearNs2474.artinGaloisDef_576 P.B) witt_subspace_eq_lem_2272 (Option (Fin n))).1 w _ hw hquot
  have val_fld_2938 : G s ≤ G^[1] s := by simp
  have h_ne_zero_hyp_1010 : s1 ≤ G^[2] s := hs1 ▸ hG.abelian_heights_le_lem_2 val_fld_2938
  have h_le_hyp_3024 : G s1 ≤ G^[3] s := hG.abelian_heights_le_lem_2 h_ne_zero_hyp_1010
  have hn3 : n ≤ G^[3] s := hns.trans (hG.core_arithmetic_le_lem_262 3 s)
  have prop_fld_212 : P.m ≤ G^[3] s := hms.trans (hG.core_arithmetic_le_lem_262 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.tensor_liouville_le_lem_8 h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.tensor_liouville_le_lem_8 h4 (hG.up prop_fld_212 (by norm_num))
  have core_arithmetic_eq_lem_23628 : G s1 + 2 * n * P.m ≤ G^[6] s := hG.log_le_lem_14 (hG.up h_le_hyp_3024 (by norm_num)) h5
  have matrix_linear_le_lem_796 : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have val_fld_3896 : L ≤ G^[7] s := hL ▸ hG.log_le_lem_14 core_arithmetic_eq_lem_23628 matrix_linear_le_lem_796
  have h_step_hyp_5602 : s2 ≤ G^[8] s := det_eq_lem_132 ▸ hG.log_le_lem_14 val_fld_3896 (hG.up val_fld_2938 (by norm_num))
  have h_le_hyp_486 : G s2 ≤ G^[9] s := hG.abelian_heights_le_lem_2 h_step_hyp_5602
  have h_step_hyp_48100 : G s2 + L ≤ G^[10] s := hG.log_le_lem_14 h_le_hyp_486 (hG.up val_fld_3896 (by norm_num))
  have h_le_hyp_8206 : witt_subspace_eq_lem_2272 ≤ G^[11] s := h_le_hyp_13608 ▸ hG.log_le_lem_14 h_step_hyp_48100 (hG.up h_le_hyp_3024 (by norm_num))
  have h_le_hyp_10044 : G witt_subspace_eq_lem_2272 ≤ G' s := hGG'.le (hG.abelian_heights_le_lem_2 h_le_hyp_8206) (by norm_num)
  have h_eq_hyp_4060 : L ≤ G' s := hGG'.le val_fld_3896 (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, h_eq_hyp_4060, mul_ne_zero (pow_ne_zero _ polynomial_rings_eq_lem_496) h_le_hyp_10234,
    MatrixLinearNs2474.artin_galois_prop_lem_3028 h_le_hyp_10044 hsize, hres⟩

end Arithmetic2.MilnorWood.Cone
