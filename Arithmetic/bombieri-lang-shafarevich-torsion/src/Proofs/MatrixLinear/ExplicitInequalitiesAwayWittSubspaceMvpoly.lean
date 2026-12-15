module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 MatrixLinearNs8
open scoped Nat

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem core_arithmetic_le_lem_6308 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : ConvexMeasurePermNs g A) : ConvexMeasurePermNs g' A :=
  ⟨hA.1.trans h, fun m i => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hA.2 m i)⟩

theorem MatrixLinearAwayNs.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : MatrixLinearAwayNs w g ta tb D)
    (h : g ≤ g') : MatrixLinearAwayNs w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨core_arithmetic_le_lem_6308 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.coeff_le_lem_120 k).1, (hD.coeff_le_lem_120 k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.prop_fld_340 l).1, (hD.prop_fld_340 l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem matrix_linear_prop_lem_1630 {E : ArtinGaloisNs758} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.ConvexMeasureNs1988 s y) (hw : E.ConvexMeasureNs1988 s w) : E.ConvexMeasureNs1988 (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def mvpolyPolyDef_548 (N : ℕ) (i : ι) : mvpolyPolyIdealDef_44 N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem matrix_linear_eq_of_mvpoly_poly_lem_222 (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (mvpolyPolyDef_548 w N) P : mvpolyPolyIdealDef_44 N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (mvpolyPolyDef_548 w N) (mvpolyPolyIdealDef_44 N w).subtype.toIntAlgHom) P

theorem matrix_linear_prop_lem_280 (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : mvpolyPolyIdealDef_44 N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem mvpoly_poly_exists_lem_148 (hN : N ≠ 0) : IsMvpolyPolyExistsPred274 N (mvpolyPolyDef_548 w N) := by
  have key : ∀ b ∈ mvpolyPolyIdealDef_44 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [matrix_linear_eq_of_mvpoly_poly_lem_222, ← hP]; simp)⟩

end Away

theorem matrix_linear_le_lem_420 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.core_arithmetic_le_lem_36 g).trans_le (hG.1 h)
  exact hG.tensor_liouville_le_lem_8 (two_mul g ▸ hG.log_le_lem_14 h h) h₁

theorem matrix_linear_prop_lem_486 (det_exists_lem_30 : IsMvpolyPolyMatrixExistsPred84) (hrel : IsMvpolyPolyIdealExistsPred168)
    (hcomp : IsMvpolyPolyMatrixEqZeroPred4) (hgen : IsMvpolyPolySubmoduleIffPred4) (h_eq_hyp_126 : MvpolyPolyMatrixStruct26)
    {G G' : ℕ → ℕ} (h_step_hyp_46212 : CoreArithmeticNs78 1 G G') (h_step_hyp_24396 : IsMvpolyPolyIdealExistsPred10 G) (hR : CoreArithmeticNs58 G) :
    IsMatrixLinearNeZeroPred44 G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := h_step_hyp_46212.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.core_arithmetic_le_lem_2330 (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.core_arithmetic_le_lem_1724 (x := x) (hy.2.1.trans (hG.core_arithmetic_le_lem_262 _ _))
      (hG.core_arithmetic_le_lem_2330 (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.core_arithmetic_le_lem_2330 (by omega) le_rfl).trans (h_step_hyp_46212.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : mvpolyPolyIdealDef_44 N w) := fun h =>
    matrix_linear_prop_lem_280 w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.core_arithmetic_le_lem_2330 (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have h_le_hyp_1094 := matrix_linear_prop_lem_280 w hN dvd_rfl
  have hB := mvpoly_poly_exists_lem_148 w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, h_step_hyp_17624⟩ := hR E (s + s) _ _ (matrix_linear_prop_lem_1630 hy hw)
  obtain ⟨h, hh, h_exists_hyp_74⟩ := hR E s _ w hw
  have prop_fld_466 : 𝔞 = Ideal.span (Set.range fun j => specialise c (mvpolyPolyDef_548 w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (mvpolyPolyDef_548 w N) y f hB h_le_hyp_1094
      (hunit ((hle hs₂ (by omega)).trans (hG.core_arithmetic_le_lem_36 _).le)) (fun j => (hf j).1) h_step_hyp_17624
  obtain ⟨n, prod_eq_of_matrix_sum_lem, D, hD, h_step_hyp_11368⟩ := hgen c ι _ (mvpolyPolyDef_548 w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v core_arithmetic_eq_lem_15176 d l _ => by
      unfold mvpolyPolyMvpolyDef_268
      split_ifs
      exacts [hhom _ (core_arithmetic_eq_lem_15176 l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.log_le_lem_14 (hs₂.trans' (hG.core_arithmetic_le_lem_36 (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, prop_fld_466,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, h_step_hyp_57022, hdiff, hex, hP⟩ := h_eq_hyp_126 c (mvpolyPolyIdealDef_44 N w) (Fintype.card c)
    (fun j _ _ ta tb D => MatrixLinearAwayNs (mvpolyPolyDef_548 w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := det_exists_lem_30 G h_step_hyp_24396 c ι _ _ N (G s)! (x j) a b (mvpolyPolyDef_548 w N) h A
        hB h_le_hyp_1094 (hunit ((hle hs₁ (by omega)).trans (hG.core_arithmetic_le_lem_36 _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [matrix_linear_eq_of_mvpoly_poly_lem_222]; exact (hh i).1),
          witt_subspace_prop_of_mvpoly_poly_lem_190 (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => h_exists_hyp_74 F (by
          rw [RingHom.mem_ker, ← matrix_linear_eq_of_mvpoly_poly_lem_222 w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, prod_eq_of_matrix_sum_lem, D', hD', h_step_hyp_62744⟩ := hgen c ι _ (mvpolyPolyDef_548 w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (specialise c (mvpolyPolyDef_548 w N))).mulVecLin) A'
        (fun l => ⟨(hD.prop_fld_340 l).1,
          (hD.prop_fld_340 l).2.trans (Int.ofNat_le.mpr (hG.core_arithmetic_le_lem_36 _).le)⟩)
        (fun v core_arithmetic_eq_lem_15176 d => hcomp c _ _ _ ta tb _ hD.homogeneous v core_arithmetic_eq_lem_15176 d) hA' hiff
      exact ⟨n, prod_eq_of_matrix_sum_lem, D', hD'.mono (matrix_linear_le_lem_420 hG (hG.abelian_heights_le_lem_2 le_rfl)), h_step_hyp_62744⟩)
    1 n _ prod_eq_of_matrix_sum_lem D (hD.mono (matrix_linear_le_lem_420 hG le_rfl))
  refine ideal_eq_lem_378 _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, h_step_hyp_57022, fun v => ?_⟩
    (fun j hj => linear_recurrence_prop_lem_38 (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).coeff_le_lem_120 l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.core_arithmetic_le_lem_36 _).trans_le ((hG.core_arithmetic_le_lem_2330 (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (h_step_hyp_11368 _).mpr ⟨_, rfl⟩ _ trivial
  · intro core_arithmetic_eq_lem_15176
    obtain ⟨z, hz⟩ := (h_step_hyp_11368 (v ∘ Fin.cast h₀.symm)).mp fun k _ => core_arithmetic_eq_lem_15176 _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end Arithmetic2.AbelianHeights.ExplicitInequalities
