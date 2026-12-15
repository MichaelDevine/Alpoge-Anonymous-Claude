import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.ArtinGalois.ZHyp
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.MatrixLinear.MatrixLinearNs2352PolyDiscrCoeff
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.CoreArithmetic.CCoreArithmeticEq
import Proofs.ArtinGalois.SMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.CoreArithmeticNs3310

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM mvpolyPolyDef_1024)
open Classical

theorem artin_galois_prop_lem_1528 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B) (h_step_hyp_48220 : IsMvpolyPolyMatrixExistsPred168)
    (h_step_hyp_43826 : TensorLiouvilleNs66.ComplexAnalyticStruct14) (hK2 : CoreArithmeticNs234) (h_mvpoly_poly_eq_hyp_2 : PolynomialRingsNs1298) (val_fld_1100 : MatrixLinearNs2844) (n : ℕ) (ih : ∀ n' < n, MatrixLinearNs2520 n') :
    IsArtinGaloisEventuallyPred14 n := by
  intro K0 hK0 x r h_norm_lt_hyp_26 halg
  by_cases hrn : r < n
  · obtain ⟨x', T, CoreArithmeticNs782, a, PolynomialRingsNs1066, -, h_step_hyp_50708, hrk, hT, h_le_hyp_6126, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
      hK2 A B hA hU h_step_hyp_48220 n K0 hK0 x r hrn h_norm_lt_hyp_26 halg
    rw [← hrk]
    refine val_fld_1100 h_step_hyp_43826 n ih K0 hK0 x' r h_step_hyp_50708 T CoreArithmeticNs782 a PolynomialRingsNs1066 hT h_le_hyp_6126 ?_
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm
    obtain ⟨h_coeff_eq_hyp_48, g, z, h_step_hyp_44144, h_step_hyp_21172⟩ := hm
    exact ⟨h_coeff_eq_hyp_48, g, z, h_step_hyp_44144, h_step_hyp_21172, h_mvpoly_poly_eq_hyp_2 h_step_hyp_43826 n K0 hK0 T CoreArithmeticNs782 a (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) g z (x' m) h_coeff_eq_hyp_48 h_step_hyp_44144 h_step_hyp_21172⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem artin_galois_prop_lem_434 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B) (h_step_hyp_48220 : IsMvpolyPolyMatrixExistsPred168)
    (h_step_hyp_43826 : TensorLiouvilleNs66.ComplexAnalyticStruct14) (hK1 : CoreArithmeticNs124) (hK2 : CoreArithmeticNs234) (h_mvpoly_poly_eq_hyp_2 : PolynomialRingsNs1298) (val_fld_1100 : MatrixLinearNs2844) : ∀ n, MatrixLinearNs2520 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (artin_galois_prop_lem_1528 hA hU h_step_hyp_48220 h_step_hyp_43826 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 n ih)

theorem artin_galois_eq_lem_530 : IsArtinGaloisEqPred2094 := by
  intro h_step_hyp_43826 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 A B hA hU h_step_hyp_48220 n
  exact artin_galois_prop_lem_434 hA hU h_step_hyp_48220 h_step_hyp_43826 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 n

theorem artin_galois_eq_lem_7038 (z : ℂ) : IsPolynomialRingsExistsPred266 1 z z := by
  obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem mvpoly_poly_ideal_le_lem_18 {n : ℕ} (Y : Set (Fin n → ℂ)) : TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => artin_galois_eq_lem_7038 (x i)⟩⟩

theorem mvpoly_poly_le_lem_262 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q ≤ n := by
  unfold TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem inf_place_finrank_log_le_lem {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ TensorLiouvilleNs66.defect q ∧ TensorLiouvilleNs66.defect q ≤ n := by
  unfold TensorLiouvilleNs66.defect
  have h1 : sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 q) r} ≤ n := Nat.sInf_le (mvpoly_poly_ideal_le_lem_18 _)
  have h2 := mvpoly_poly_le_lem_262 q
  generalize sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 q) r} = s at h1 ⊢
  generalize TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q = d at h2 ⊢
  constructor <;> omega

theorem artin_galois_eq_lem_6918 : TensorLiouvilleNs66.Z.CoreArithmeticNs1448 := by
  intro IsConvexMeasureExistsPred82 n p hp
  choose Qs hQs hcov using fun e : ℤ => IsConvexMeasureExistsPred82 n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, h_step_hyp_51478⟩
  have hb := inf_place_finrank_log_le_lem q
  obtain ⟨q', h_le_hyp_12938, h_step_hyp_25678⟩ := hcov (TensorLiouvilleNs66.defect q + 1) q hq hpq (by omega)
  have h_step_hyp_60016 : q' = q := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt : q' < q := lt_of_le_of_ne h_step_hyp_25678 coeff_ne_zero_of_val_lem
    have h1 := h_step_hyp_51478 q' (hQs _ q' h_le_hyp_12938).1 (hQs _ q' h_le_hyp_12938).2.1 hlt
    have h2 := (hQs _ q' h_le_hyp_12938).2.2
    omega
  rw [h_step_hyp_60016] at h_le_hyp_12938
  exact Set.mem_biUnion (x := TensorLiouvilleNs66.defect q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr h_le_hyp_12938)


theorem artin_galois_prop_lem_2556 {N M : ℕ} {x y w : ℂ} (h1 : IsPolynomialRingsExistsPred266 N x y) (h2 : IsPolynomialRingsExistsPred266 M y w) :
    ∃ K : ℕ, IsPolynomialRingsExistsPred266 K x w :=
  PolynomialRingsNs360.J.matrix_linear_eq_lem_7192 N M x y w h1 h2

theorem artin_galois_le_lem_3054 {N : ℕ} {x y : ℂ} (h : IsPolynomialRingsExistsPred266 N x y) (hx : IsCM x) : IsCM y :=
  (PolynomialRingsNs360.J.matrix_linear_eq_lem_7946 N x y h).1 hx

theorem artin_galois_mem_lem_1378 {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : IsPolynomialRingsExistsPred266 N x x) : IsCM x :=
  (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 x).2 ⟨N, hN, h⟩

theorem artin_galois_mem_lem_980 {x : ℂ} (hx : IsCM x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 x).1 hx
  exact PolynomialRingsNs360.C.core_arithmetic_eq_lem_9166 N hN x h

theorem artin_galois_prop_lem_2266 (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem card_iff_lem_52 (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem artin_galois_prop_of_card_lem_28 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    IsArtinGaloisEqPred1350 x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, IsCM (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, IsPolynomialRingsExistsPred266 N (x a) (x i) := by
  unfold IsArtinGaloisEqPred1350 TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_80 {n : ℕ} (h_step_hyp_47234 : IsMvpolyPolyIdealExistsPred184) (h_step_hyp_7448 : PolynomialRingsNs768) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : IsCardAbsMvpolyEqPred p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ mvpolyPolyDef_1024 p, PolynomialRingsNs360.MatrixLinearNs100 N y i k := by
  intro i hi k hk N core_arithmetic_eq_lem_7230
  obtain ⟨x, hxV, -, hxg⟩ := h_step_hyp_47234 n p hp _ (artin_galois_prop_lem_2266 ∅)
  have mvpoly_poly_submodule_exists_lem_6 := (h_step_hyp_7448 n p hp x hxV hxg).2
  have hrel := core_arithmetic_eq_lem_7230 x hxV
  have hle : IsArtinGaloisEqPred1350 x (T'.card - 1) := by
    rw [artin_galois_prop_of_card_lem_28]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have abs_eq_lem_1044 : IsCM (x i) := artin_galois_mem_lem_1378 (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (artin_galois_le_lem_3054 (haM x hxV) abs_eq_lem_1044)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := artin_galois_prop_lem_2556 hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 p) (T'.card - 1) := (mvpoly_poly_submodule_exists_lem_6 _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def wittSubspaceDef_24 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem artin_galois_eq_lem_2120 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    wittSubspaceDef_24 T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [wittSubspaceDef_24]

noncomputable def cardDef_102 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, IsPolynomialRingsExistsPred266 M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem card_le_lem_142 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (cardDef_102 T' u t).card ≤ 1 := by
  unfold cardDef_102
  split_ifs <;> simp

theorem artin_galois_prop_of_mvpoly_poly_lem_120 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsMvpolyPolyIdealExistsPred90 (mvpolyPolyDef_1024 p) T') {u : Fin n → ℂ} (hu : u ∈ mvpolyPolyDef_1024 p) {r : ℕ} (hr : IsArtinGaloisEqPred1350 u r) :
    IsArtinGaloisEqPred1350 (wittSubspaceDef_24 T' u) r := by
  rw [artin_galois_prop_of_card_lem_28] at hr ⊢
  obtain ⟨WittSubspaceNs282, hTm, mvpoly_poly_submodule_exists_lem_6⟩ := hr
  refine ⟨WittSubspaceNs282.biUnion (cardDef_102 T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ WittSubspaceNs282, (cardDef_102 T' u t).card ≤ ∑ _t ∈ WittSubspaceNs282, 1 :=
          Finset.sum_le_sum fun t _ => card_le_lem_142 T' u t
      _ = WittSubspaceNs282.card := by simp
  · rcases mvpoly_poly_submodule_exists_lem_6 (T'.equivFin.symm j) with abs_eq_lem_1044 | ⟨t, ht, N, hN⟩
    · exact Or.inl abs_eq_lem_1044
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold cardDef_102
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [artin_galois_eq_lem_2120]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, IsPolynomialRingsExistsPred266 M (u b) (u t)
        · obtain ⟨K, hK⟩ := artin_galois_prop_lem_2556 h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold cardDef_102
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [artin_galois_eq_lem_2120]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (artin_galois_le_lem_3054 hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem artin_galois_prop_lem_2398 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (CoreArithmeticNs2740 : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ CoreArithmeticNs2740) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic CoreArithmeticNs2740 y := by
  let i : S1 →+* CoreArithmeticNs2740 :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, h_step_hyp_38010⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at h_step_hyp_38010
  have hc : (algebraMap CoreArithmeticNs2740 ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact h_step_hyp_38010

theorem artin_galois_mem_of_mvpoly_poly_lem_44 {n : ℕ} (val_fld_1694 : MatrixLinearNs2380) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsMvpolyPolyIdealExistsPred90 (mvpolyPolyDef_1024 p) T') {u : Fin n → ℂ} (hu : u ∈ mvpolyPolyDef_1024 p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (wittSubspaceDef_24 T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (wittSubspaceDef_24 T' u)) with hE
  let MatrixLinearNs2122 : IntermediateField E ℂ := algebraicClosure E ℂ
  have h_step_hyp_30336 : ∀ z ∈ E, z ∈ MatrixLinearNs2122 := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ MatrixLinearNs2122 := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have h_mem_hyp_680 : ∀ y : ℂ, IsAlgebraic MatrixLinearNs2122 y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let h_step_hyp_53238 : IntermediateField PolynomialRingsNs360.AlgebraicNumbers ℂ :=
    { carrier := (MatrixLinearNs2122 : Set ℂ)
      mul_mem' := fun ha hb => MatrixLinearNs2122.mul_mem ha hb
      one_mem' := MatrixLinearNs2122.one_mem
      add_mem' := fun ha hb => MatrixLinearNs2122.add_mem ha hb
      zero_mem' := MatrixLinearNs2122.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => MatrixLinearNs2122.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, artin_galois_eq_lem_2120 T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (h_step_hyp_30336 _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (artin_galois_mem_lem_980 hc))
    · have h1 := val_fld_1694 M (u a) (u j) (haM u hu)
      have hua : u a ∈ MatrixLinearNs2122 := h_step_hyp_30336 _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, artin_galois_eq_lem_2120 T' u a ha⟩)
      have hle : IntermediateField.adjoin PolynomialRingsNs360.AlgebraicNumbers {u a} ≤ h_step_hyp_53238 :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact h_mem_hyp_680 _ (artin_galois_prop_lem_2398 _ MatrixLinearNs2122 (fun z hz => hle hz) h1)

theorem artin_galois_le_of_mvpoly_poly_lem_10 {n : ℕ} (h_step_hyp_11660 : TensorLiouvilleNs66.S.ArtinGaloisStruct204) (val_fld_1694 : MatrixLinearNs2380) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : IsMvpolyPolyIdealExistsPred90 (mvpolyPolyDef_1024 p) T') {u : Fin n → ℂ} (hu : u ∈ mvpolyPolyDef_1024 p)
    (K0 : IntermediateField ℚ ℂ) :
    TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range u) ≤ TensorLiouvilleNs66.artinGaloisDef_56 K0 (Set.range (wittSubspaceDef_24 T' u)) := by
  have h := h_step_hyp_11660 K0 ℂ (Set.range u) (Set.range (wittSubspaceDef_24 T' u)) (artin_galois_mem_of_mvpoly_poly_lem_44 val_fld_1694 hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem polynomial_rings_eq_of_mvpoly_poly_lem_368 {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (CoreArithmeticNs212 ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (CoreArithmeticNs212 ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : CoreArithmeticNs212 ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : CoreArithmeticNs212 ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : CoreArithmeticNs212 ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem artin_galois_le_of_card_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (h_lin_indep_not_hyp : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, h_mem_hyp_1720⟩ := Set.exists_subset_encard_eq hk
  have h_lin_indep_hyp_66 : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have h_lt_hyp_794 : J ⊆ Set.range v := hJI.trans hI.subset
  have h_finite_hyp_138 : J.Finite := Set.finite_of_encard_eq_coe h_mem_hyp_1720
  have h_ideal_ne_zero_hyp : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [h_mem_hyp_1720]; simp)
  obtain ⟨z0, h_step_hyp_21172⟩ := h_ideal_ne_zero_hyp
  obtain ⟨i0, -⟩ := h_lt_hyp_794 h_step_hyp_21172
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (h_lt_hyp_794 hz)
  let S : Finset ι := h_finite_hyp_138.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := h_finite_hyp_138.encard_eq_coe_toFinset_card
    rw [h_mem_hyp_1720] at h1
    exact_mod_cast h1.symm
  apply h_lin_indep_not_hyp S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset h_finite_hyp_138).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact h_lin_indep_hyp_66.comp φ hφ

theorem artin_galois_le_of_mvpoly_poly_lem_42 {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (h_lin_indep_not_hyp : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) ≤ d := by
  letI : Algebra K0 (CoreArithmeticNs212 ℂ) := (artinGaloisDef_494.comp (algebraMap K0 ℂ)).toAlgebra
  refine artin_galois_le_of_card_lem_2 (K := K0) (artinGaloisDef_308 x) d ?_
  intro S hS hind
  obtain ⟨F, hF, h_step_hyp_10432⟩ := h_lin_indep_not_hyp S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_368 (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => artinGaloisDef_308 x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : CoreArithmeticNs212 ℂ)) := rfl
  rw [h2, h1]
  simp only [h_step_hyp_10432]
  rfl

theorem artin_galois_exists_lem_576 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have h_eventually_hyp_128 : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra coeff_ne_zero_of_val_lem
    apply h_eventually_hyp_128 G coeff_ne_zero_of_val_lem
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have matrix_linear_mem_lem_1702 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt matrix_linear_mem_lem_1702 Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 at hS
  omega

theorem artin_galois_mem_of_mvpoly_poly_lem_18 {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ mvpolyPolyDef_1024 q) : y ∈ mvpolyPolyDef_1024 p := fun F hF => hy F (h hF)

theorem artin_galois_not_of_mvpoly_poly_lem {n : ℕ} (h_step_hyp_47234 : IsMvpolyPolyIdealExistsPred184) (h_step_hyp_7448 : PolynomialRingsNs768) (val_fld_1694 : MatrixLinearNs2380) (h_step_hyp_11660 : TensorLiouvilleNs66.S.ArtinGaloisStruct204) (h_step_hyp_44856 : ArtinGaloisStruct432)
    (hC : ∀ n : ℕ, MatrixLinearNs2520 n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : IsCardAbsMvpolyEqPred p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (h_diff_hyp_96 : ∀ m, TensorLiouvilleNs66.defect (q m) < TensorLiouvilleNs66.defect p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ mvpolyPolyDef_1024 (q m), PolynomialRingsNs360.MatrixLinearNs100 N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p + 1
    · obtain ⟨G, h1, h2⟩ := artin_galois_exists_lem_576 p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let LinearRecurrenceNs138 : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (LinearRecurrenceNs138 : Set ℂ)
  have h_step_hyp_3592 : Countable K0 := artin_galois_prop_lem_2266 LinearRecurrenceNs138
  have h_step_hyp_28216 : K0.FG := card_iff_lem_52 LinearRecurrenceNs138
  have hx := fun m => h_step_hyp_47234 n (q m) (hq m) K0 h_step_hyp_3592
  choose x hxV h_step_hyp_62142 hxg using hx
  have hxp : ∀ m, x m ∈ mvpolyPolyDef_1024 p := fun m => artin_galois_mem_of_mvpoly_poly_lem_18 (hpq m) (hxV m)
  have h_eq_hyp_2206 : ∀ m, sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (mvpoly_poly_ideal_le_lem_18 _))
  have hww : ∀ m, TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 (q m) < n + 1 := fun m => Nat.lt_succ_of_le (mvpoly_poly_le_lem_262 (q m))
  obtain ⟨⟨IsCoreArithmeticEqPred2272, IsFinrankHasSumSumExistsPred⟩, hrw⟩ := h_step_hyp_44856 (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (q m)) r}, h_eq_hyp_2206 m⟩, ⟨TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 (q m), hww m⟩))
  have h_eventually_hyp_8 : ∀ᶠ m in hyp, sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (q m)) r} = IsCoreArithmeticEqPred2272.val ∧
      TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 (q m) = IsFinrankHasSumSumExistsPred.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => wittSubspaceDef_24 T' (x m)
  have h_norm_lt_hyp_26 : IsArtinGaloisEventuallyPred24 K0 x' IsCoreArithmeticEqPred2272.val IsFinrankHasSumSumExistsPred.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [h_eventually_hyp_8] with m hm
      refine ⟨?_, ?_⟩
      · have coeff_ne_zero_of_val_lem : {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (q m)) r}.Nonempty := ⟨n, mvpoly_poly_ideal_le_lem_18 _⟩
        have h1 := Nat.sInf_mem coeff_ne_zero_of_val_lem
        rw [hm.1] at h1
        have h2 := ((h_step_hyp_7448 n (q m) (hq m) (x m) (hxV m) (hxg m)).2 IsCoreArithmeticEqPred2272.val).mp h1
        exact artin_galois_prop_of_mvpoly_poly_lem_120 hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (h_step_hyp_62142 m).trans (artin_galois_le_of_mvpoly_poly_lem_10 h_step_hyp_11660 val_fld_1694 hT'.1 (hxp m) K0)
    · intro N a b hab
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm absDef_164
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (h_step_hyp_7448 n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ absDef_164 y hy
      · intro hab'
        have h_step_hyp_15796 : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd h_step_hyp_15796 h
        · exact h
  have hC' := hC T'.card K0 h_step_hyp_28216 x' IsCoreArithmeticEqPred2272.val IsFinrankHasSumSumExistsPred.val h_norm_lt_hyp_26
  have hrk : artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x')) ≤ TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p := by
    refine artin_galois_le_of_mvpoly_poly_lem_42 x' (TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := h_eventually_hyp_8.exists
  have h1 := h_diff_hyp_96 m
  unfold TensorLiouvilleNs66.defect at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + IsFinrankHasSumSumExistsPred.val : ℕ) : ℕ∞) ≤ ((IsCoreArithmeticEqPred2272.val + TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + IsFinrankHasSumSumExistsPred.val ≤ IsCoreArithmeticEqPred2272.val + TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p := by exact_mod_cast h2
  omega

theorem mvpoly_poly_ideal_exists_lem_30 (h_step_hyp_47234 : IsMvpolyPolyIdealExistsPred184) (h_step_hyp_7448 : PolynomialRingsNs768) (val_fld_1694 : MatrixLinearNs2380) (h_step_hyp_11660 : TensorLiouvilleNs66.S.ArtinGaloisStruct204) (h_step_hyp_44856 : ArtinGaloisStruct432) : IsMvpolyPolyIdealExistsPred44 := by
  intro hC n p hp T' hT'
  refine ⟨artin_galois_mem_of_mvpoly_poly_lem_80 h_step_hyp_47234 h_step_hyp_7448 p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      TensorLiouvilleNs66.defect q < TensorLiouvilleNs66.defect p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ mvpolyPolyDef_1024 q, PolynomialRingsNs360.MatrixLinearNs100 N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq h_diff_hyp_96 => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, h_diff_hyp_96, fun i hi k hk N hN core_arithmetic_eq_lem_7230 => h'' ⟨i, hi, k, hk, N, hN, core_arithmetic_eq_lem_7230⟩⟩
  choose q hqp hpq h_diff_hyp_96 hno using hq
  exact artin_galois_not_of_mvpoly_poly_lem h_step_hyp_47234 h_step_hyp_7448 val_fld_1694 h_step_hyp_11660 h_step_hyp_44856 hC p T' hT' q hqp hpq h_diff_hyp_96 hno

noncomputable def mvpolyPolyPolyDef_2 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem mvpoly_poly_eq_lem_2482 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (mvpolyPolyPolyDef_2 Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold mvpolyPolyPolyDef_2
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_68 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ mvpolyPolyDef_1024 q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem artin_galois_nonempty_of_mvpoly_poly_lem_2 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (mvpolyPolyDef_1024 q).Nonempty := by
  by_contra coeff_ne_zero_of_val_lem
  rw [Set.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    polynomial_rings_mem_of_mvpoly_poly_lem_68 hq 1 (fun y hy => by rw [coeff_ne_zero_of_val_lem] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem abs_exists_of_mvpoly_poly_lem_14 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', IsCardAbsMvpolyEqPred p T' := by
  have coeff_ne_zero_of_val_lem : {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 p) r}.Nonempty := ⟨n, mvpoly_poly_ideal_le_lem_18 _⟩
  obtain ⟨T, hT, mvpoly_poly_submodule_exists_lem_6⟩ := Nat.sInf_mem coeff_ne_zero_of_val_lem
  exact ⟨T, mvpoly_poly_submodule_exists_lem_6, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, mvpoly_poly_submodule_exists_lem_6⟩)⟩

theorem mvpoly_poly_ideal_exists_lem_8 {n : ℕ} (h_step_hyp_37896 : IsMvpolyPolyIdealExistsPred166) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ TensorLiouvilleNs66.defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → TensorLiouvilleNs66.defect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : TensorLiouvilleNs66.defect p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := abs_exists_of_mvpoly_poly_lem_14 p
  obtain ⟨hno, X, hX⟩ := h_step_hyp_37896 n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ TensorLiouvilleNs66.defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → TensorLiouvilleNs66.defect q < e →
          (∀ y ∈ mvpolyPolyDef_1024 q, PolynomialRingsNs360.MatrixLinearNs100 a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, h_diff_on_diff_eventually_hyp⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {mvpolyPolyPolyDef_2 Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : mvpolyPolyPolyDef_2 Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, h_diff_on_diff_eventually_hyp⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← mvpoly_poly_eq_lem_2482]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have core_arithmetic_eq_of_matrix_lem_356 : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ TensorLiouvilleNs66.defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → TensorLiouvilleNs66.defect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have h_mem_hyp_982 : mvpolyPolyPolyDef_2 Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ h_mem_hyp_982))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using core_arithmetic_eq_of_matrix_lem_356
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, h_ideal_hyp_104⟩ := hq
      exact hf1 P.1 P.2 q h_ideal_hyp_104
    · intro q hq hpq h_diff_hyp_96 hrel
      have h_mem_hyp_3536 : mvpolyPolyPolyDef_2 Φ i k ∈ q := by
        refine polynomial_rings_mem_of_mvpoly_poly_lem_68 hq _ fun y hy => ?_
        rw [mvpoly_poly_eq_lem_2482, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact h_mem_hyp_3536)
      obtain ⟨P, h_step_hyp_5310, h_eq_hyp_1520⟩ := Ideal.exists_minimalPrimes_le hIq
      have h_mem_hyp_1020 : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr h_step_hyp_5310
      obtain ⟨q', h_submodule_mem_hyp_50, h_step_hyp_25678⟩ := hf2 P h_mem_hyp_1020 q hq h_eq_hyp_1520 h_diff_hyp_96
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, h_mem_hyp_1020⟩, Finset.mem_attach _ _, h_submodule_mem_hyp_50⟩, h_step_hyp_25678⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq h_diff_hyp_96
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le h_diff_hyp_96 hd)
    obtain ⟨sumDef_200, hy0⟩ := artin_galois_nonempty_of_mvpoly_poly_lem_2 hq
    have hN1 : 1 ≤ N := (hrel sumDef_200 hy0).matrix_linear_le_lem_14
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel sumDef_200 hy0).2⟩
    obtain ⟨q', h_step_hyp_50900, h_step_hyp_25678⟩ := hg2 _ hmem q hq hpq h_diff_hyp_96 hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, h_step_hyp_50900⟩, h_step_hyp_25678⟩

theorem mvpoly_poly_ideal_eq_lem_54 : TensorLiouvilleNs66.Z.ConvexMeasureNs388 := fun h_step_hyp_37896 _ p hp e => mvpoly_poly_ideal_exists_lem_8 h_step_hyp_37896 e p hp

noncomputable def IsMatrixLinearLePred76 {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem prime_mem_lem_28 {n : ℕ} (x : Fin n → ℂ) : (IsMatrixLinearLePred76 x).IsPrime := RingHom.ker_isPrime _

theorem artin_galois_eq_lem_6576 {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ mvpolyPolyDef_1024 (IsMatrixLinearLePred76 x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [IsMatrixLinearLePred76, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem matrix_linear_le_lem_1174 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ mvpolyPolyDef_1024 p) :
    p ≤ IsMatrixLinearLePred76 x := by
  intro F hF
  have h := hx F hF
  simpa [IsMatrixLinearLePred76, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem artin_galois_mem_of_mvpoly_poly_lem_70 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ IsMatrixLinearLePred76 x) : x ∈ mvpolyPolyDef_1024 q := by
  intro F hF
  have h' := h hF
  simpa [IsMatrixLinearLePred76, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem artin_galois_le_lem_354 {n : ℕ} {x : Fin n → ℂ} (abs_eq_lem_1044 : ∀ i, IsCM (x i)) :
    TensorLiouvilleNs66.defect (IsMatrixLinearLePred76 x) ≤ 0 := by
  have h0 : TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (IsMatrixLinearLePred76 x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, abs_eq_lem_1044 i, fun y hy => by rw [artin_galois_eq_lem_6576 hy]⟩⟩
  have hs : sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (mvpolyPolyDef_1024 (IsMatrixLinearLePred76 x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold TensorLiouvilleNs66.defect
  rw [hs]
  simp

theorem artin_galois_eq_lem_10490 : TensorLiouvilleNs66.Z.IsArtinGaloisEqPred1012 := by
  intro IsConvexMeasureExistsPred82 A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := IsConvexMeasureExistsPred82 A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx abs_eq_lem_1044
    obtain ⟨q', hq', hle⟩ := hcov (IsMatrixLinearLePred76 x) (prime_mem_lem_28 x) (matrix_linear_le_lem_1174 hx)
      (lt_of_le_of_lt (artin_galois_le_lem_354 abs_eq_lem_1044) one_pos)
    exact ⟨q', hq', artin_galois_mem_of_mvpoly_poly_lem_70 hle⟩

theorem artin_galois_eq_lem_10578 : TensorLiouvilleNs66.Z.IsArtinGaloisEqPred868 := by
  intro h_step_hyp_30 h_step_hyp_43826 h_eq_hyp_7050 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 h_step_hyp_37896 h_step_hyp_5546 A B hA hU
  exact h_step_hyp_5546 (h_step_hyp_37896 (artin_galois_prop_lem_434 hA hU (h_eq_hyp_7050 h_step_hyp_30) h_step_hyp_43826 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100))

theorem artin_galois_eq_lem_4632 : TensorLiouvilleNs66.Z.IsArtinGaloisEqPred694 := by
  intro h_step_hyp_30 h_step_hyp_43826 h_eq_hyp_7050 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 h_step_hyp_37896 h_step_hyp_5546 h_step_hyp_31912 A B hA hU
  exact h_step_hyp_31912 (h_step_hyp_5546 (h_step_hyp_37896 (artin_galois_prop_lem_434 hA hU (h_eq_hyp_7050 h_step_hyp_30) h_step_hyp_43826 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100)))

theorem artin_galois_eq_lem_3470 : TensorLiouvilleNs66.Z.IsArtinGaloisIffPred134 := by
  intro h_step_hyp_30 h_step_hyp_43826 h_eq_hyp_7050 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 h_step_hyp_37896 h_step_hyp_5546 h_step_hyp_18290
  exact h_step_hyp_18290 (artin_galois_eq_lem_10578 h_step_hyp_30 h_step_hyp_43826 h_eq_hyp_7050 hK1 hK2 h_mvpoly_poly_eq_hyp_2 val_fld_1100 h_step_hyp_37896 h_step_hyp_5546)

end TensorLiouvilleNs66.Z.CoreArithmeticNs3310
