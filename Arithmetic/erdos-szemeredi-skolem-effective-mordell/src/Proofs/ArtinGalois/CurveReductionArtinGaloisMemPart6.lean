module
public import Proofs.ArtinGalois.CurveReductionSumExistsPrime
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart4
import all Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart4

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs Arithmetic2.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {ψ φ A : Type} [CommRing A] {t : CoreArithmeticNs2456 s ψ φ A} {c : CoreArithmeticNs2900 s ψ φ}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem CoreArithmeticNs2456.ArtinGaloisNs2492.artin_galois_mem_of_prime_lem_48 (h : t.ArtinGaloisNs2492 c) (hT : CoreArithmeticStruct80) (hs : s.CoreArithmeticNs3446 (G^[i] b))
    (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : CoreArithmeticStruct508 s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : ArtinGaloisNs1010 p A, ArtinGaloisNs1914 t.base x,
        IsWittSubspaceLtPred p (t.small c f) ^ p *
          IsWittSubspaceLtPred p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).artinGaloisDef_550 j j' m) ∈ wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, h_prod_le_hyp_10, hD⟩ := CoreArithmeticNs3828.ArtinGaloisNs2492.sum_exists_of_prime_lem_2 hG h.base h.classes IsPolyCoeffNatDegLePred6.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.coreArithmeticDef_362 * s.β.d ≤ G^[i + 4] b :=
    hG.tensor_liouville_le_lem_8 (hs.model.core_arithmetic_le_lem_2126 hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.tensor_liouville_le_lem_8 hr hr) (by omega)
    exact hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) h2
  have h_le_hyp_10974 : 4 * D ≤ G^[i + 6] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 3) (by norm_num)) h_prod_le_hyp_10
  have hk : s.σ.coreArithmeticDef_362 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.log_le_lem_14 hpd hsq
    have e2 := hG.log_le_lem_14 e1 (hG.combinatorics_graph_le_lem_30 (i := i + 3) (by norm_num : 3 ≤ 1000))
    have matrix_linear_eq_lem_9940 := hG.log_le_lem_14 e2 (hG.up h_le_hyp_10974 (by omega))
    exact hG.up (hG.combinatorics_graph_le_lem_26 matrix_linear_eq_lem_9940) (by omega)
  refine ⟨s.σ.coreArithmeticDef_362 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.coreArithmeticDef_362 * s.β.d < p := by omega
  have h_le_hyp_7962 : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : t.small c f ∈ t.core_arithmetic_le_lem_12 c (.inr f) := Set.mem_insert _ _
  have polynomial_rings_eq_lem_148 : t.classes.core_arithmetic_le_lem_12 c.toCoreArithmeticStruct222 t.base f ⊆ t.core_arithmetic_le_lem_12 c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres h_step_hyp_26934 using fun x => artin_galois_eq_lem_2046 (k := MatrixLinearNs370.AlgClosureLoc6 p)
    (ArtinGaloisNs1914.artin_galois_lt_lem_174 (C x) h.base)
  set sc : ArtinGaloisNs1010 p A → CoreArithmeticStruct444 s.σ.g → MatrixLinearNs370.AlgClosureLoc6 p := fun x => (t.classes.schemesCurvesDef_528 x.combinatoricsGraphDef_30).scale f
  have hinj : ∀ x : ArtinGaloisNs1010 p A, Function.Injective fun l => (x (t.base.value_2 l)).coeff 0 := fun x =>
    ((h.base.map x.combinatoricsGraphDef_30).core_arithmetic_prop_lem_1658 (C x).polynomial_rings_mem_of_has_deriv_deriv_lem).injective
  have h_eq_hyp_4880 : ∀ q ∈ c.val_fld_848 f,
      (fun x : ArtinGaloisNs1010 p A => WittSubspaceNs32.wittSubspaceDef_328 (fun l => (x (t.base.value_2 l)).coeff 0) q) ∈
        (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : ArtinGaloisNs1010 p A => WittSubspaceNs32.wittSubspaceDef_328 (fun l => (x (t.base.value_2 l)).coeff 0) q) =
        IsWittSubspaceLtPred p (t.base.artin_galois_eq_lem_56 q) := by
      funext x
      have e := CoreArithmeticNs1012.witt_subspace_eq_of_fin_place_lem_36 (h.base.map x.combinatoricsGraphDef_30).branch (c.ne_of_mem f q hq)
      rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_14606] at e
      exact e.symm
    rw [he]
    exact submodule_mem_lem_422 (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have combinatoricsGraphDef_132 : IsWittSubspaceLtPred p (t.small c f) ^ p ∈ (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c (.inr f))).level p := by
    have deriv_coeff_nat_deg_le_lem_6 := witt_subspace_eq_of_witt_abs_lem (submodule_mem_lem_422 (p := p) polynomial_rings_eq_of_mvpoly_poly_lem_560) p
    rw [mul_one] at deriv_coeff_nat_deg_le_lem_6
    exact deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_260 : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), WittSubspaceNs32.ComplexAnalyticNs64 (c.val_fld_848 f) T i' j' →
      ∃ G ∈ WittSubspaceNs32.submoduleDef_124 (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c (.inr f))) (D * (m + 2)), ∀ x : ArtinGaloisNs1010 p A,
        (C x).artinGaloisDef_1554 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯
              ((x (t.base.value_2 j')).coeff 0 - (x (t.base.value_2 i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) (C x).artinGaloisDef_54 -
                algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯ ((x (t.base.value_2 i')).coeff 0)) /
                algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯
                  ((x (t.base.value_2 j')).coeff 0 - (x (t.base.value_2 i')).coeff 0))
              (WittSubspaceNs32.mvpolyPolyCoeffDef_46 (WittSubspaceNs32.wittSubspaceDef_328 fun l => (x (t.base.value_2 l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) (C x).artinGaloisDef_54 -
                algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯ ((x (t.base.value_2 i')).coeff 0)) /
                algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯
                  ((x (t.base.value_2 j')).coeff 0 - (x (t.base.value_2 i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x)) := by
    intro T i' j' hc
    let v : CoreArithmeticStruct4 (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, h_step_hyp_59266⟩ := hD p f (.inr v) (c.prop_fld_2130 f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [sum_zmod_eq_lem] at hQ
    refine ⟨Q, artin_galois_mem_of_prime_lem_14 polynomial_rings_eq_lem_148 hQ, fun x => ?_⟩
    have hQx := h_step_hyp_59266 x (C x).polynomial_rings_mem_of_has_deriv_deriv_lem
    rw [prod_eq_lem_286] at hQx
    exact (C x).artin_galois_prop_lem_1416 h.base (sc x) hm v hQx rfl rfl
  have key := hT.val_fld_4042 p (MatrixLinearNs370.AlgClosureLoc6 p) (Fin s.β.r) (ArtinGaloisNs1010 p A) (wittSubspaceDef_150 p (t.core_arithmetic_le_lem_12 c (.inr f)))
    (fun l x => x (t.base.value_2 l)) (fun x => (MatrixLinearNs370.AlgClosureLoc6 p)⟮(C x).artinGaloisDef_54⟯)
    (fun x => AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) (C x).artinGaloisDef_54)
    (fun x => (C x).artinGaloisDef_1554 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (IsWittSubspaceLtPred p (t.small c f) ^ p) (c.val_fld_848 f) (D * (m + 2)) hinj hres h_eq_hyp_4880 combinatoricsGraphDef_132
    (fun i' j' hij => h.artin_galois_mem_of_prime_lem_58 hT p f hij) h_step_hyp_260 Finset.univ c.root (c.core_arithmetic_prop_of_prime_lem_8 f)
  have heq : IsWittSubspaceLtPred p (t.small c f) ^ p *
      IsWittSubspaceLtPred p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).artinGaloisDef_550 j₁ j₂ m) = fun x => (IsWittSubspaceLtPred p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.value_2 l)).coeff 0)
            ((C x).artinGaloisDef_1554 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (MatrixLinearNs370.AlgClosureLoc6 p) (C x).artinGaloisDef_54)
                (WittSubspaceNs32.coeffWittDef p (x (t.base.value_2 l)) - WittSubspaceNs32.coeffWittDef p (x (t.base.value_2 c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : IsWittSubspaceLtPred p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.combinatoricsGraphDef_30 _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).sum_eq_lem_1826 h.base hp (h_step_hyp_26934 x) _ hm c.root
  rw [heq]
  refine submodule_le_lem_70 subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have matrix_linear_eq_zero_lem_508 : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D matrix_linear_eq_zero_lem_508
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.coreArithmeticDef_362 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem CoreArithmeticNs2456.ArtinGaloisNs2492.artin_galois_exists_of_prime_lem_24 (h : t.ArtinGaloisNs2492 c) (hT : CoreArithmeticStruct80) (hs : s.CoreArithmeticNs3446 (G^[i] b))
    (hc : c.CoreArithmeticNs3446 (G^[i] b)) (IsPolyCoeffNatDegLePred6 : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : CoreArithmeticStruct508 s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : ArtinGaloisNs1010 p A, ArtinGaloisNs1914 t.base x, ∃ r ∈ wittSubmoduleWittDef_2 p (t.core_arithmetic_le_lem_12 c (.inr f)) (k * p),
        (fun x => (C x).artinGaloisDef_550 c.coreArithmeticDef_946 j m) = IsWittSubspaceLtPred p (t.sumDef_10 c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, h_finrank_le_hyp_82, hk₀⟩ := h.artin_galois_mem_of_prime_lem_48 hG hT hs IsPolyCoeffNatDegLePred6
  have h_le_hyp_5636 : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (core_arithmetic_le_lem_3288 hG hs.model.genus)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.log_le_lem_14 h_finrank_le_hyp_82 (hG.up h_le_hyp_5636 (by omega))
    have e2 := hG.log_le_lem_14 e1 (hG.up hc.matrixLinearDef_136 (by omega))
    exact hG.up (hG.log_le_lem_14 e2 (hG.combinatorics_graph_le_lem_30 (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have h_le_hyp_950 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.coreArithmeticDef_946 j m hm C
  rw [h.matrix_linear_prop_of_matrix_det_lem_18 f, h.prop_fld_1216 f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have h_ideal_mem_hyp_54 : t.base.abs_eq_lem_636 ^ e ∈ t.core_arithmetic_le_lem_12 c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨IsWittSubspaceLtPred p (t.base.abs_eq_lem_636 ^ e) ^ r' * (IsWittSubspaceLtPred p (t.small c f) ^ p *
    IsWittSubspaceLtPred p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.abs_eq_lem_636 ^ (c.A * e)) *
      fun x => (C x).artinGaloisDef_550 c.coreArithmeticDef_946 j m), ?_, ?_⟩
  · have h1 := witt_subspace_mem_lem_228 (witt_subspace_eq_of_witt_abs_lem (submodule_mem_lem_422 (p := p) h_ideal_mem_hyp_54) r') hS
    refine submodule_le_lem_70 subset_rfl ?_ h1
    have h_le_hyp_5428 : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : IsWittSubspaceLtPred p (t.small c f) * IsWittSubspaceLtPred p (t.coreArithmeticDef_1140 c f) = 1 := by
      rw [← map_mul, h.core_arithmetic_eq_lem_10934, map_one]
    have hq : IsWittSubspaceLtPred p t.base.q * IsWittSubspaceLtPred p t.base.abs_eq_lem_636 = 1 := by
      rw [← map_mul, h.base.prop_fld_1588, map_one]
    have matrix_linear_eq_lem_5150 : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [CoreArithmeticNs2456.sumDef_10, map_mul, map_pow, ← pow_mul, matrix_linear_eq_lem_5150]
    calc (fun x => (C x).artinGaloisDef_550 c.coreArithmeticDef_946 j m) =
        (IsWittSubspaceLtPred p (t.small c f) * IsWittSubspaceLtPred p (t.coreArithmeticDef_1140 c f)) ^ p *
          (IsWittSubspaceLtPred p t.base.q * IsWittSubspaceLtPred p t.base.abs_eq_lem_636) ^ (e * (p + r' + c.A)) *
            fun x => (C x).artinGaloisDef_550 c.coreArithmeticDef_946 j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end Arithmetic2.CurveReduction
