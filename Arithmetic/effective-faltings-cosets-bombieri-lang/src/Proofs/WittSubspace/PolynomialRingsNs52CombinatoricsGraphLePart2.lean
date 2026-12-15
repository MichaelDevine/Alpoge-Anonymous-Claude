module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.WittSubspaceTowerNs2TowerAbelianHeightsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.WittSubspaceNs48
  Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceTowerNs2
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem witt_subspace_le_lem_426 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have h_le_hyp_4398 : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have core_arithmetic_le_of_exp_norm_lem : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => combinatorics_graph_le_lem_1332 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul h_le_hyp_4398 hb
    _ ≤ G' b := hsq.trans (core_arithmetic_le_of_exp_norm_lem.trans (h.2 b))

theorem witt_subspace_eq_lem_2832 : WittSubspaceNs924 := by
  intro clear G G' hGG' wittWittDef_4 γ Φ B _ _ _ s 𝓜 I g tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80 n t hn
  obtain ⟨N, h_dvd_hyp_186, hN⟩ := wittWittDef_4 γ Φ B s 𝓜 I g tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨n * N * t, witt_subspace_le_lem_426 hGG' h_dvd_hyp_186, fun p _ c hc κ l E k Q R hR hF J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨ρ, hρ, h_step_hyp_50860⟩ := hN p (MatrixLinearNs370.AlgClosureLoc6 p) n (t + 1) c hn hc
  have hG := witt_subspace_mem_of_coeff_lem_24 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < primeDef_202 p a →
        ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_eq_hyp_4678, h_step_hyp_39530⟩ := witt_mem_of_coeff_lem (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_eq_hyp_4678, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittMvpolyPolyDef_54 p S s n t (c' g) =
      WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (WittSubspaceStruct114 p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittMvpolyPolyDef_54, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (MatrixLinearNs370.AlgClosureLoc6 p) S (WittSubspaceStruct114 p S s n t) _).symm
  have matrix_linear_exists_lem_288 := witt_subspace_eq_lem_3208 𝓜 (wittMvpolyPolyDef_54 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at matrix_linear_exists_lem_288
  have h_step_hyp_24152 : ∀ J' : CombinatoricsGraphNs4 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg_ne_lem p 1 J' →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittIdealDef p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [mvpoly_poly_ideal_eq_lem_140, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_50860 (WittSubspaceStruct114 p S s n t) (fun i => wittMvpolyPolyDef_54 p S s n t (T i))
    (wittIdealDef p S s n t) (wittMvpolyPolyDef_54 p S s n t Θ) (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) matrix_linear_exists_lem_288 h_step_hyp_24152
  have sumDef_264 := hF (WittSubspaceStruct114 p S s n t)
    ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) witt_fld v'
    (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b)) h_step_hyp_36812.1 h_step_hyp_36812.2.1 h_step_hyp_36812.2.2
  have hv'' : ∀ f, PolynomialRingsNs1582 n (v' f) (((fun f => wittMvpolyPolyDef_54 p S s n t (v f)) *
      wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t)) f) := hv'
  have hg0 : (κ.wittSubspaceDef_534 𝓜 l E v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0) *
        (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f))
          (wittIdealDef p S s n t)) 1).coeff 0 := by
    have e : (κ.wittSubspaceDef_534 𝓜 l E v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 =
        (κ.wittSubspaceDef_534 𝓜 l E ((fun f => wittMvpolyPolyDef_54 p S s n t (v f)) *
          wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t))
          (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))).coeff 0 := by
      rw [witt_coeff_eq_of_prime_lem_12, witt_coeff_eq_of_prime_lem_12, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, witt_subspace_eq_lem_3534, witt_subspace_eq_lem_492, WittVector.mul_coeff_zero, wittMvpolyPolyDef_54, WittVector.map_coeff]
  have h_step_hyp_6498 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _
      (κ.tower 𝓜 v' (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))) R =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f))
          (wittIdealDef p S s n t)) 1 i) R := by
    have h := combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : TowerConstants Φ s => n)
      (fun i => witt_eq_of_prime_lem_12 𝓜 κ n (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b))
        (fun g => WittSubspaceNs882.witt_coeff_iff_lem_8.2 (hv'' g)) i)
    rw [h, abelian_heights_le_lem_24, show κ.tower 𝓜 (fun f => wittMvpolyPolyDef_54 p S s n t (v f))
        (fun b => Units.map (wittMvpolyPolyDef_54 p S s n t) (u b)) =
        fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) from funext (witt_subspace_eq_lem_400 𝓜 κ _ v u)]
    rfl
  have h_step_hyp_57484 : wittDef_48 𝓜 t κ v u (wittSubspaceDef_522 p 𝓜 κ n l E ρ R) =
      (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f))
          (wittIdealDef p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => wittMvpolyPolyDef_54 p S s n t (κ.tower 𝓜 v u i) *
          κ.tower 𝓜 (wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f))
            (wittIdealDef p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom (wittSubspaceDef_610 p n ρ f)) =
        wittSubspaceDef_896 ρ (fun f => wittMvpolyPolyDef_54 p S s n t (v f)) (wittIdealDef p S s n t) :=
      funext fun f => witt_prop_lem_8 𝓜 κ v u ρ f
    have h_witt_eq_hyp_10 : (fun b => Units.map
        (WittVector.map (p := p) (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Φ => n) fun _ : TowerConstants Φ s => n)
            fun _ : Fin s => n) →* WittVector p (WittSubspaceStruct114 p S s n t))
        ((1 : Bool → (WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Φ => n)
          fun _ : TowerConstants Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : wittDef_48 𝓜 t κ v u ((κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1).coeff 0) =
        (WittVector.map (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.wittSubspaceDef_534 𝓜 l E (wittSubspaceDef_610 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [wittSubspaceDef_522, map_mul, map_pow, e1, ← witt_subspace_eq_lem_492, hw, h_witt_eq_hyp_10, witt_eq_lem_238]
    congr 1
    refine DFunLike.congr_fun
      (combinatorics_graph_eq_of_supp_zmod_lem_2 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : TowerConstants Φ s => n) fun i => ?_) R
    simp only [ArtinGaloisNs1088.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_prop_lem_10, ← witt_subspace_eq_lem_400 𝓜 κ
      (WittVector.map (wittDef_48 (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := n) 𝓜 t κ v u).toRingHom)
      (wittSubspaceDef_610 p n ρ) 1, hw, h_witt_eq_hyp_10]
  have hL : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ ((fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t) Q =
      Ideal.Quotient.mk _ (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q) := by
    have e : (fun i => wittMvpolyPolyDef_54 p S s n t (T i)) + wittIdealDef p S s n t =
        ArtinGaloisNs1088.map (Ideal.Quotient.mkₐ (MatrixLinearNs370.AlgClosureLoc6 p) (IsIdealAbsLePred p S s n t) :
          (CoreArithmeticNs16 S fun _ : Fin s => n) →+* WittSubspaceStruct114 p S s n t) (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) := by
      rw [ArtinGaloisNs1088.witt_eq_lem_4]
      congr 1
    rw [e, ← witt_eq_lem_238, Ideal.Quotient.mkₐ_eq_mk]
  have h_coeff_eq_hyp_4 : (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q).coeff J =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T (D p _ J Q) := by
    classical
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C T) (threeSiteGhzOrWittVar p _ S) Q (s := insert J (core_arithmetic_eq_of_prime_lem_4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [mvpoly_poly_eq_lem_1914, map_monomial, map_one, mvpoly_poly_eq_lem_2270, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have artin_galois_eq_lem_782 : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t)
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (wittDef_30 𝓜 n κ v u).toRingHom (wittSubspaceDef_522 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, sumDef_264, hg0, h_step_hyp_6498, map_mul, ideal_coeff_le_lem, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_step_hyp_57484]
    rfl
  have hcoeff : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ T (D p _ J Q) = (κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
        ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_ideal_lem_2 artin_galois_eq_lem_782 matrix_eq_zero_lem_168
    rw [h_coeff_eq_hyp_4, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (tensorLiouvilleDef_128 (WittVector p S) c' T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have deriv_coeff_nat_deg_le_lem_6 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, h_step_hyp_39530 S v u, combinatorics_graph_eq_lem_342, WittVector.mul_coeff_zero, deriv_coeff_nat_deg_le_lem_6]
  linear_combination (-((κ.wittSubspaceDef_534 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
      ((wittSubspaceDef_522 p 𝓜 κ n l E ρ R).coeff J))) * hab

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
