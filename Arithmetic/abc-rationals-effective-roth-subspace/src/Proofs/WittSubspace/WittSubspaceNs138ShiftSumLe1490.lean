import Proofs.WittSubspace.WittSubspaceNs138ClassesWittSubspaceEq

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial PolynomialRingsNs1930.WittSubspaceNs48
  PolynomialRingsNs1930.WittSubspaceNs48.WittSubspaceMainNs2 PolynomialRingsNs1930.WittSubspaceNs48.WittSubspaceTowerNs
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open WittSubspaceClassesNs

private theorem sum_le_lem_1490 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_le_hyp_5482 y))
  have coreArithmeticDef_2274 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := core_arithmetic_le_of_exp_norm_lem _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]

private theorem abelian_heights_eventually_lem_14 (T : ArtinGaloisNs1088 p (Fin s) S) (N : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n) :
    ev (AlgClosureLoc6 p) _
        ((fun i => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (T i)) + WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) N) := by
  have e : (fun i => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (T i)) + WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p
      S s n t =
      ArtinGaloisNs1088.map (Ideal.Quotient.mkₐ (AlgClosureLoc6 p) (WittSubspaceNs48.WittSubspaceMainNs2.IsIdealAbsLePred p S s n t) :
        (CoreArithmeticNs16 S fun _ : Fin s => n) →+* WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)
            (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) := by
    rw [ArtinGaloisNs1088.witt_eq_lem_4]
    congr 1
  rw [e, ← witt_eq_lem_238, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_eq_lem_982 (T : ArtinGaloisNs1088 p (Fin s) S) (N : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => n)
    (J : CombinatoricsGraphNs4 fun _ : Fin s => n) :
    (ev (AlgClosureLoc6 p) _ (ArtinGaloisNs1088.map C T + threeSiteGhzOrWittVar p _ S) N).coeff J = ev (AlgClosureLoc6 p) _ T (D p _ J N) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C T) (threeSiteGhzOrWittVar p _ S) N (s := insert J (core_arithmetic_eq_of_prime_lem_4 p _ (AlgClosureLoc6 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [WittSubspaceNs48.WittSubspaceMainNs2.mvpoly_poly_eq_lem_1914, map_monomial, map_one, WittSubspaceNs48.WittSubspaceMainNs2.mvpoly_poly_eq_lem_2270,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [WittSubspaceNs48.WittSubspaceMainNs2.mvpoly_poly_eq_lem_1914, map_monomial, map_one, WittSubspaceNs48.WittSubspaceMainNs2.mvpoly_poly_eq_lem_2270,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem witt_subspace_eq_lem_3146 : IsWittSubspaceEqPred246 := by
  intro clear a G G' core_arithmetic_exists_lem_630 wittWittDef_4 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨tensorLiouvilleDef_128, hcomp, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hvalid
  obtain ⟨N, h_dvd_hyp_186, hN⟩ := wittWittDef_4 γ Φ Unit s 𝓜 I g tensorLiouvilleDef_128 hcomp supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨n * N * t, sum_le_lem_1490 core_arithmetic_exists_lem_630 h_dvd_hyp_186, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_step_hyp_50860⟩ := hN p (AlgClosureLoc6 p) n (t + 1) c hn hc
  have h_le_hyp_10960 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((N : ℝ) * deg_ne_lem p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_step_hyp_8996 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
      (Θ : WittVector p S)
      (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v → ∃ (witt_fld : WittVector p (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S
          s n t))
        (v' : ArtinGaloisNs1088 p Φ (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)),
        ArtinGaloisNs1010 𝓜 p c
            ((fun i => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (T i)) + WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef
                p S s n t) witt_fld v' ∧
        ∀ g, WittSubspaceNs940.IsCoeffWittLtPred n (v' g) (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g) *
          WittSubspaceNs48.WittSubspaceMainNs2.wittSubspaceDef_896 ρ
              (fun g => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v g))
                  (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) g) := by
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    have hc' : ∀ g, WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c
        g)) =
        WittVector.map (algebraMap (AlgClosureLoc6 p) (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (AlgClosureLoc6 p) S (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)
          _).symm
    have h_eq_hyp_1756 := WittSubspaceNs48.WittSubspaceMainNs2.witt_subspace_eq_lem_3208 𝓜 (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t) matrix_linear_exists_lem_288
    simp only [hc'] at h_eq_hyp_1756
    have h_step_hyp_24152 : ∀ J' : CombinatoricsGraphNs4 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg_ne_lem p 1 J' →
        ev (AlgClosureLoc6 p) _ (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [WittSubspaceNs48.WittSubspaceMainNs2.mvpoly_poly_ideal_eq_lem_140, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_step_hyp_50860 (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)
        (fun i => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (T i))
      (WittSubspaceNs48.WittSubspaceMainNs2.wittIdealDef p S s n t) (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t Θ)
          (fun f => WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t (v f)) h_eq_hyp_1756 h_step_hyp_24152
  refine ⟨fun J P => absDef_358 p s n ρ J P, fun J matrix_eq_zero_lem_168 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := witt_subspace_mem_of_supp_lem hn h_le_hyp_10960 J matrix_eq_zero_lem_168 hP
    refine supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_poly_hyp_88⟩ := hP f
    have hY := witt_subspace_mem_of_coeff_lem_4 (s := s) hn h_le_hyp_10960 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                WittSubspaceNs48.WittSubspaceTowerNs.primeDef_202 p a →
          ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨supp_iff_lem_50.2 fun b hb => ((supp_iff_lem_50.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_eq_hyp_4678, h_step_hyp_39530⟩ := witt_subspace_mem_of_coeff_lem_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_eq_hyp_4678, ?_⟩
    intro S _ _ T Θ v u matrix_linear_exists_lem_288
    obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_8996 S T Θ v matrix_linear_exists_lem_288
    have sumDef_264 := h_poly_hyp_88 (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t) _ witt_fld v'
      (fun j => Units.map (WittSubspaceNs48.WittSubspaceMainNs2.wittMvpolyPolyDef_54 p S s n t :
          WittVector p S →* WittVector p (WittSubspaceNs48.WittSubspaceMainNs2.WittSubspaceStruct114 p S s n t)) (u j)) h_step_hyp_36812
    rw [witt_subspace_eq_lem_1002 v hv', witt_subspace_eq_of_witt_lem_36 hn 𝒞 𝓜.inv b E v u hv' f R, mvpoly_poly_ideal_eq_lem_144,
      mvpoly_poly_ideal_eq_lem_144, ← WittSubspaceNs48.WittSubspaceMainNs2.ideal_coeff_le_lem, ← map_mul] at sumDef_264
    have hcoeff := WittSubspaceNs48.WittSubspaceMainNs2.coeff_eq_of_ideal_lem_2 sumDef_264 matrix_eq_zero_lem_168
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        witt_subspace_eq_lem_1072] at hcoeff
    have hh := (tensorLiouvilleDef_128 (WittVector p S) _ T Θ v (WittSubspaceNs48.WittSubspaceMainNs2.witt_subspace_eq_of_mvpoly_poly_lem_422 _ hc) matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1
        matrix_linear_exists_lem_288.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have deriv_coeff_nat_deg_le_lem_6 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (AlgClosureLoc6 p) _ v (wittSubspaceDef_866 p Φ n _) = _
    rw [hcoeff, mvpolyPolyDef_66, h_step_hyp_39530 S v u, witt_subspace_eq_lem_116, WittVector.mul_coeff_zero, deriv_coeff_nat_deg_le_lem_6]
    linear_combination (-((𝒞.wittSubspaceDef_800 b E v u f).coeff 0 ^ p ^ (n - 1) *
      wittSubspaceDef_1014 n v (𝒞.wittPrimeDef_16 𝓜.inv v u f)
          ((wittSubspaceDef_668 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro CoreArithmeticNs3504 P P' mvpoly_poly_tot_deg_le_lem_206 S _ _ T Θ v matrix_linear_exists_lem_288
    obtain ⟨witt_fld, v', h_step_hyp_36812, hv'⟩ := h_step_hyp_8996 S T Θ v matrix_linear_exists_lem_288
    have h := mvpoly_poly_tot_deg_le_lem_206 _ _ witt_fld v' h_step_hyp_36812
    rw [witt_subspace_eq_lem_1002 v hv', witt_subspace_eq_lem_1002 v hv', ← map_mul, abelian_heights_eventually_lem_14, mvpoly_poly_ideal_eq_lem_144] at h
    have hcoeff := WittSubspaceNs48.WittSubspaceMainNs2.coeff_eq_of_ideal_lem_2 h matrix_eq_zero_lem_168
    rw [coeff_eq_lem_982, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, witt_subspace_eq_lem_1072, witt_subspace_eq_lem_1072]
    rfl

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
