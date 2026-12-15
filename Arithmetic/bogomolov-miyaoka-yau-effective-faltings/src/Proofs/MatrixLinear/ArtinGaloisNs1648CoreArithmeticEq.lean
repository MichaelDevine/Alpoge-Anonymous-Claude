import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
open Polynomial

variable {k : Type} [Field k] {d : ℕ}

def core_arithmetic_eq_lem_15176 (n : ℕ) : (Fin d → k[X]) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (homogenizeLM n).comp (LinearMap.proj a)

theorem mvpoly_poly_eq_lem_1668 (n : ℕ) (v : Fin d → k[X]) (a : Fin d) : core_arithmetic_eq_lem_15176 n v a = (v a).homogenize n := rfl

def IsPolyCoeffNatDegNeZeroPred (n : ℕ) : (Fin d → MvPolynomial (Fin 2) k) →ₗ[k] (Fin d → MvPolynomial (Fin 2) k) :=
  LinearMap.pi fun a => (MvPolynomial.homogeneousComponent n).comp (LinearMap.proj a)

theorem mvpoly_poly_eq_lem_2222 (n : ℕ) (v : Fin d → MvPolynomial (Fin 2) k) (a : Fin d) :
    IsPolyCoeffNatDegNeZeroPred n v a = MvPolynomial.homogeneousComponent n (v a) := rfl

def mvpolyPolyProdDef_8 : (Fin d → k[X]) →ₗ[k] (Fin d → k[X]) :=
  LinearMap.pi fun a => (LinearMap.mulLeft k (X : k[X])).comp (LinearMap.proj a)

theorem matrix_linear_eq_lem_12330 (v : Fin d → k[X]) : mvpolyPolyProdDef_8 v = (X : k[X]) • v := rfl

theorem mvpoly_poly_nat_deg_le_lem_6 (n : ℕ) (v : Fin d → k[X]) : IsPolyCoeffNatDegNeZeroPred n (core_arithmetic_eq_lem_15176 n v) = core_arithmetic_eq_lem_15176 n v :=
  funext fun _ => MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _)

theorem matrix_linear_eq_of_nat_deg_lem_26 {n : ℕ} {u v : Fin d → k[X]} (hu : ∀ a, (u a).natDegree ≤ n) (hv' : ∀ a, (v a).natDegree ≤ n)
    (e : core_arithmetic_eq_lem_15176 n u = core_arithmetic_eq_lem_15176 n v) : u = v := funext fun a => by
  have h := congrFun e a
  rw [mvpoly_poly_eq_lem_1668, mvpoly_poly_eq_lem_1668, ← sub_eq_zero, ← homogenize_sub,
    homogenize_eq_zero_iff (by simpa using natDegree_sub_le_of_le (hu a) (hv' a))] at h
  exact sub_eq_zero.1 h

theorem mvpoly_poly_eq_of_nat_deg_lem_8 (N m : ℕ) (u : Fin 2 →₀ ℕ) (r : k) (w : Fin d → k[X]) (hw : ∀ a, (w a).natDegree ≤ m) :
    IsPolyCoeffNatDegNeZeroPred N (MvPolynomial.monomial u r • core_arithmetic_eq_lem_15176 m w) =
      if N = u 0 + u 1 + m then r • core_arithmetic_eq_lem_15176 N ((X : k[X]) ^ u 0 • w) else 0 := by
  have e : ∀ a, MvPolynomial.monomial u r * (w a).homogenize m =
      MvPolynomial.C r * (((X : k[X]) ^ u 0 * w a).homogenize (u 0 + u 1 + m)) := fun a => by
    rw [homogenize_mul _ _ ((natDegree_X_pow_le _).trans (Nat.le_add_right _ (u 1))) (hw a),
      homogenize_X_pow (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    ring
  split_ifs with hN
  · funext a
    rw [mvpoly_poly_eq_lem_2222, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_1668, e, MvPolynomial.homogeneousComponent_C_mul, ← hN,
      MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_homogenize _), Pi.smul_apply, mvpoly_poly_eq_lem_1668,
      MvPolynomial.C_mul']
    rfl
  · funext a
    rw [mvpoly_poly_eq_lem_2222, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_1668, e, MvPolynomial.homogeneousComponent_C_mul,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_homogenize _),
      ite_eq_right_iff.2 (fun h => absurd h hN), mul_zero]
    rfl

variable {C : ℕ} (T : ℕ → Submodule k (Fin d → k[X]))

theorem prodDef_94 (mvpoly_poly_prod_exists_lem_6 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) {m : ℕ} {w : Fin d → k[X]} (hw : w ∈ T m) :
    ∀ i, (X : k[X]) ^ i • w ∈ T (m + i)
  | 0 => by simpa using hw
  | i + 1 => by rw [pow_succ', mul_smul, ← add_assoc]; exact mvpoly_poly_prod_exists_lem_6 _ _ (prodDef_94 mvpoly_poly_prod_exists_lem_6 hw i)

theorem IsMatrixLinearIffPred80 (deg : ∀ n, ∀ v ∈ T n, ∀ a, (v a).natDegree ≤ n + C) (mono : ∀ n, T n ≤ T (n + 1))
    (mvpoly_poly_prod_exists_lem_6 : ∀ n, ∀ v ∈ T n, (X : k[X]) • v ∈ T (n + 1)) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ v ∈ T (n + 1), ∃ a ∈ T n, ∃ b ∈ T n, v = a + (X : k[X]) • b := by
  classical
  have mono' : ∀ {m n}, m ≤ n → T m ≤ T n := fun h => monotone_nat_of_le_succ mono h
  set S : Set (Fin d → MvPolynomial (Fin 2) k) := ⋃ n, core_arithmetic_eq_lem_15176 (n + C) '' (T n) with hS
  obtain ⟨s, hs, h_mem_hyp_2074⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin 2) k) S))
  have hmem : ∀ z ∈ S, ∃ m, ∃ w ∈ T m, core_arithmetic_eq_lem_15176 (m + C) w = z := fun z hz => by
    obtain ⟨m, w, hw, e⟩ := Set.mem_iUnion.1 hz
    exact ⟨m, w, hw, e⟩
  let μ : (Fin d → MvPolynomial (Fin 2) k) → ℕ := fun z => if h : z ∈ S then (hmem z h).choose else 0
  refine ⟨s.sup μ, fun n hn v hv' => ?_⟩
  set U := T n ⊔ (T n).map (mvpolyPolyProdDef_8 (k := k) (d := d)) with hU
  set M := U.map (core_arithmetic_eq_lem_15176 (n + 1 + C)) with hM
  have integral_eq_lem_192 : ∀ m w, w ∈ T m → m ≤ n → ∀ i j, i + j + m = n + 1 → (X : k[X]) ^ i • w ∈ U := by
    intro m w hw hmn i j hij
    rcases i with _ | i
    · rw [pow_zero, one_smul]; exact Submodule.mem_sup_left (mono' (by omega) hw)
    · refine Submodule.mem_sup_right (Submodule.mem_map.2 ⟨(X : k[X]) ^ i • w, mono' (by omega) (prodDef_94 T mvpoly_poly_prod_exists_lem_6 hw i), ?_⟩)
      rw [matrix_linear_eq_lem_12330, pow_succ', mul_smul]
  have key : ∀ z ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _), ∀ c : MvPolynomial (Fin 2) k,
      IsPolyCoeffNatDegNeZeroPred (n + 1 + C) (c • z) ∈ M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have h_step_hyp_3496 : z ∈ S := hs hz
      obtain ⟨hw, e⟩ := (hmem z h_step_hyp_3496).choose_spec.choose_spec
      set m := (hmem z h_step_hyp_3496).choose
      have hm : m ≤ n := le_trans (by simpa [μ, h_step_hyp_3496] using Finset.le_sup (f := μ) hz) hn
      intro c
      induction c using MvPolynomial.induction_on' with
      | monomial u r =>
        rw [← e, mvpoly_poly_eq_of_nat_deg_lem_8 _ _ _ _ _ (deg m _ hw)]
        split_ifs with hN
        · exact M.smul_mem r (Submodule.mem_map_of_mem (integral_eq_lem_192 m _ hw hm (u 0) (u 1) (by omega)))
        · exact M.zero_mem
      | add p q hp hq => rw [add_smul, map_add]; exact M.add_mem hp hq
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact M.add_mem (hx c) (hy c)
    | smul c' x _ hx => intro c; rw [smul_smul]; exact hx _
  have h1 : core_arithmetic_eq_lem_15176 (n + 1 + C) v ∈ Submodule.span (MvPolynomial (Fin 2) k) (s : Set _) :=
    h_mem_hyp_2074 ▸ Submodule.subset_span (Set.mem_iUnion.2 ⟨n + 1, v, hv', rfl⟩)
  have h2 := key _ h1 1
  rw [one_smul, mvpoly_poly_nat_deg_le_lem_6] at h2
  obtain ⟨u, hu, e⟩ := Submodule.mem_map.1 h2
  have h_mem_hyp_2000 : ∀ u ∈ U, ∀ a, (u a).natDegree ≤ n + 1 + C := by
    intro u hu a
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
    rw [Pi.add_apply, matrix_linear_eq_lem_12330, Pi.smul_apply, smul_eq_mul]
    refine natDegree_add_le_of_degree_le (by have := deg n y hy a; omega) ?_
    refine (natDegree_mul_le).trans ?_
    have := deg n b hb a
    have := natDegree_X_le (R := k)
    omega
  obtain rfl := matrix_linear_eq_of_nat_deg_lem_26 (h_mem_hyp_2000 u hu) (fun a => by have := deg (n + 1) v hv' a; omega) e
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hz
  exact ⟨a, ha, b, hb, by rw [matrix_linear_eq_lem_12330]⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
