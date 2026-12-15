import Proofs.ArtinGalois.ArtinGaloisNs842ArtinGalois1108
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs842
open MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs Matrix Topology
open scoped ENNReal
noncomputable section

theorem MatrixLinearStruct10 {Q ι : Type} [Field Q] [Finite ι] (I : Ideal (MvPolynomial ι Q)) (e : ℕ) : ∃ (N : ℕ) (m : Fin N → MvPolynomial ι Q),
    (∀ l, (m l).IsHomogeneous e) ∧ (∀ a : Fin N → Q, ∑ l, C (a l) * m l ∈ I → a = 0) ∧
      ∀ G : MvPolynomial ι Q, G.IsHomogeneous e → ∃ a : Fin N → Q, ∑ l, C (a l) * m l - G ∈ I := by
  have : FiniteDimensional Q (homogeneousSubmodule ι Q e) := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι Q e)
    fun G h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h)
  let B := Module.finBasis Q ((homogeneousSubmodule ι Q e).map (Ideal.Quotient.mkₐ Q I).toLinearMap)
  choose m h1 h2 using fun l => (B l).2
  have k : ∀ a : Fin _ → Q, (∑ l, a l • B l).1 = Ideal.Quotient.mkₐ Q I (∑ l, C (a l) * m l) := fun a => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← h2, C_mul', map_sum, map_smul, AlgHom.toLinearMap_apply]
  exact ⟨_, m, h1, fun a q => _root_.funext (Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext
    ((k a).trans (Ideal.Quotient.eq_zero_iff_mem.2 q)))), fun G h => ⟨_, Ideal.Quotient.eq.1 ((k _).symm.trans
      (congrArg Subtype.val (B.sum_repr ⟨_, G, h, rfl⟩)))⟩⟩
variable {σ : CoreArithmeticNs3364} {D : ArtinGaloisNs636 σ} (A : MatrixLinearNs42 D.J) (a : Fin 2)
abbrev ArtinGaloisNs1088 (D : ArtinGaloisNs636 σ) := Fin (D.M + 1) → σ.Q
def ψ (z : ArtinGaloisNs1088 D) (k : Fin (A.r a)) : σ.Q := aeval z (A.P a k)
def matrix_linear_exists_lem (y : ℕ → ArtinGaloisNs1088 D) : Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q := of fun l => ψ A a (y (l + 1))
def val_iff_lem_160 (y : ℕ → ArtinGaloisNs1088 D) (i : Fin (A.r a)) (z : ArtinGaloisNs1088 D) : σ.Q := ((matrix_linear_exists_lem A a y).updateRow i (ψ A a z)).det
def sumDef (y : ℕ → ArtinGaloisNs1088 D) (i j : Fin (A.r a)) (z : ArtinGaloisNs1088 D) : Fin 2 → σ.Q := ![val_iff_lem_160 A a y i z * val_iff_lem_160 A a y j (y 0), val_iff_lem_160 A a y i (y 0) * val_iff_lem_160 A a y j z]
theorem matrix_linear_eq_zero_lem_1484 (y : ℕ → ArtinGaloisNs1088 D) (i) (c : σ.Q) (z : ArtinGaloisNs1088 D) : val_iff_lem_160 A a y i (c • z) = c ^ (A.e + 1 + a) * val_iff_lem_160 A a y i z := by
  rw [val_iff_lem_160, show ψ A a (c • z) = c ^ (A.e + 1 + a) • ψ A a z from _root_.funext fun k => polynomial_rings_eq_of_mvpoly_poly_lem_560 (A.hom a k) c z, det_updateRow_smul, val_iff_lem_160]
theorem witt_subspace_lt_lem_168 (y : ℕ → ArtinGaloisNs1088 D) (i : Fin (A.r a)) (n : ℕ) :
    (of fun k : Fin (A.r a) => ψ A a (y (if k = i then n else k.1 + 1))).det = val_iff_lem_160 A a y i (y n) :=
  congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [matrix_linear_exists_lem, updateRow_apply, e])
theorem artin_galois_eq_lem_4592 (y : ℕ → ArtinGaloisNs1088 D) (z : ArtinGaloisNs1088 D) : (diagonal (fun i => (val_iff_lem_160 A a y i (y 0))⁻¹) * (matrix_linear_exists_lem A a y)ᵀ.adjugate) *ᵥ ψ A a z =
    fun i => (val_iff_lem_160 A a y i (y 0))⁻¹ * val_iff_lem_160 A a y i z := by
  rw [← mulVec_mulVec, ← cramer_eq_adjugate_mulVec]
  funext i
  rw [mulVec_diagonal, cramer_transpose_apply]
  rfl
theorem artin_galois_eq_zero_lem_292 {v : Fin 2 → σ.Q} (h : ∀ t : ℕ, ∀ᶠ s in σ.U, affineHeight (fun k => σ.rep (v k) s) ≤ 1 / ((t : ℝ) + 1) * σ.J s) : σ.artinGaloisDef_1432 v = 0 := by
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
  obtain ⟨t, u⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from e)
  rw [CoreArithmeticNs3364.artinGaloisDef_1432]
  simpa [CoreArithmeticNs3364.artin_galois_eventually_lem_118] using σ.artin_galois_le_lem_10 (p := 1) (g := σ.J) (C := 0) zero_le_one ε.coe_nonneg
    (((h t).and (σ.tendsto_eq_lem_376.eventually_ge_atTop 0)).mono fun s v =>
      (one_mul _).trans_le (v.1.trans ((mul_le_mul_of_nonneg_right u.le v.2).trans_eq (add_zero _).symm)))
theorem artin_galois_eq_zero_lem_428 {u v u' v' : σ.Q} (p : u ≠ 0) (q : v ≠ 0) (h : σ.artinGaloisDef_1432 ![u' * v, u * v'] = 0) : σ.artinGaloisDef_1432 ![u⁻¹ * u', v⁻¹ * v'] = 0 := by
  rw [← σ.artin_galois_ne_zero_lem_64 _ (mul_ne_zero p q), ← h]
  congr 1
  funext l
  fin_cases l <;> simp <;> field_simp
section
variable {T : Type} {y : (T → σ.Q) → ℕ → ArtinGaloisNs1088 D} {z : (T → σ.Q) → ArtinGaloisNs1088 D}
theorem artin_galois_mem_lem_994 (h : ∀ j, (fun x => z x j) ∈ artinGaloisDef_1412 σ T) (k) : (fun x => ψ A a (z x) k) ∈ artinGaloisDef_1412 σ T := by
  simpa only [ψ, aeval_map_algebraMap] using matrix_det_mem_of_mvpoly_poly_lem h (map (algebraMap D.E σ.Q) (A.P a k))
theorem artin_galois_mem_lem_1190 (hy : ∀ n j, (fun x => y x n j) ∈ artinGaloisDef_1412 σ T) (h : ∀ j, (fun x => z x j) ∈ artinGaloisDef_1412 σ T) (i) :
    (fun x => val_iff_lem_160 A a (y x) i (z x)) ∈ artinGaloisDef_1412 σ T := det_mem_of_matrix_lem fun l k => by
  simp only [updateRow_apply]
  split_ifs
  exacts [artin_galois_mem_lem_994 A a h k, artin_galois_mem_lem_994 A a (hy _) k]
end
variable {K : ℕ → IntermediateField D.E σ.Q} (mvpolyPolyDef_182 : Monotone K) {y : ℕ → ℕ → ArtinGaloisNs1088 D}
  (h : ∀ l n, ArtinGaloisNs1958 D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P)
include mvpolyPolyDef_182 h
theorem lin_indep_det_exists_of_matrix_lem (l : ℕ) {ν : Fin (A.r a) → ℕ} (i : Function.Injective ν) : (of fun k => ψ A a (y l (ν k))).det ≠ 0 := by
  have := det_eq_of_matrix_lem_80 (P := fun k => map (algebraMap D.E σ.Q) (A.P a k)) (τ := fun k => Nat.pair l (ν k)) mvpolyPolyDef_182
    (fun _ _ e => i (Nat.pair_eq_pair.1 e).2) (fun k => (h l (ν k)).1)
    (fun k => ⟨coeff_iff_lem_64.2 fun α => by rw [coeff_map]; exact (K 0).algebraMap_mem _, (A.hom a k).map _⟩) fun c q => _root_.funext fun k =>
      (Module.forall_dual_apply_eq_zero_iff D.E _).1 fun φ => Fintype.linearIndependent_iff.1 (A.ind a) (fun k => φ (c k))
        (((map_sum (Ideal.Quotient.mkₐ D.E D.J).toLinearMap _ _).trans (Finset.sum_congr rfl fun k _ =>
          (Ideal.Quotient.mkₐ D.E D.J).toLinearMap.map_smul (φ (c k)) (A.P a k))).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (finrank_exists_of_card_abs_lem (D.polynomial_rings_prop_lem_664.2.ge q) φ))) k
  simp only [aeval_map_algebraMap] at this
  exact this
theorem abs_ne_zero_lem_278 (l : ℕ) (i) {n : ℕ} (q : n = 0 ∨ A.r a < n) : val_iff_lem_160 A a (y l) i (y l n) ≠ 0 :=
  (witt_subspace_lt_lem_168 A a (y l) i n).symm.trans_ne <| lin_indep_det_exists_of_matrix_lem A a mvpolyPolyDef_182 h l fun k k' e => by
    have := k.2
    have := k'.2
    by_cases u : k = i <;> by_cases v : k' = i <;> simp only [u, v, ite_true, ite_false] at e ⊢ <;> omega
theorem propIndicator {m : ℕ} (ν : Fin m → ℕ) : CoreArithmeticNs146 D.J D.κ fun l : Fin m => y l (ν l) := by
  have := D.prime
  obtain ⟨f, b⟩ := ideal_eq_of_mvpoly_poly_lem_2 D.dim D.hom (h 0 0).1.2.1 (h 0 0).1.2.2.1
  exact ⟨fun l => ⟨fun P q => (aeval_map_algebraMap σ.Q _ _).symm.trans ((h l (ν l)).1.2.1 _ q), 0, (h l (ν l)).1.2.2.1⟩,
    card_abs_exists_of_mvpoly_poly_lem_4 (τ := fun l : Fin m => Nat.pair l (ν l)) mvpolyPolyDef_182 (fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1) (fun l => (h l (ν l)).1) D.dim D.hom D.polynomial_rings_prop_lem_664.2 b⟩
theorem card_le_lem_14 (det : IsFinrankEqPred8) {C₀ : ℝ≥0∞} (c : C₀ ≠ ⊤) (p : ∀ m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q, C.det ≠ 0 ∧
    ∀ x : Fin m → ArtinGaloisNs1088 D, (∀ i, x i ∈ D.P) → CoreArithmeticNs146 D.J D.κ x → σ.artinGaloisDef_1432 (C *ᵥ sum_iff_lem_44 (A.P a) x) ≤ C₀) (i j) {n : ℕ} (q : A.r a < n) :
    Tendsto (fun l => σ.artinGaloisDef_1432 (sumDef A a (y l) i j (y l n))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top (A.r a))) c) (ENNReal.tsum_le_of_sum_range_le (c := 2 * A.r a * C₀) fun m => ?_))
  obtain ⟨C, c0, p⟩ := p m
  let ν : Fin 2 × Fin (A.r a) → ℕ := fun t => if t = (0, i) then n else if t = (1, j) then 0 else t.2 + 1
  have e : ∀ k : Fin (A.r a), ν (0, k) = (if k = i then n else k.1 + 1) ∧ ν (1, k) = (if k = j then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (0, k)) = (if k = i then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (1, k)) = if k = j then n else k.1 + 1 := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det σ _ m C (fun l t => ψ A a (y l (ν t))) (fun _ => Equiv.swap (0, i) (1, j)) C₀ c0 (fun l => by
    simp only [Fin.forall_fin_two, e, witt_subspace_lt_lem_168]
    exact ⟨⟨abs_ne_zero_lem_278 A a mvpolyPolyDef_182 h l i (.inr q), abs_ne_zero_lem_278 A a mvpolyPolyDef_182 h l i (.inl rfl)⟩, abs_ne_zero_lem_278 A a mvpolyPolyDef_182 h l j (.inl rfl), abs_ne_zero_lem_278 A a mvpolyPolyDef_182 h l j (.inr q)⟩)
    fun t => p _ (fun l => (h l _).2) (propIndicator mvpolyPolyDef_182 h fun l => ν (t l))
  simp only [Fin.prod_univ_two, e, witt_subspace_lt_lem_168] at this
  rwa [Finset.sum_range]
omit mvpolyPolyDef_182 h

set_option maxHeartbeats 400000 in
theorem det_eq_lem_40 : IsArtinGaloisEqPred320 := fun artin_galois_eq_lem_4852 sat det core_arithmetic_ne_zero_lem_70 σ D => by
  obtain ⟨A, C₀, c0, p⟩ := core_arithmetic_ne_zero_lem_70 σ D
  choose N m m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 using MatrixLinearStruct10 D.I
  obtain ⟨K, z, mvpolyPolyDef_182, linear_recurrence_eq_lem_476, h⟩ := log_card_sum_le_lem (D := D) artin_galois_eq_lem_4852 sat (Set.countable_range fun t : (Σ e, Fin (N e)) × (Fin (D.M + 1) →₀ ℕ) =>
    (m t.1.1 t.1.2).coeff t.2)
  let R := A.r 0 + A.r 1 + 1
  have hR : ∀ a n, A.r a < R + n := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let g : Bool → ArtinGaloisNs1088 D → ArtinGaloisNs1088 D := fun b x => cond b (matrix_linear_exists_lem_20 D.F x) x
  obtain ⟨x, q⟩ := artin_galois_exists_lem_352 sat (S := fun (t : ℕ × ℕ) (x : ℕ × Fin (D.M + 1) → σ.Q) => (x.curry (R + t.1) ∈ D.P ∧
      ¬ (of fun (l : Fin (N t.1)) k => aeval (x.curry (R + l)) (m t.1 k)).det = 0) ∧ ∀ a, ¬ (matrix_linear_exists_lem A a x.curry).det = 0 ∧ ∀ i,
        ¬ val_iff_lem_160 A a x.curry i (x.curry 0) = 0 ∧ ∀ b, ¬ val_iff_lem_160 A a x.curry i (g b (x.curry (R + t.1))) = 0 ∧ ∀ j, ∀ᶠ s in σ.U,
          affineHeight (fun k => σ.rep (sumDef A a x.curry i j (g b (x.curry (R + t.1))) k) s) ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s) (fun t => by
    have u : ∀ n j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => x.curry n j) ∈ artinGaloisDef_1412 σ _ := fun n j => mvpoly_poly_mem_lem_258 (n, j)
    have v : ∀ b j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => g b (x.curry (R + t.1)) j) ∈ artinGaloisDef_1412 σ _ :=
      Bool.forall_bool.2 ⟨u _, fun j => matrix_det_mem_of_mvpoly_poly_lem (u _) _⟩
    exact ((artin_galois_mem_lem_888 D.toCoreArithmeticNs228 (u _)).core_arithmetic_eq_lem_264 (artin_galois_eq_zero_lem_22 (det_mem_of_matrix_lem fun l k => matrix_det_mem_of_mvpoly_poly_lem (u _) _)).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_264 (.all fun a =>
      (artin_galois_eq_zero_lem_22 (det_mem_of_matrix_lem fun l k => artin_galois_mem_lem_994 A a (u _) k)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 (.all fun i => (artin_galois_eq_zero_lem_22 (artin_galois_mem_lem_1190 A a u (u 0) i)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 (.all fun b =>
        (artin_galois_eq_zero_lem_22 (artin_galois_mem_lem_1190 A a u (v b) i)).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 (.all fun j => artin_galois_eventually_lem_86 (Fin.forall_fin_two.2
          ⟨mul_mem (artin_galois_mem_lem_1190 A a u (v b) i) (artin_galois_mem_lem_1190 A a u (u 0) j), mul_mem (artin_galois_mem_lem_1190 A a u (u 0) i) (artin_galois_mem_lem_1190 A a u (v b) j)⟩)
            fun s w => affineHeight w ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s))))) fun s => by
    have h0 := fun l n => h (Nat.pair l n)
    refine (((eventually_all_finset s).2 fun t _ => ?_ : ∀ᶠ l in atTop, _).exists).elim fun l u =>
      ⟨Function.uncurry fun n => z (Nat.pair l n), u⟩
    simp only [Function.curry_uncurry]
    refine (Eventually.of_forall fun l => ⟨(h _).2, det_eq_of_matrix_lem_80 (τ := fun k : Fin (N t.1) => Nat.pair l (R + k)) mvpolyPolyDef_182
      (fun _ _ e => Fin.ext (Nat.add_left_cancel (Nat.pair_eq_pair.1 e).2))
      (fun k => (h0 l (R + k)).1) (fun k => ⟨coeff_iff_lem_64.2 fun α => linear_recurrence_eq_lem_476 ⟨(⟨_, k⟩, α), rfl⟩, m1 _ k⟩) (log_sum_prod_exists_lem _)⟩).and (eventually_all.2 fun a =>
        (Eventually.of_forall fun l => lin_indep_det_exists_of_matrix_lem A a mvpolyPolyDef_182 h0 l fun _ _ e => Fin.ext (Nat.succ_injective e)).and (eventually_all.2 fun i =>
          (Eventually.of_forall fun l => abs_ne_zero_lem_278 A a mvpolyPolyDef_182 h0 l i (.inl rfl)).and (eventually_all.2 fun b => ?_)))
    choose c c1 c2 using show ∀ n, ∃ c : σ.Q, c ≠ 0 ∧ ArtinGaloisNs1958 D.I K 0 n (c • g b (z n)) ∧ c • g b (z n) ∈ D.P from fun n => by
      cases b
      exacts [⟨1, one_ne_zero, by rw [one_smul]; exact h n⟩, convex_measure_prop_lem_12 artin_galois_eq_lem_4852 (h n).1 (h n).2]
    let y : ℕ → ℕ → ArtinGaloisNs1088 D := fun l n => if n = R + t.1 then c (Nat.pair l n) • g b (z (Nat.pair l n)) else z (Nat.pair l n)
    have hy : ∀ l n, ArtinGaloisNs1958 D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P := fun l n => by
      simp only [y]
      split_ifs
      exacts [c2 _, h _]
    have e1 : ∀ l, val_iff_lem_160 A a (y l) = val_iff_lem_160 A a fun n => z (Nat.pair l n) := fun l => funext₂ fun i w => by
      rw [val_iff_lem_160, val_iff_lem_160, show matrix_linear_exists_lem A a (y l) = _ from congrArg of (_root_.funext fun k => congrArg (ψ A a) (ite_eq_right (by
        have := hR a t.1
        have : A.r a + 1 ≤ R := by fin_cases a <;> simp [R] <;> omega
        omega))), matrix_linear_exists_lem]
    have e2 : ∀ l, y l 0 = z (Nat.pair l 0) := fun l => ite_eq_right (by omega)
    have matrix_linear_eq_lem_9940 : ∀ l, y l (R + t.1) = _ := fun l => ite_eq_left rfl
    refine (Eventually.of_forall fun l => right_ne_zero_of_mul (by
      rw [← matrix_linear_eq_zero_lem_1484, ← matrix_linear_eq_lem_9940, ← e1]; exact abs_ne_zero_lem_278 A a mvpolyPolyDef_182 hy l i (.inr (hR a _)))).and (eventually_all.2 fun j =>
        ((card_le_lem_14 A a mvpolyPolyDef_182 hy det c0 (p a) i j (hR a t.1)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat))).mono
          fun l u => σ.artin_galois_eventually_lem (((σ.artin_galois_ne_zero_lem_64 _ (pow_ne_zero (A.e + 1 + a) (c1 (Nat.pair l (R + t.1))))).symm.trans
            (congrArg σ.artinGaloisDef_1432 ?_)).trans_lt u))
    simp [sumDef, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_zero_lem_1484, mul_assoc, mul_left_comm]
  generalize x.curry = y at q
  refine ⟨A, fun a => diagonal (fun i => (val_iff_lem_160 A a y i (y 0))⁻¹) * (matrix_linear_exists_lem A a y)ᵀ.adjugate, Set.range fun n => y (R + n), fun a => ?_,
    fun G e u v => by_contra fun w => v ?_, ?_⟩
  · rw [det_mul, det_diagonal, det_adjugate, det_transpose]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (((q 0).2 a).2 i).1) (pow_ne_zero _ ((q 0).2 a).1)
  · obtain ⟨c, u⟩ := abelian_heights_eq_lem_2914 e G u
    obtain rfl := eq_zero_of_mulVec_eq_zero (v := c) (q (e, 0)).1.2 (_root_.funext fun l => by
      have : aeval (y (R + l)) _ = 0 := (q (l, 0)).1.1.2.1 u
      rw [map_sub, show aeval (y (R + l)) G = 0 from not_not.1 fun n => w ⟨_, ⟨l, rfl⟩, n⟩] at this
      simpa [mulVec, dotProduct, mul_comm] using this)
    simpa using u
  rintro _ ⟨n, rfl⟩
  refine ⟨(q (n, 0)).1.1, fun a w u => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = g b (y (R + n)) := u.elim (⟨false, ·⟩) (⟨true, ·⟩)
  have k := fun i => ((q (n, 0)).2 a).2 i
  exact (congrArg σ.artinGaloisDef_1432 (artin_galois_eq_lem_4592 A a y _)).trans (abs_eq_zero_lem_274 (fun i => mul_ne_zero (inv_ne_zero (k i).1) ((k i).2 b).1) fun i j =>
    artin_galois_eq_zero_lem_428 (k i).1 (k j).1 (artin_galois_eq_zero_lem_292 fun t => ((((q (n, t)).2 a).2 i).2 b).2 j))
end
end MatrixLinearNs2160.ArtinGaloisNs842
