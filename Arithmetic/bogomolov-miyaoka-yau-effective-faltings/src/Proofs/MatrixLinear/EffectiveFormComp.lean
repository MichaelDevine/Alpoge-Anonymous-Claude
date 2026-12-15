import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.PolynomialRings.PolynomialRingsNs432MvpolyPolySupp

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2 Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace MatrixLinearNs564

theorem comp {F : Type} [Field F] [Algebra F ArtinGaloisStruct462] {s r r' : ℕ} {b : Fin s → ArtinGaloisStruct462}
    {u : Fin r' → Fin s → ArtinGaloisStruct462} {η : ℝ} (h : MatrixLinearNs2602 F b u η) (σ : Fin r → Fin r') : MatrixLinearNs2602 F b (fun a => u (σ a)) η where
  zmod_eq_lem_226 γ i j e a := h.zmod_eq_lem_226 γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v core_arithmetic_eq_lem_15176 p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.fin v core_arithmetic_eq_lem_15176 p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => core_arithmetic_eq_lem_23628 _⟩

theorem matrix_linear_eq_lem_192 (hC : WittSubspaceNs2.ConvexMeasureNs240) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (IsMatrixLinearLePred76 : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, linear_recurrence_exists_of_abs_lem p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, linear_recurrence_exists_of_abs_lem p ≤ y n) ∧
        FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), ArtinGaloisNs1314 b u A Z ∧ MatrixLinearNs2602 F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, linear_recurrence_exists_of_abs_lem q ≤ y n → ∀ q' ∈ Y, linear_recurrence_exists_of_abs_lem q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → ArtinGaloisStruct462, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ deriv_sum_eq_lem_42 b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, linear_recurrence_exists_of_abs_lem (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, linear_recurrence_exists_of_abs_lem (p.2 j) ≤ x s) ∧
      FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → ArtinGaloisStruct462, PointBounds F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent ArtinGaloisStruct462 (fun j => deriv_sum_eq_lem_42 b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → ArtinGaloisStruct462), CoreArithmeticNs2844 p.2 b u ∧ MatrixLinearNs2602 F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, linear_recurrence_exists_of_abs_lem (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, linear_recurrence_exists_of_abs_lem (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (IsMatrixLinearLePred76 hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, IsConvexMeasureExistsPred82, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y h_exists_hyp_348 hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((PolynomialRingsNs432.mvpoly_poly_deriv_le_lem_18 T q').trans (h_exists_hyp_348 q (fun h => IsConvexMeasureExistsPred82 _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (IsMatrixLinearLePred76 (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC ArtinGaloisStruct462 s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, polynomial_rings_eq_lem_1442⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => IsConvexMeasureExistsPred82 _ (h ▸ hq)) _ polynomial_rings_eq_lem_1442
      have core_arithmetic_eq_lem_23628 := hy (deriv_sum_eq_lem_42 b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [deriv_sum_eq_lem_42, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [deriv_sum_eq_lem_42, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert core_arithmetic_eq_lem_23628 using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC ArtinGaloisStruct462 s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end MatrixLinearNs564

theorem matrix_linear_eq_lem_2246 : MatrixLinearNs564 := by
  rintro ⟨cont_deriv_norm_eq_lem_4, ⟨IsTensorLiouvilleExistsPred64, polynomialRingsDef_92, -, discrLogAbsDef_6⟩, hD⟩ ⟨coreArithmeticDef_800, ⟨h_matrix_hyp_44, matrix_linear_eventually_lem_148, matrix_linear_iff_lem_784, h_step_hyp_14250⟩, hV⟩ hC
  have coreArithmeticDef_2268 : ArtinGaloisNs2378 IsTensorLiouvilleExistsPred64 := .polynomial_rings_le_of_computable_lem polynomialRingsDef_92
  have tV : ArtinGaloisNs2378 h_matrix_hyp_44 := .polynomial_rings_le_of_computable_lem matrix_linear_eventually_lem_148
  obtain ⟨H, coreArithmeticDef_228, -, hH⟩ := ArtinGaloisNs2378.iterate (G := fun c => c + h_matrix_hyp_44 (IsTensorLiouvilleExistsPred64 c)) (by fun_prop)
  refine ⟨fun p => H (sz p), coreArithmeticDef_228.comp ArtinGaloisNs2378.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, expDef_4 ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (expDef_4 ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + h_matrix_hyp_44 (IsTensorLiouvilleExistsPred64 (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + h_matrix_hyp_44 (IsTensorLiouvilleExistsPred64 (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := MatrixLinearNs564.matrix_linear_eq_lem_192 hC d s ε x (fun n => IsTensorLiouvilleExistsPred64 (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((discrLogAbsDef_6 _).trans_eq (congrArg IsTensorLiouvilleExistsPred64 ?_)), h3⟩
      show d + (s + (x n + sz (expDef_4 ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((h_step_hyp_14250 _).trans ((matrix_linear_iff_lem_784 hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end Arithmetic2.EffectiveForm
