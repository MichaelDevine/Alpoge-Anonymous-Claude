import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs394
open PureShimura PureShimura.PolynomialRingsNs280
variable {F G : ℕ → ℕ} {D : PolynomialRingsNs280} {R B j k : ℕ} {κ : Type}

theorem core_arithmetic_le_lem_2678 (F : ℕ → ℕ) (j : ℕ) : IsCombinatoricsGraphLePred60 F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem polynomial_rings_le_lem_384 (g : PolynomialRingsNs712 F) (h : j ≤ k) : F^[j] ≤ F^[k] := polynomial_rings_le_lem_860 g h
theorem core_arithmetic_le_lem_5096 (g : PolynomialRingsNs712 F) (h : 0 < k) : F ≤ F^[k] := polynomial_rings_le_lem_860 g (j := 1) h
theorem core_arithmetic_eq_lem_24474 (g : PolynomialRingsNs712 F) (h : IsArtinGaloisExistsPred504 F) (p : 0 < k) : IsArtinGaloisExistsPred504 F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact core_arithmetic_eq_lem_12796 g h k
theorem core_arithmetic_eq_lem_14126 (g : PolynomialRingsNs712 F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (abs_eq_lem_1510 g _))
theorem core_arithmetic_eq_lem_11240 (g : PolynomialRingsNs712 F) (h : CoreArithmeticNs886 F^[j] D (F R)) : CoreArithmeticNs886 F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (core_arithmetic_le_lem_6596 m (abs_eq_lem_1510 g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, core_arithmetic_eq_lem_14126 g c.sz.2.2⟩, c.polynomial_rings_iff_lem_218, c.sep⟩
theorem polynomial_rings_le_lem_14 (g : PolynomialRingsNs712 F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((abs_sum_eq_lem_10 b).trans ((core_arithmetic_le_lem_4240 (by norm_num) b).trans (g.le b))))

theorem core_arithmetic_prop_lem_2746 (g : PolynomialRingsNs712 F) (en : IsPolynomialRingsExistsPred186 F) (sr : IsPolynomialRingsEqPred606 F) (artinGaloisDef_94 : IsArtinGaloisEqPred2226 F) (sp : CoreArithmeticNs1074 F) (de : CoreArithmeticNs3728 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F)
    (H : ∀ G, PolynomialRingsNs712 G → (CoreArithmeticNs1074 G → IsMatrixDetCardExistsPred G) ∧ (IsArtinGaloisExistsPred504 G → WittSubspaceStruct140 G) ∧ IsArtinGaloisExistsPred568 G ∧ IsMatrixLePred6 G ∧ IsPolynomialRingsEqPred1620 G) (a : ℕ) (e : F^[a] = IsCombinatoricsGraphLePred60 F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : CardNcardAbsStruct2 F^[k] := by
  have s1 : ∀ D R, ArtinGaloisNs818 D R → W.IsPolynomialRingsNeZeroPred D → CoreArithmeticNs842 F^[a * 99 + 1] D R ∧ CoreArithmeticNs886 F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(artinGaloisDef_94 D R s t).mono (core_arithmetic_le_lem_5096 g (by omega)) le_rfl, core_arithmetic_eq_lem_11240 g ?_⟩
    have s' := matrix_linear_eq_lem_12628 s (abs_eq_lem_1510 g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
    · exact (sr D _ s' t c).mono (core_arithmetic_le_lem_5096 g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (artinGaloisDef_94 D' _ a1 a2) polynomial_rings_le_lem_1056
      rw [← e] at em
      have := (H _ (abs_le_lem_2042 g p)).2.1 (core_arithmetic_eq_lem_24474 g matrix_linear_exists_lem_470 p) D D' ι _ s' a1 t a2 a3 polynomial_rings_le_lem_1128 em
      rwa [core_arithmetic_le_lem_2678] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (H _ (abs_le_lem_2042 g pb)).2.2.1 (de.mono (core_arithmetic_le_lem_5096 g pb)) (core_arithmetic_eq_lem_24474 g matrix_linear_exists_lem_470 pb) s1 D R s
  rw [core_arithmetic_le_lem_2678] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have matrix_linear_ne_zero_lem_334 := (H _ (abs_le_lem_2042 g (by omega : 0 < b * 99))).2.2.2.1 D R witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  rw [core_arithmetic_le_lem_2678] at matrix_linear_ne_zero_lem_334
  have core_arithmetic_exists_lem_1208 := (H _ (abs_le_lem_2042 g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (witt_subspace_eq_lem_336.mono (polynomial_rings_le_lem_384 g (by omega)) le_rfl) matrix_linear_ne_zero_lem_334
  rw [core_arithmetic_le_lem_2678, core_arithmetic_le_lem_2678] at core_arithmetic_exists_lem_1208
  exact ⟨witt_subspace_eq_lem_336.mono (polynomial_rings_le_lem_384 g (by omega)) le_rfl, core_arithmetic_exists_lem_1208.mono (polynomial_rings_le_lem_384 g h) le_rfl fun _ _ _ _ u => u⟩

theorem complex_analytic_prop_lem_44 (F : ℕ → ℕ) : IsPolynomialRingsEqPred1590 F := fun g en sr artinGaloisDef_94 sp de matrix_linear_exists_lem_470 H => by
  rw [abs_le_lem_1068]
  exact core_arithmetic_prop_lem_2746 g en sr artinGaloisDef_94 sp de matrix_linear_exists_lem_470 H 99 rfl (by norm_num) (by norm_num)

theorem IsMatrixSumEqPred2 (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D R) (h : ConvexMeasureNs74 F D (ArtinGaloisNs2372 D) R) :
    ∃ Y : PolynomialRingsNs2078 D, CoreArithmeticNs3798 F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 65536 ≤ R := s.1
  have l := abs_eq_lem_1510 g R
  obtain ⟨complexAnalyticDef_128, matrix_linear_le_lem_238, h_le_hyp_8664, -, polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_12938, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), (M = 3 → w = complexAnalyticDef_128) ∧ (0 < M → 3 ∣ M → complexAnalyticDef_128 ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ ArtinGaloisNs2372 D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨complexAnalyticDef_128, matrix_linear_le_lem_238, h_le_hyp_8664, fun _ => rfl, fun _ _ => ⟨dvd_rfl, polynomial_rings_eq_lem_3516.trans (g.mono l'), matrix_linear_eq_lem_12938, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M complexAnalyticDef_128 ⟨m.1, m.2, le_max_right _ _⟩ matrix_linear_eq_lem_12938.1.2.1
        ((Nat.le_add_right _ _).trans (polynomial_rings_eq_lem_3516.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨complexAnalyticDef_128, matrix_linear_le_lem_238, h_le_hyp_8664, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(linear_recurrence_eq_lem_486 3 rfl).symm ▸ (linear_recurrence_eq_lem_500 M a b).1, (linear_recurrence_eq_lem_500 M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (linear_recurrence_eq_lem_500 M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (abs_eq_lem_1510 g B))
  obtain ⟨-, x, -, z⟩ := linear_recurrence_eq_lem_500 M m.1 m.2.1
  exact ⟨x.trans (g.mono u), core_arithmetic_eq_lem_14126 (j := 1) g (z.mono le_rfl u)⟩

theorem matrix_linear_eq_of_ideal_lem (g : PolynomialRingsNs712 F) (cn : MatrixLinearNs826.IsComplexAnalyticEqPred288) (ch : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (al : CardNcardAbsStruct2 F) (H : ∀ G, PolynomialRingsNs712 G → IsPolynomialRingsEqPred586 G ∧ IsAbelianHeightsEqPred958 G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : PolynomialRingsNs280) : ∃ C : D.LinearRecurrenceNs6, ∀ R M, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → MatrixLinearNs1586 C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ MatrixLinearNs826.ComplexAnalyticNs18 M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, ArtinGaloisNs818 D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have mvpolyPolySumDef_62 : ∀ R, ArtinGaloisNs818 D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s mvpolyPolySumDef_62
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, matrix_linear_le_lem_2338, sc⟩ := IsMatrixSumEqPred2 g s hs
  rw [e] at matrix_linear_le_lem_2338
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have val_lt_lem_128 := (H _ (abs_le_lem_2042 g p)).1 D R₀ (q.mono (core_arithmetic_le_lem_5096 g p) le_rfl) (hs.mono (core_arithmetic_le_lem_5096 g p) le_rfl fun _ _ _ _ u => u) K Y matrix_linear_le_lem_2338
  rw [core_arithmetic_le_lem_2678, core_arithmetic_le_lem_2678] at val_lt_lem_128
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938⟩ := (H _ (abs_le_lem_2042 g p')).2 D R₀ (q.mono (core_arithmetic_le_lem_5096 g p') le_rfl) K Y val_lt_lem_128
  rw [core_arithmetic_le_lem_2678] at matrix_linear_eq_lem_12938
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := matrix_linear_le_lem_2338 R (mvpolyPolySumDef_62 R t) M m
  obtain ⟨z, o⟩ := matrix_linear_eq_lem_12938 R (mvpolyPolySumDef_62 R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := polynomial_rings_le_lem_860 g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, matrix_linear_le_lem_554 z (polynomial_rings_le_lem_860 g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem core_arithmetic_prop_lem_1872 (g : PolynomialRingsNs712 F) (cn : MatrixLinearNs826.IsComplexAnalyticEqPred288) (ch : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (al : CardNcardAbsStruct2 F) (de : CoreArithmeticNs3728 F) (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs452 F)
    (H : ∀ G, PolynomialRingsNs712 G → IsPolynomialRingsEqPred146 G ∧ IsDiffAbsExistsPred G ∧ IsPolynomialRingsLePred40 G ∧ IsPolynomialRingsEqPred586 G ∧ IsAbelianHeightsEqPred958 G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = IsCombinatoricsGraphLePred60 F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : IsMatrixLinearExistsPred516 F^[k] := by
  choose C hC using matrix_linear_eq_of_ideal_lem g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de mvpoly_poly_le_of_submodule_lem fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have convexMeasureDef_320 := (H _ (abs_le_lem_2042 g pb)).2.2.1 ld (H _ (abs_le_lem_2042 g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := polynomial_rings_le_lem_860 g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_14 g _
  have := convexMeasureDef_320 D D' α z M' _ (matrix_linear_eq_lem_12628 s l) (matrix_linear_eq_lem_12628 s' l) (core_arithmetic_le_lem_6596 m' l) (core_arithmetic_le_of_matrix_lem_48 sα l) (core_arithmetic_le_lem_6262 sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (core_arithmetic_le_lem_5096 g pb) l) (core_arithmetic_le_lem_6596 m l) (by omega) bs bs' (v.mono (polynomial_rings_le_lem_384 g p) l) (v'.mono (polynomial_rings_le_lem_384 g p) l)
  rw [core_arithmetic_le_lem_2678, ← Function.iterate_add_apply] at this
  exact matrix_iff_lem_174 this (polynomial_rings_le_lem_860 g h' R)

theorem polynomial_rings_mem_lem_534 (F : ℕ → ℕ) : IsArtinGaloisEqPred972 F := fun g cn ch al de mvpoly_poly_le_of_submodule_lem H => by
  rw [abs_le_lem_1068]
  exact core_arithmetic_prop_lem_1872 g cn ch al de mvpoly_poly_le_of_submodule_lem H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs394
