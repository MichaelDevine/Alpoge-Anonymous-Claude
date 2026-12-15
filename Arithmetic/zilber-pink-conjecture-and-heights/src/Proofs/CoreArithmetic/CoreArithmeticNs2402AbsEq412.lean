import Proofs.CoreArithmetic.XCoreArithmetic792

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)

theorem abs_eq_lem_412 {p : ℕ} {e : Loc p} {b h h'} (s : e.CoreArithmeticNs2776 h h') (N : ℕ) : e.CoreArithmeticNs2776 (e.mvpolyPolyMvpolyDef_246 b N h) (e.mvpolyPolyMvpolyDef_246 b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, combinatorics_graph_mem_lem_60 e.σ.toRingHom IsCoreArithmeticEqPred2 (fun a h => (e.artinGaloisDef_1360 ⟨a, h⟩).2) m, by rw [Loc.mvpolyPolyMvpolyDef_246, Loc.mvpolyPolyMvpolyDef_246, q, Matrix.map_mul, mul_assoc]⟩
theorem core_arithmetic_eq_lem_8530 {p : ℕ} {e : Loc p} {h h' h''} (s : e.CoreArithmeticNs2776 h h') (t : e.CoreArithmeticNs2776 h' h'') : e.CoreArithmeticNs2776 h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_prop_lem_288 (k : PolynomialRingsNs1928 WittSubspaceNs754) (psi : IsSubmoduleAbsExistsPred60) (IsMatrixLinearLePred72 : IsCoreArithmeticEqPred118) (abs_ne_zero_of_mvpoly_poly_lem_22 : IsMvpolyPolyHasDerivEventuallyPred2) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred470) (finrank_submodule_le_lem_2 : IsMatrixLinearEqPred1208) (tow : IsSurjExistsPred2) (core_arithmetic_eq_lem_11432 : IsCoreArithmeticEqPred754) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218)
    (core_arithmetic_eq_lem_24166 : IsCoreArithmeticExistsPred446) (polynomial_rings_prop_lem_70 : IsCoreArithmeticExistsPred508) (core_arithmetic_prop_lem_416 : IsCoreArithmeticExistsPred290) : IsArtinGaloisExistsPred140 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := core_arithmetic_prop_lem_416 D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.core_arithmetic_eq_lem_264 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 psi ((zmodDef_250 IsMatrixLinearLePred72).core_arithmetic_eq_lem_264 ((zmodDef_250 abs_ne_zero_of_mvpoly_poly_lem_22).core_arithmetic_eq_lem_264 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_1400 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_4600 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 finrank_submodule_le_lem_2 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 tow (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_11432
    (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 polynomial_rings_eq_lem_5700 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_24166 polynomial_rings_prop_lem_70))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, abs_ne_zero_of_mvpoly_poly_lem_22⟩, core_arithmetic_eq_lem_1400, core_arithmetic_eq_lem_4600, finrank_submodule_le_lem_2, tow, core_arithmetic_eq_lem_11432, polynomial_rings_eq_lem_5700, core_arithmetic_eq_lem_24166, polynomial_rings_prop_lem_70⟩ := v p e t (by omega)
  have IsMatrixSumEqPred2 : ∀ {P Q : ArtinGaloisNs1088 e}, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P := fun n => (core_arithmetic_eq_lem_1400.1 _ _ n).1
  have tr : ∀ {P Q T : ArtinGaloisNs1088 e}, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q T → ArtinGaloisNs2082 P T := fun n m => (core_arithmetic_eq_lem_1400.1 _ _ n).2.1 _ (.inl m)
  have matrix_linear_le_lem_2338 : ∀ {P Q : ArtinGaloisNs1088 e} {h b h' b'}, MatrixLinearNs2044 P h b → MatrixLinearNs2044 Q h' b' → ArtinGaloisNs2082 P Q → b = b' ∧ e.CoreArithmeticNs2776 h h' := fun a b n =>
    ((core_arithmetic_eq_lem_1400.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have matrixLinearDef_1370 : ∀ {h h'}, e.CoreArithmeticNs2776 h h' → e.CoreArithmeticNs2776 h' h := fun ⟨_, m, q⟩ => ⟨_, (J.IsConvexMeasureExistsPred54 m).1, by rw [q, mul_assoc, (J.convexMeasureDef_680 (artinGaloisDef_1138 m)).1, mul_one]⟩
  refine ⟨convexMeasureDef_670 r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (abs_ne_zero_of_mvpoly_poly_lem_22 r ⊤ b).1 h' x
    have f : MatrixLinearNs718 P h b := ⟨1, one_mem _, matrix_linear_iff_of_matrix_lem_60.2 (linear_recurrence_eq_lem_772 (nat_deg_exists_lem_2 e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.core_arithmetic_exists_lem_270 f
    obtain ⟨k', rfl, -⟩ := (J.IsConvexMeasureExistsPred54 mk).2
    obtain ⟨U, U', V, matrixLinearDef_1582, -⟩ := (abs_ne_zero_of_mvpoly_poly_lem_22 r ⊤ b).2.2 N h _ G G' ((abs_ne_zero_of_mvpoly_poly_lem_22 r ⊤ b).2.1 h G w (J.core_arithmetic_mem_lem_870 core_arithmetic_eq_lem_1400 f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, matrixLinearDef_1582⟩ P f).1
    obtain ⟨_, -, -, mvpolyPolyMvpolyDef_106⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (core_arithmetic_eq_lem_1400.2 _ _ _ m).1, (core_arithmetic_eq_lem_1400.2 _ _ _ mvpolyPolyMvpolyDef_106).1, ⟨_, mvpolyPolyMvpolyDef_106⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', mvpolyPolyMvpolyDef_106⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (matrix_linear_le_lem_2338 m m₁ n).1
    exact ⟨h'', mvpolyPolyMvpolyDef_106, core_arithmetic_eq_lem_8530 (abs_eq_lem_412 s N) (core_arithmetic_eq_lem_8530 ⟨k, mk, rfl⟩ (matrix_linear_le_lem_2338 m₂ mvpolyPolyMvpolyDef_106 n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have polynomial_rings_exists_of_coeff_lem_6 := tr (tr (IsMatrixSumEqPred2 n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have artin_galois_le_lem_2990 := (matrix_linear_le_lem_2338 m₁ m₂ polynomial_rings_exists_of_coeff_lem_6).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← artin_galois_le_lem_2990] at w'
    have s₂ := core_arithmetic_eq_lem_8530 (core_arithmetic_eq_lem_8530 (matrixLinearDef_1370 s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (finrank_submodule_le_lem_2 Q₁ _ _).2 _ _ m₃ (core_arithmetic_eq_lem_8530 (matrixLinearDef_1370 ⟨k, mk, rfl⟩) (abs_eq_lem_412 s₂ N)) (((finrank_submodule_le_lem_2 _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, matrix_linear_eq_lem_9940, sc⟩ := polynomial_rings_eq_lem_5700 r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st polynomial_rings_exists_of_coeff_lem_6 n₃ (artin_galois_le_lem_2990 ▸ st'.1) w' s₂ f₃
    exact tr ((core_arithmetic_eq_lem_1400.1 _ _ (tr (IsMatrixSumEqPred2 n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (core_arithmetic_eq_lem_11432 r ok N 𝔠 𝔟 _ _ (e1.trans artin_galois_le_lem_2990) e2 matrix_linear_eq_lem_9940 sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvpolyPolyMvpolyDef_106⟩, s, st⟩
    exact ⟨𝔞, _, _, (core_arithmetic_eq_lem_1400.1 _ _ n).2.2.1 η m, (core_arithmetic_eq_lem_1400.1 _ _ n').2.2.1 η m, ((core_arithmetic_eq_lem_1400.2 _ _ _ mvpolyPolyMvpolyDef_106).2.2.1 η m).imp fun _ h => h.1, s,
      (core_arithmetic_eq_lem_24166 r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvpolyPolyMvpolyDef_106⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, artin_galois_le_lem_2234⟩ := (core_arithmetic_eq_lem_24166 r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (core_arithmetic_eq_lem_1400.1 _ _ n).2.2.2.1 g, (core_arithmetic_eq_lem_1400.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (core_arithmetic_eq_lem_1400.2 _ _ _ mvpolyPolyMvpolyDef_106).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, artin_galois_le_lem_2234⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, mvpolyPolyMvpolyDef_106⟩, ⟨k, mk, s⟩, st⟩ cp matrix_linear_prop_of_prime_lem_26
    have val_lt_lem_128 := core_arithmetic_eq_lem_4600 1
    simp only [pow_one] at val_lt_lem_128
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (val_lt_lem_128 P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (val_lt_lem_128 Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, artin_galois_le_lem_2234⟩ := polynomial_rings_prop_lem_70 r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((val_lt_lem_128 P).2 _ cp).1 _ _ c₁).2.2 n, (((val_lt_lem_128 Q₁).2 _ c₂).1 _ _ matrix_linear_prop_of_prime_lem_26).2.2 n', ⟨_, e1 ▸ ((val_lt_lem_128 Q).2 _ matrix_linear_prop_of_prime_lem_26).2.2.2.2 _ _ mvpolyPolyMvpolyDef_106⟩,
      ⟨k.map e.σ, combinatorics_graph_mem_lem_60 e.σ.toRingHom IsCoreArithmeticEqPred2 (fun a h => (e.artinGaloisDef_1360 ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, artin_galois_le_lem_2234⟩
  obtain ⟨U, U', ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, g, ⟨a1, a2, a3, -, polynomial_rings_le_lem_1128⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, polynomial_rings_le_lem_1128⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun i => (polynomial_rings_eq_lem_3516 i).trans le, lt, polynomial_rings_exists_lem_690⟩, z⟩

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
