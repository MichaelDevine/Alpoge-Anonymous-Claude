import Proofs.MatrixLinear.CoreArithmeticNs2796CoreArithmeticNs3170
set_option autoImplicit false

noncomputable section
namespace PolynomialRingsNs2250.PolynomialRingsNs828
open MvPolynomial PolynomialRingsNs2250.A

theorem prime_exists_of_ideal_lem_2 {ι : Type} [Fintype ι] (T : Set (ι → ℂ)) {w : Ideal (CoreArithmeticNs226 ι)} (hw : w.IsPrime) (h : ∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) :
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ (∀ g ∉ q, ∃ y ∈ T, y ∈ IsMvpolyPolyIdealLePred6 q ∧ eval y g ≠ 0) ∧
      ∀ q' ≤ q, q'.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q') → q ≤ q' := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Ideal (CoreArithmeticNs226 ι), ∀ P, P ∈ I ↔ ∀ y ∈ T, eval y P = 0 :=
    ⟨⨅ y ∈ T, RingHom.ker (eval y), fun P => by simp only [Ideal.mem_iInf, RingHom.mem_ker]⟩
  obtain ⟨q, hq, h_step_hyp_35734⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := w) fun P m => h P ((hI P).1 m)
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 (mt (hq.1.1.inf_le' (s := fin.toFinset.erase q) (f := id)).1 (by
    rintro ⟨q', m, le⟩
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := Finset.mem_erase.1 m
    exact m1 (le_antisymm le (hq.2 (fin.mem_toFinset.1 log_sum_prod_exists_lem).1 le))))
  refine ⟨q, h_step_hyp_35734, hq.1.1, fun P m => hq.1.2 ((hI P).2 m), fun g matrixLinearDef_936 => ?_, fun q' le p m => hq.2 ⟨p, fun P n => m P ((hI P).1 n)⟩ le⟩
  by_contra hn
  refine (hq.1.1.mem_or_mem (hq.1.2 ((hI (g * a)).2 fun y hy => ?_))).elim matrixLinearDef_936 a2
  have := RingHom.ker_isPrime (eval y : CoreArithmeticNs226 ι →+* ℂ)
  obtain ⟨q', m, le⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := RingHom.ker (eval y)) fun P m => (hI P).1 m y hy
  rw [map_mul, mul_eq_zero]
  by_cases e : q' = q
  · exact .inl (by_contra fun n => hn ⟨y, hy, fun P m => le (e ▸ m), n⟩)
  · exact .inr (le ((Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨e, fin.mem_toFinset.2 m⟩) : _ ≤ q') a1))

theorem mvpoly_poly_coeff_exists_lem_66 (convex_measure_eq_lem_6468 : A.IdealClosedMatrixStruct) (core : V.IsPolynomialRingsLePred174) : CoreArithmeticNs2796.IdealPrimeStruct10 := by
  refine ⟨fun ι _ T w hw h => ?_, fun N T cn x hx x0 => ?_⟩
  · obtain ⟨q, a, b, c, d, -⟩ := prime_exists_of_ideal_lem_2 T hw h
    exact ⟨q, a, b, c, (((convex_measure_eq_lem_6468 ι q).1 b).2.2 T).2.2 d⟩
  obtain ⟨q, a, b, c, d, mvpolyPolySumDef_62⟩ := prime_exists_of_ideal_lem_2 T (RingHom.ker_isPrime (eval x)) hx
  have sc : ∀ (s : ℂ) (y : Fin (N + 1) → ℂ) (P : CoreArithmeticNs226 (Fin (N + 1))), eval y (bind₁ (fun i => C s * X i) P) = eval (s • y) P := fun s y P =>
    (aeval_bind₁ y _ P).trans (congrArg (fun z => aeval z P) (funext fun i => by simp))
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ := core _ Unit (fun _ => ()) q b
  have h_le_hyp_13644 := mvpolyPolySumDef_62 Q (fun P m => by simpa using (IsValProdExistsPred P).1 m (fun _ => 1) fun _ => one_ne_zero) CoreArithmeticNs1878 fun P m =>
    (IsValProdExistsPred P).2 fun s s0 => c _ fun y hy => (sc _ y P).trans (m _ (cn y hy _ (s0 _)))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  have key : ∀ A, (∀ y ∈ T ∩ {y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, eval y A = 0) → A ∈ q := fun A hA => by_contra fun n => by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := d (A * X i) fun m => (b.mem_or_mem m).elim n fun m => hi ((eval_X i).symm.trans (a m))
    rw [map_mul, eval_X, mul_ne_zero_iff] at h_val_hyp_172
    exact h_val_hyp_172.1 (hA y ⟨core_arithmetic_le_lem_1694, fun e => h_val_hyp_172.2 (congrFun e i), y2⟩)
  exact ⟨{y | y ≠ 0 ∧ ∀ P ∈ q, eval y P = 0}, ⟨⟨⟨q, rfl⟩, ⟨x, x0, a⟩, fun A B h => (b.mem_or_mem (key _ fun y m => h y m.2)).imp
    (fun m y n => n.2 _ m) fun m y n => n.2 _ m⟩, fun y m s s0 => ⟨smul_ne_zero s0 m.1, fun P n =>
      (sc s y P).symm.trans (m.2 _ ((IsValProdExistsPred P).1 (h_le_hyp_13644 n) (fun _ => s) fun _ => s0))⟩⟩, ⟨x0, a⟩, fun y m P n => m.2 P (c P n), fun A h y m => m.2 A (key A h)⟩

end PolynomialRingsNs2250.PolynomialRingsNs828
