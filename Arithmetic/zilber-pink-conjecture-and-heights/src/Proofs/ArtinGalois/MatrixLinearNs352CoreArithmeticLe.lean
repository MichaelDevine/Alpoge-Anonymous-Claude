import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.ArtinGalois.FArtinGaloisLePart2
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.MatrixLinearNs352
open PureShimura PureShimura.PolynomialRingsNs280
variable {a b k t x κ : ℕ}

theorem core_arithmetic_le_lem_5336 (k x : ℕ) : x ≤ absDef_436 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem witt_subspace_eq_lem_1726 (j k x : ℕ) : absDef_436 (j + k) x = absDef_436 k (absDef_436 j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem core_arithmetic_le_lem_4264 (k : ℕ) (l : a ≤ b) : absDef_436 k a ≤ absDef_436 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem abs_le_lem_734 (l : k ≤ t) (h : a ≤ b) : absDef_436 k a ≤ absDef_436 t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (core_arithmetic_le_lem_4264 k h).trans ((core_arithmetic_le_lem_5336 j _).trans_eq (witt_subspace_eq_lem_1726 ..).symm)
theorem matrix_linear_le_lem_1514 (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ absDef_436 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem abelian_heights_le_lem_14 (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (absDef_436 3 b * (deriv_dvd_lem n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ towerBound n κ δ e := by
  unfold deriv_dvd_lem towerBound
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (abs_le_lem_734 (le_refl (n ^ 2 + 60)) (u.trans (matrix_linear_le_lem_1514 (by omega) (by omega)))).trans_eq (witt_subspace_eq_lem_1726 ..).symm
  have w : absDef_436 3 b ≤ absDef_436 (2 + (n ^ 2 + 60)) x := abs_le_lem_734 (by omega) (by omega)
  have z := core_arithmetic_le_lem_5336 (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((matrix_linear_le_lem_1514 (k := 25) (by omega) (by omega)).trans_eq (witt_subspace_eq_lem_1726 (2 + (n ^ 2 + 60)) 2 x).symm).trans (abs_le_lem_734 (by omega) le_rfl))
  generalize absDef_436 (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : MatrixMatrixSumStruct n} {J : Fin n → ℝ} {θ : Fin r → MatrixLinearNs718 L J → ℂ} {ζ : ℂ}
theorem mvpoly_poly_eq_lem_754 (h : ArtinGaloisNs80 L J θ M a ζ) (l : a ≤ b) : ArtinGaloisNs80 L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, MatrixLinearNs466 a P → MatrixLinearNs466 b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem artin_galois_eq_lem_9664 {C} (h : ConvexMeasureNs48 L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : ConvexMeasureNs48 L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : IsArtinGaloisLtPred6) (fr : IsMvpolyPolyTotDegExistsPred28) {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (mvpolyPolyDef_182 : ArtinGaloisNs80 D.L D.y₀ θ M t ζ) (w : CombinatoricsGraphNs618 D ((S.C D).θ M) θ ζ a)
    (d : ArtinGaloisNs2300 D M ((S.C D).θ M) b (deriv_dvd_lem D.n b)) (c : IsArtinGaloisExistsPred138 D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : ConvexMeasureNs48 D.L D.y₀ θ M ζ (towerBound D.n κ) κ := by
  refine artin_galois_eq_lem_9664 (artin_galois_prop_lem_1978 w (fr D M _ _ _ M0 LinearRecurrenceNs110 ((S.C D).base M M0 LinearRecurrenceNs110).1 ζ b _ ?_ (sp S D M M0 LinearRecurrenceNs110 ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => abelian_heights_le_lem_14 _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := mvpolyPolyDef_182.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem artin_galois_exists_lem_574 : IsArtinGaloisExistsPred402 := fun sp fr artinGaloisDef_132 finrankDef_12 ⟨S, h⟩ abs_lt_lem_58 n L J M _ m _ M0 LinearRecurrenceNs110 _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 LinearRecurrenceNs110
  have s₀ := sp S D M M0 LinearRecurrenceNs110 _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', mvpolyPolyDef_182, t⟩ := finrankDef_12 D M _ _ _ M0 LinearRecurrenceNs110 B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := artinGaloisDef_132 S h D M M0 LinearRecurrenceNs110
  obtain ⟨b₁, d⟩ := abs_lt_lem_58 D (S.C D) M M0 LinearRecurrenceNs110
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, mvpoly_poly_eq_lem_754 mvpolyPolyDef_182 (by omega), fin sp fr M0 LinearRecurrenceNs110 z' mvpolyPolyDef_182 t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem abs_ne_zero_lem_140 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ ackermannBound s := by
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (F (s + 65536)) := b.trans (PureShimuraBounds.J.core_arithmetic_le_lem_8 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds.J.IsPolynomialRingsEqPred900 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) (mvpoly_poly_eq_lem_1986.trans (PureShimuraBounds.J.core_arithmetic_le_lem_8 g _)) (le_trans (by decide) (mvpoly_poly_eq_lem_1986.trans (PureShimuraBounds.J.core_arithmetic_le_lem_8 g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ mvpoly_poly_eq_lem_1986).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds.J.polynomial_rings_eq_lem_24 20 (by omega))))
theorem polynomial_rings_mem_lem_534 : IsArtinGaloisEqPred972 := fun sp fr mv F ok artin_galois_le_lem_818 => by
  suffices h : CoreArithmeticNs186 fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J → ℂ), ∃ ζ, ArtinGaloisNs80 L J θ M (ackermannBound s) ζ ∧
      ConvexMeasureNs48 L J θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m matrix_linear_le_lem_2338 M0 LinearRecurrenceNs110 l
  have g := ok.matrixLinearDef_1292.1.toPolynomialRingsNs712
  have b : ContainsSpecialLinear (s + 65536) := le_add_self
  have r := PureShimuraBounds.J.core_arithmetic_le_lem_8 g
  have matrix_linear_exists_lem_1100 : ∀ {x}, s ≤ x → ConvexMeasurePermNs L x := fun o => ⟨matrix_linear_le_lem_2338.1.trans o, fun a j k => (matrix_linear_le_lem_2338.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ok.sumDef_200 n L _ b (matrix_linear_exists_lem_1100 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : PolynomialRingsNs280, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ mvpolyPolyDef_950⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : ArtinGaloisNs818 D (F (s + 65536)) := ⟨b.trans (r _), matrix_linear_exists_lem_1100 (le_self_add.trans (r _)), core_arithmetic_eq_lem_9840⟩
  have l : ConvexMeasureSitesNs M (F (s + 65536)) := ⟨M0, LinearRecurrenceNs110, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, core_arithmetic_le_lem_4224⟩ := artin_galois_exists_lem_848 ok.finrankDef_12
  obtain ⟨a, a1, q, θ, ζ, z, mvpolyPolyDef_182, t⟩ := artin_galois_le_lem_818 D _ M _ sd (core_arithmetic_le_lem_4224 D) l
  have k := abs_ne_zero_lem_140 g ok.matrixLinearDef_1292.2 s
  have k' := artin_galois_le_lem_36 (ackermannBound s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ mvpolyPolyDef_950).2 M (ackermannBound s) q θ ζ _ _ (mvpoly_poly_eq_lem_754 mvpolyPolyDef_182 (by omega)) (fin sp fr M0 LinearRecurrenceNs110 z mvpolyPolyDef_182 t (ok.matrix_linear_eq_lem_14106 D _ M _ sd (core_arithmetic_le_lem_4224 D) l)
    (ok.artinGaloisDef_132 D _ M _ sd (core_arithmetic_le_lem_4224 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.matrixLinearDef_1292.1.linear_recurrence_eq_lem_96 _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds.F.MatrixLinearNs352
