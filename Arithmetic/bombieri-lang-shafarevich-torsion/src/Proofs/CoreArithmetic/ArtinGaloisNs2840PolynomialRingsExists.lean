import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.ArtinGaloisNs2840ConvexMeasure2
import Proofs.MatrixLinear.CoreArithmeticNs2796InjTypeclass
import Proofs.SchemesCurves.CoreArithmeticNs2796SchemesCurvesNe
import Proofs.CoreArithmetic.CoreArithmeticNs1650WittSubspaceEq
import Proofs.SchemesCurves.TAbsIff32
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ArtinGaloisNs2840
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

theorem polynomial_rings_exists_lem {K M : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} (h : CoreArithmeticNs1276 A X π)
    (σ : CoreArithmeticNs92 K) (f : ∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 A, 4 • P = 0 → σ • P = P) (u : CoreArithmeticNs1650.CoreArithmeticNs2796.InjTypeclass X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : PolynomialRingsStruct384 (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.arithmeticAction
  let O : AddSubgroup (CoreArithmeticNs1650.CoreArithmeticNs2796.InjTypeclass X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine core_arithmetic_exists_lem_600 (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : PolynomialRingsStruct384 (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := PolynomialRingsNs410.CoreArithmeticNs2794.polynomial_rings_iff_lem_140.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => polynomial_rings_not_of_val_lem_2 fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => polynomial_rings_not_of_val_lem_2 fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := schemes_curves_ne_zero_lem_120 h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have matrix_linear_eq_lem_662 : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, matrix_linear_eq_lem_662, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, matrix_linear_eq_lem_662, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem convex_measure_exists_lem_240 (matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100) (core_arithmetic_eq_lem_976 : IsMatrixLinearMemPred22) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : PolynomialRingsStruct384 (Fin h) → Q} (finrankDef_12 : MatrixLinearNs1644 e W c ε θ)
    {a b : PolynomialRingsStruct384 (Fin h)} (l : a - b ∈ MatrixLinearNs2444 _) : ConvexMeasureNs1122 (polynomialRingsDef_1212 4 ε θ a) (polynomialRingsDef_1212 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := matrix_linear_nonempty_lem_12 h e W c ε θ finrankDef_12
  obtain ⟨-, q, -⟩ := core_arithmetic_eq_lem_976 h e W c ε θ finrankDef_12 T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (schemes_curves_iff_lem_238.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end CanonicalHeights.P.ArtinGaloisNs2840

open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CanonicalHeights.P.ArtinGaloisNs2840 in
theorem CanonicalHeights.P.convex_measure_eq_lem_4656 (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) (core_arithmetic_eq_lem_976 : CanonicalHeights.IsMatrixLinearMemPred22) (combinatorics_graph_ne_zero_lem_162 : CanonicalHeights.IsMatrixNeZeroPred16) : CanonicalHeights.IsMvpolyPolyMemPred14 := by
  intro K _ A m c s ψ hψ γ a a' r
  have convexMeasureDef_642 : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ convexMeasureDef_642]⟩
  obtain ⟨b', r'⟩ := s.un.abs_lt_lem_418.matrix_linear_exists_lem_622 (CanonicalHeights.galois_mem_lem_4 s.le γ) b
  have linear_recurrence_eq_lem_486 : ψ (a' - s.l • b') ∈ MatrixLinearNs2444 _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, MatrixLinearNs996, z⟩ := schemes_curves_ne_zero_lem_120 s.un.abs_lt_lem_418 (s.l • b)
  have linear_recurrence_eq_lem_500 : N • ψ (s.l • b) ∈ MatrixLinearNs2444 _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := s.law γ N MatrixLinearNs996
  rw [(combinatorics_graph_ne_zero_lem_162 _ _ _ _ _ _ s.finrankDef_12 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ MatrixLinearNs996 u1 core_arithmetic_eq_lem_20322 linear_recurrence_eq_lem_500]
  refine convex_measure_exists_lem_240 matrix_linear_nonempty_lem_12 core_arithmetic_eq_lem_976 s.finrankDef_12 ?_
  have linear_recurrence_eq_lem_320 : ψ (s.l • b') - U (ψ (s.l • b)) ∈ MatrixLinearNs2444 _ := s.un.low _ fun i => by
    have q := polynomial_rings_exists_lem s.un.abs_lt_lem_418 (CanonicalHeights.galois_mem_lem_4 s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((matrix_linear_iff_of_matrix_lem_34 s.X.finrankDef_12.sg).2 (core_arithmetic_prop_of_matrix_lem_56 hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← wittMvpolyPolyDef_84 _ linear_recurrence_eq_lem_500 i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
  rwa [map_sub, sub_add_sub_cancel] at this
