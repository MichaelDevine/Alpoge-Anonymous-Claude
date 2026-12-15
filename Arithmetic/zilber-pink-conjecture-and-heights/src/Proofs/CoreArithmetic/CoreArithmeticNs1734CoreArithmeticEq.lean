import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart5
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
section
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : CoreArithmeticNs1920 n e.K}
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e}
omit [Fact p.Prime] in
theorem core_arithmetic_eq_lem_12490 (grp : IsPrimeCoprimeAbsExistsPred2) (red : IsCoreArithmeticExistsPred260) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred286) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsArtinGaloisIffPred130 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_1400⟩ := core_arithmetic_eq_lem_1400 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, h_zmod_eq_hyp_30, val_lt_lem_128, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := red p e eg (by omega)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_eq_lem_1400 p e eg (by omega)
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at core_arithmetic_eq_lem_4600
  have σ := e.hH.1
  have core_arithmetic_iff_lem_206 : ∀ a ∈ e.IsAbsExistsPred234, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) P → ∃! j, j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ ArtinGaloisNs2082 (P.core_arithmetic_eq_lem_134 η) (P.matrix_linear_exists_lem j) := fun η a r =>
    let ⟨_, m, _⟩ := (polynomial_rings_not_lem_24 _ _ _ m0).2.2.1 η a
    ((polynomial_rings_not_lem_24 _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, AbelianHeightsNs16 P η j → AbelianHeightsNs16 P η' j' → AbelianHeightsNs16 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, core_arithmetic_eq_lem_19172 (P := P) _ _ ▸ matrix_eq_lem_2874 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, AbelianHeightsNs16 P η j → AbelianHeightsNs16 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.matrixDef_10 P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := val_lt_lem_128
    exact ⟨h_zmod_eq_hyp_30.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, core_arithmetic_iff_lem_206 _ s'.1, core_arithmetic_eq_lem_14808] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (matrix_linear_le_lem_238 _ _ _ _ a).1 _ m
    obtain ⟨k, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (matrix_linear_le_lem_238 _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (linear_recurrence_eq_lem_500 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [linear_recurrence_eq_lem_500, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.card_eq_lem_12 (artin_galois_exists_lem_806 D _ IsCoreArithmeticExistsPred526 e.matrix_linear_mem_of_mvpoly_poly_lem_134).1 u e2, convex_measure_eq_lem_3208, Matrix.one_mul, show (P.core_arithmetic_eq_lem_134 _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 _ s'.1), Matrix.mul_one]
  · have hγ := matrix_mem_lem_252 (e := e) h_zmod_eq_hyp_30
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (polynomial_rings_not_lem_24 _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((polynomial_rings_not_lem_24 _ _ _ m).2.2.2.2.1 _ _ _ ((polynomial_rings_not_lem_24 _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have injDef_42 : j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (polynomial_rings_mem_lem_516 σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (polynomial_rings_mem_lem_516 σ hW).1
    have h_step_hyp_16934 : j.map e.σ = j := by
      have h1 := ((((core_arithmetic_eq_lem_4600 _).2 _ (((core_arithmetic_eq_lem_4600 P).2 _ val_lt_lem_128).2.1 η s.1)).1 _ _ (((core_arithmetic_eq_lem_4600 P).2 _ val_lt_lem_128).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [core_arithmetic_eq_lem_19172, core_arithmetic_eq_lem_19172, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, core_arithmetic_iff_lem_206 _ hγ, Matrix.mul_one,
        show ((P.core_arithmetic_eq_lem_134 γ).matrix_linear_exists_lem _).core_arithmetic_eq_lem_134 γ⁻¹ = ((P.core_arithmetic_eq_lem_134 γ).core_arithmetic_eq_lem_134 γ⁻¹).matrix_linear_exists_lem _ from rfl, core_arithmetic_eq_lem_19172, core_arithmetic_iff_lem_206 _ hγ, core_arithmetic_eq_lem_14808] at h2
      exact un ⟨s.1, core_arithmetic_mem_lem_442 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have tensorPower : ∀ m : ℕ, AbelianHeightsNs16 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, e.I g := fun g h => MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) h
    obtain ⟨f, hf⟩ := e.IsSubmoduleIffPred e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_step_hyp_21232 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) h_step_hyp_16934)
    have h3 := Loc.S.mul (I _ (polynomial_rings_mem_lem_516 σ (pow_mem injDef_42 i'.1)).1) (hf _ _ ((I j injDef_42).pow _) ((I j injDef_42).pow _) (h_step_hyp_21232 _) (h_step_hyp_21232 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ (pow_mem injDef_42 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨injDef_42, h_step_hyp_16934, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), tensorPower m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [h_step_hyp_16934] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (polynomial_rings_mem_lem_516 σ injDef_42).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end PureShimura.CoreArithmeticNs1734
