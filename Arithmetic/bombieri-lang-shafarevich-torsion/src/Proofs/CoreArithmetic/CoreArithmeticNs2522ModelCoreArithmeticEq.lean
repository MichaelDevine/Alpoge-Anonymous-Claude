import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522SizeCoreArithmeticLe

namespace CoreArithmeticNs2522

private theorem core_arithmetic_eq_zero_lem_470 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ} (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (core_arithmetic_eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
        neg_zero]

private theorem core_arithmetic_eq_zero_lem_870 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q, 3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ) (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine core_arithmetic_eq_zero_lem_470 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine core_arithmetic_eq_zero_lem_470 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem core_arithmetic_eq_lem_3308 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (core_arithmetic_eq_zero_lem_870 (div 3 three_ne_zero) k₀ S h j P o)

section Model

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

theorem CoreArithmeticModelNs4.core_arithmetic_prop_of_prime_lem_58 {g p : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {e : AlgebraicNumbers →+* ℂ} {c c' : ℂ}
    {y y' : MatrixLinearNs1568 (Fin g) 9 → AlgebraicNumbers} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) (r : CoreArithmeticModelNs4 ι y) :
    CoreArithmeticModelNs4 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := norm_ne_zero_of_prime_lem_16 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : AlgClosureLoc10} [NumberField K] [NumberField M] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ CoreArithmeticNs1034 A} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p}

omit [NumberField K] in
theorem core_arithmetic_iff_lem_140 (b : CoreArithmeticNs1276 A X π) (t : p ≠ 3)
    (all : (∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (j : ℕ) (P : CoreArithmeticNs1034 A), 3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (N : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → γ • P = P) :
    (∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (N : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ P : CoreArithmeticNs1034 A, 3 • P = 0 → γ • P = P) ∧ ∃ a₀, CoreArithmeticNs118 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (core_arithmetic_exists_lem_1188 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ => all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.galois_mem_lem_4 τ (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.IsIntegralExistsPred.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := core_arithmetic_exists_lem_1102 γ.1 (S ∪ Finset.univ.image fun i => (β i : AlgebraicNumbers))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsNormAbsPrimeLePred ι 1 (γ ^ k).1 := by simpa only [one_pow] using core_arithmetic_prop_of_prime_lem_24 f k
  refine core_arithmetic_eq_lem_3308 (fun n z => (PolynomialRingsNs410.sumDef_10 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine core_arithmetic_eq_lem_15348 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.combinatorics_graph_eq_lem_462 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.galois_mem_lem_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.core_arithmetic_prop_lem_394 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ}

theorem SchemesCurvesNs684.core_arithmetic_eq_zero_lem_538 (F : SchemesCurvesNs684 A e g) {Ω} {y : MatrixLinearNs1568 (Fin g) 9 → AlgebraicNumbers} (k₀ : k ≠ 0)
    (cover : CombinatoricsGraphNs90 F.exp.ker Ω k) (rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 9 Ω)) (nat_deg_ne_zero_of_coeff_lem : IsArtinGaloisExistsPred398 A) {w : ArtinGaloisNs2550 K}
    (t : ¬ CoreArithmeticNs1746 w 3) : ArtinGaloisNs3078 A w ↔ ∀ E : CoreArithmeticNs40 w, CoreArithmeticModelNs4 E.e y ∧ ∀ s : CoreArithmeticNs92 K, IsNormAbsPrimeLePred E.e 1 s.1 →
      ∀ P : CoreArithmeticNs1034 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, inf_place_fld_8, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := nat_deg_ne_zero_of_coeff_lem e g F
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin g) →+ CoreArithmeticNs1650.CoreArithmeticNs2796.CoreArithmeticNs2664 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (convex_measure_exists_lem_240 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_exists_of_matrix_lem_2 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact SchemesCurvesNs286.T.abs_iff_lem_32.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := SchemesCurvesNs286.T.abs_iff_lem_32.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, N₀, hj⟩ hε
  have point (c : MatrixLinearNs1568 (Fin g) 9) : PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 c) = IsConvexMeasureExistsPred2 c := by ext <;> simp [IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072]
  have value (c) : κ * e (y c) = X.c * e (X.θ (PolynomialRingsNs410.polynomialRingsDef_1072 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.finrankDef_12.mvpolyPolyDef_720 (PolynomialRingsNs410.polynomialRingsDef_1072 c) :)
  have c₀ : X.c ≠ 0 := (CoreArithmeticNs3620.sum_exists_lem_110 X.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have val_iff_lem_160 (E : CoreArithmeticNs40 w) (m : ℕ) : CoreArithmeticNs1746 w m ↔ E.p ∣ m :=
    (SchemesCurvesNs36.CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : CoreArithmeticNs40 w) : E.p ≠ 3 := fun q => t ((val_iff_lem_160 E 3).2 q.dvd)
  have key (E : CoreArithmeticNs40 w) := core_arithmetic_iff_lem_140 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.matrix_linear_eq_of_prime_lem_90 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (core_arithmetic_iff_lem_478 (ne E)).2
    ((h E).1.core_arithmetic_prop_of_prime_lem_58 inf_place_fld_8 value)⟩ γ f m R fun d => o ((val_iff_lem_160 E m).2 d)⟩
  obtain ⟨three, wittSubspaceDef_676⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((val_iff_lem_160 E m).1 d)
  exact ⟨((core_arithmetic_iff_lem_478 (ne E)).1 wittSubspaceDef_676).core_arithmetic_prop_of_prime_lem_58 c₀ fun a => (value a).symm, three⟩

end CoreArithmeticNs2522
