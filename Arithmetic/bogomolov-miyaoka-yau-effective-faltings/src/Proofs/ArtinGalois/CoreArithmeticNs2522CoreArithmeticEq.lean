import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic2238Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart16
import Proofs.ArtinGalois.AbelianHeightsNs338SumExists298

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module

theorem core_arithmetic_eq_zero_of_coprime_lem {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem core_arithmetic_eq_lem_12492 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := AbelianHeightsNs338.sum_mem_lem_1838 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := core_arithmetic_eq_lem_15176 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem core_arithmetic_exists_lem_1102 (γ : RingAut artinGaloisDef_782) (Z : Finset artinGaloisDef_782) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : artinGaloisDef_782 => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite artinGaloisDef_782)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : artinGaloisDef_1604} [NumberField K] [NumberField L] [NumberField M] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782}
  {g p : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
    [Fact p.Prime] {ι : artinGaloisDef_782 →+* PadicAlgCl p}

omit [NumberField K] in
theorem core_arithmetic_eq_lem_15348 {γ : primeDef_158 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : SchemesCurvesStruct92 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (matrix_eq_lem_1900 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem core_arithmetic_eq_lem_12934 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : AbelianHeightsNs338.ArtinGaloisNs3006
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : primeDef_158 L, AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ (core_arithmetic_prop_of_inj_lem le γ)) :
      ∃ Y : MatrixLinearStruct148 L e ε (Fin n), ∀ γ : primeDef_158 L,
      ((∀ (j : ℕ) (P : SchemesCurvesStruct92 A), 2 ^ j • P = 0 → core_arithmetic_prop_of_inj_lem le γ • P = P) → ∀ j,
        IsArtinGaloisPropPred146 Y.Φ γ (2 ^ j)) ∧
        ∀ a : WittSubspaceStruct296 (Fin n), ∃ a' : WittSubspaceStruct296 (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          core_arithmetic_prop_of_inj_lem le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.artin_galois_exists_lem_450
  let w : primeDef_158 L →* AddMonoid.End (SchemesCurvesStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 A)).comp (core_arithmetic_prop_of_inj_lem le)
  let ρ : ι → WittSubspaceStruct296 (Fin n) →+ SchemesCurvesStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleMatrixPrimeDef (Fin n) := z.low
  have up : ∀ a ∈ submoduleMatrixPrimeDef (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    AbelianHeightsNs338.schemes_curves_eq_lem_2436 w ρ (submoduleMatrixPrimeDef (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := coprime_exists_lem_8 (r := 2) l z.iso.ne
  have fx : ∀ γ : primeDef_158 L, (∀ (j : ℕ) (P : SchemesCurvesStruct92 A), 2 ^ j • P = 0 →
    core_arithmetic_prop_of_inj_lem le γ • P = P) →
      ∀ j, IsArtinGaloisPropPred146 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (AbelianHeightsNs338.schemes_curves_eq_zero_of_coprime_lem (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : CoreArithmeticStruct440 ε θ Φ := by
    refine combinatorics_graph_prop_lem_1292 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : CoreArithmeticStruct10 (Fin n) N × ι =>
        schemes_curves_mem_lem_392 (ρ x.2 (wittSubspaceDef_624 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := complex_analytic_mem_lem_92 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (core_arithmetic_prop_of_inj_lem le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.schemes_curves_eq_zero_lem_86.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem core_arithmetic_eq_zero_lem_224 (b : AbelianHeightsNs338.ArtinGaloisNs292 A X π) (t : p ≠ 2)
    (h : ∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ (j : ℕ) (P : SchemesCurvesStruct92 A),
      2 ^ j • P = 0 → γ • P = P) {γ : primeDef_158 K}
    (f : IsPrimePropPred8 ι 1 γ.1) : ∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    AbelianHeightsNs338.matrix_iff_lem_132 (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have matrix_linear_le_lem_796 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.finrankDef_12.ex, map_one, wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, h_step_hyp_52016⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := K) (by norm_num) matrix_linear_le_lem_796
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900 A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_step_hyp_42250⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 A)).comp (core_arithmetic_prop_of_inj_lem le₁))
      fin le_rfl
    ((schemes_curves_mem_lem_170 fin).imp fun S k γ => k (core_arithmetic_prop_of_inj_lem le₁ γ))
  obtain ⟨Y, hY⟩ := core_arithmetic_eq_lem_12934 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_step_hyp_42250 (core_arithmetic_prop_of_inj_lem le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : SchemesCurvesPointsNs4 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K artinGaloisDef_782))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := h_step_hyp_52016 γ (artin_galois_eq_lem_566 E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 d))))) f
      matrix_linear_le_lem_796)
  have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : primeDef_158 K₂) (i : IsPrimePropPred8 ι 1 τ.1) :=
    (hY τ).1 (h (core_arithmetic_prop_of_inj_lem (le₁.trans le₂) τ) i)
  refine core_arithmetic_eq_lem_15348 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.combinatorics_graph_eq_lem_462 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (core_arithmetic_prop_lem_1860 Y t (by
    decide) dvd_rfl
    (core_arithmetic_eq_lem_11822 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem core_arithmetic_eq_lem_15776 (b : AbelianHeightsNs338.ArtinGaloisNs292 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (h_dvd_hyp_208 : 8 ∣ r) :
    (∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : primeDef_158 K, IsPrimePropPred8 ι 1 γ.1 → ∀ P : SchemesCurvesStruct92 A, 4 • P = 0 →
        γ • P = P) ∧
        ArtinGaloisNs1422.IsPrimePropPred2 ι fun c : CoreArithmeticStruct10 (Fin g) r => X.θ (wittSubspaceDef_624 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    core_arithmetic_eq_lem_11822 X t r₀ h_dvd_hyp_208 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => core_arithmetic_eq_zero_lem_224 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.galois_mem_lem_4 τ (core_arithmetic_prop_of_inj_lem b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (core_arithmetic_prop_of_inj_lem b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.IsIntegralExistsPred.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := core_arithmetic_exists_lem_1102 γ.1 (S ∪ Finset.univ.image fun i => (β i : artinGaloisDef_782))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsPrimePropPred8 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using ArtinGaloisNs1422.polynomial_rings_prop_of_prime_lem_22 f k
  refine core_arithmetic_eq_lem_12492 (fun n z => (matrix_eq_lem_1900 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine core_arithmetic_eq_lem_15348 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.combinatorics_graph_eq_lem_462 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.galois_mem_lem_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (core_arithmetic_prop_lem_1860 X t r₀ h_dvd_hyp_208 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

theorem norm_ne_zero_of_prime_lem_16 {I : Type} {p : ℕ} [Fact p.Prime] (ι : artinGaloisDef_782 →+* PadicAlgCl p)
    {e : artinGaloisDef_782 →+* ℂ} {c c' : ℂ}
    {y y' : I → artinGaloisDef_782} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem norm_exists_of_prime_lem_12 {n g : ℕ} {y : CoreArithmeticStruct10 (Fin g) 8 → artinGaloisDef_782} :
    IsAbsExistsPred264 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : artinGaloisDef_782 →+* PadicAlgCl p), n < p → ∀ b : CoreArithmeticStruct10 (Fin g) 8, ∃ b',
      (∃ l, 4 • (matrixDef_680 b' - matrixDef_680 b) = wittSubspaceDef_170 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have sum_ne_zero_of_abs_lem (b b' : CoreArithmeticStruct10 (Fin g) 8) (t) :
    coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 2 • t ↔
    4 • (matrixDef_680 b' - matrixDef_680 b) = wittSubspaceDef_170 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (sum_ne_zero_of_abs_lem b c t).2 q⟩, rfl⟩, z, le a⟩

theorem core_arithmetic_eq_lem_18782 : IsArtinGaloisIffPred42 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, inf_place_fld_8, hy⟩
  rw [norm_exists_of_prime_lem_12]
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  let j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixDef_640 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AbelianHeightsNs338.schemes_curves_exists_of_matrix_lem (A := AbelianHeightsNs338.matrixDef_248 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact schemes_curves_iff_lem_120.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := schemes_curves_iff_lem_120.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AbelianHeightsNs338.schemes_curves_eq_of_matrix_lem_12 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, N₀, hj⟩ hε
  have point (c : CoreArithmeticStruct10 (Fin g) 8) :
    wittSubspaceDef_998 (wittSubspaceDef_624 c) = matrixDef_680 c := by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624]
  have value (c) : κ * e (y c) = X.c * e (X.θ (wittSubspaceDef_624 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.finrankDef_12.mvpolyPolyDef_720 (wittSubspaceDef_624 c) :)
  have c₀ : X.c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 X.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have sum_ne_zero_of_abs_lem (c c' : CoreArithmeticStruct10 (Fin g) 8) :
    4 • (wittSubspaceDef_624 c' - wittSubspaceDef_624 c) ∈ submoduleMatrixPrimeDef _ ↔ ∃ l,
    4 • (matrixDef_680 c' - matrixDef_680 c) = wittSubspaceDef_170 l := by
    rw [complex_analytic_iff_lem_10,
      show wittSubspaceDef_998 (4 • (wittSubspaceDef_624 c' - wittSubspaceDef_624 c)) = 4 • (matrixDef_680
      c' - matrixDef_680 c) by
        ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : artinGaloisDef_782 →+* PadicAlgCl p) (lt : n < p) :=
      (core_arithmetic_eq_lem_15776 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : SchemesCurvesPointsNs4 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K artinGaloisDef_782))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(sum_ne_zero_of_abs_lem c c').1 q.1, norm_ne_zero_of_prime_lem_16 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : SchemesCurvesPointsNs4 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.artin_galois_iff_lem_444 _).1 ((SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (core_arithmetic_eq_lem_15776 (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(sum_ne_zero_of_abs_lem c c').2 q.1, norm_ne_zero_of_prime_lem_16 _ inf_place_fld_8 value q.2⟩⟩ γ f m R
      fun d => o ((D.artin_galois_iff_lem_444 _).2 (Int.natCast_dvd_natCast.2 d))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}

theorem CombinatoricsGraphNs30.artin_galois_eq_lem_7420 {l : MatrixStruct42 (Fin g)} (hl : X.map l = 0)
    (t : MatrixStruct42 (Fin g)) :
    complex_analytic_prop_lem_48 1 (16 • l) (complex_analytic_prop_lem_48 1 t (matrixDef_518 X.Ω)) = wittSubspaceDef_304
      (2 * wittSubspaceDef_82 ((16 : ℝ) • t) l) • complex_analytic_prop_lem_48 1 t (matrixDef_518 X.Ω) := by
  conv_rhs => rw [← (CombinatoricsGraphNs30.matrix_linear_eq_lem_3704 (X := X)).2 l hl]
  rw [complex_analytic_eq_lem_106, complex_analytic_eq_lem_106, add_comm,
    core_arithmetic_eq_zero_lem_1002 _ t, matrix_linear_eq_lem_7806, core_arithmetic_eq_lem_12668, smul_smul,
    ← matrix_linear_eq_lem_13108]
  congr 2
  push_cast
  ring

theorem submodule_sum_ne_zero_lem : IsSubmoduleMemPred6 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (CoreArithmeticStruct10 (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • complex_analytic_prop_lem_48 1 (matrixDef_680 b) (matrixDef_518 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b)) →
        F ∈ Submodule.span ℂ (Set.range X.matrix_linear_prop_lem_16) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - wittSubspaceDef_304 (2 * wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - wittSubspaceDef_304 (2 * wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 a) l))⁻¹ *
        (c b *
        (wittSubspaceDef_304 (2 * wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 b) l) - wittSubspaceDef_304
          (2 * wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, sum_mem_lem_1808]
        simp only [core_arithmetic_eq_lem_356, CombinatoricsGraphNs30.artin_galois_eq_lem_7420 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (wittSubspaceDef_304 (2 * wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.absDef_314.sum_eq_lem_942 (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.matrix_linear_iff_lem_10.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open NumberField IntermediateField

variable {L : schemesCurvesDef_174} [NumberField L] {p n : ℕ}

private theorem norm_exists_of_discr_prime_lem [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) {γ : RingAut ArtinGaloisStruct462}
    {z : ArtinGaloisStruct462} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    Place.norm_le_lem_478 (Place.ideal_eq_of_discr_lem h)
    (ι.comp ((γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462).comp (algebraMap L ArtinGaloisStruct462)))
    (ι.comp (algebraMap L ArtinGaloisStruct462)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) ArtinGaloisStruct462
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (Place.norm_le_lem_212
    ((ι.comp ((γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem artin_galois_eq_lem_8414 : IsDiscrPrimeIffPred := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : schemesCurvesDef_174) := {}
    refine discr_dvd_of_prime_lem_2 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((SchemesCurvesPointsNs4.artin_galois_iff_lem_444 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ ArtinGaloisStruct462), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := norm_exists_of_discr_prime_lem (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (Place.prime_spectrum_norm_le_lem_2 (ι.comp (algebraMap L ArtinGaloisStruct462)) _))

end CoreArithmeticNs2522

end
