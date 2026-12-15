import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart4
import Proofs.ArtinGalois.CoreArithmeticNs2796SumExists54
import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796

theorem core_arithmetic_eq_zero_of_coprime_lem {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem core_arithmetic_eq_lem_12492 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs598.sum_mem_lem_1182 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := core_arithmetic_eq_lem_15176 S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem core_arithmetic_exists_lem_1102 (γ : RingAut AlgebraicNumbers) (Z : Finset AlgebraicNumbers) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : AlgebraicNumbers => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite AlgebraicNumbers)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : AlgClosureLoc10} [NumberField K] [NumberField L] [NumberField M] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ CoreArithmeticNs1034 A} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p}

omit [NumberField K] in
theorem core_arithmetic_eq_lem_15348 {γ : CoreArithmeticNs92 K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : CoreArithmeticNs1034 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (PolynomialRingsNs410.sumDef_10 K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem core_arithmetic_eq_lem_12934 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : CoreArithmeticNs1252 (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : CoreArithmeticNs92 L, SchemesCurvesNs922 ε π φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : CoreArithmeticNs92 L,
      ((∀ (j : ℕ) (P : CoreArithmeticNs1034 A), 2 ^ j • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) → ∀ j, core_arithmetic_prop_lem_394 Y.Φ γ (2 ^ j)) ∧
        ∀ a : PolynomialRingsStruct384 (Fin n), ∃ a' : PolynomialRingsStruct384 (Fin n), Y.Φ γ a = a' ∧ ∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.schemes_curves_eq_lem_2
  let w : CoreArithmeticNs92 L →* AddMonoid.End (SchemesCurvesNs36.CoreArithmeticNs1034 A) :=
    (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le)
  let ρ : ι → PolynomialRingsStruct384 (Fin n) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin n) := z.low
  have up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 w ρ (PolynomialRingsNs410.MatrixLinearNs2444 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : CoreArithmeticNs92 L, (∀ (j : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), 2 ^ j • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) →
      ∀ j, core_arithmetic_prop_lem_394 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : MatrixLinearOneNs2 ε θ Φ := by
    refine core_arithmetic_prop_lem_2664 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : MatrixLinearNs1568 (Fin n) N × ι => CoreArithmeticNs1650.SchemesCurvesNs450.schemes_curves_mem_lem_188 (ρ x.2 (polynomialRingsDef_1072 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := PolynomialRingsNs410.PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.polynomial_rings_eq_zero_of_inj_lem_4.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem core_arithmetic_eq_zero_lem_224 (b : CoreArithmeticNs1276 A X π) (t : p ≠ 2)
    (h : ∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (j : ℕ) (P : CoreArithmeticNs1034 A), 2 ^ j • P = 0 → γ • P = P) {γ : CoreArithmeticNs92 K}
    (f : IsNormAbsPrimeLePred ι 1 γ.1) : ∀ (N : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := factor_zeros_in_closed_ball (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have matrix_linear_le_lem_796 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.finrankDef_12.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) (by norm_num) matrix_linear_le_lem_796
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁)) fin le_rfl
    ((PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin).imp fun S k γ => k (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₁ γ))
  obtain ⟨Y, hY⟩ := core_arithmetic_eq_lem_12934 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(h_step_hyp_42250 (ArtinGaloisNs790.tensor_liouville_le_lem_2 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : CoreArithmeticNs40 (ArtinGaloisNs2322.prime_eventually_lem (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := h_step_hyp_52016 γ (EuclideanPlaneR2.core_arithmetic_eq_lem_6888 E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d))))) f matrix_linear_le_lem_796)
  have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : CoreArithmeticNs92 K₂) (i : IsNormAbsPrimeLePred ι 1 τ.1) := (hY τ).1 (h (ArtinGaloisNs790.tensor_liouville_le_lem_2 (le₁.trans le₂) τ) i)
  refine core_arithmetic_eq_lem_15348 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.combinatorics_graph_eq_lem_462 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (core_arithmetic_prop_lem_1860 Y t (by decide) dvd_rfl
    (core_arithmetic_eq_lem_11822 Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem core_arithmetic_eq_lem_15776 (b : CoreArithmeticNs1276 A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_dvd_hyp_208 : 8 ∣ r) :
    (∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ (N : ℕ) (P : CoreArithmeticNs1034 A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ P : CoreArithmeticNs1034 A, 4 • P = 0 → γ • P = P) ∧
        CoreArithmeticNs1650.K.ArtinGaloisNs636 ι fun c : MatrixLinearNs1568 (Fin g) r => X.θ (polynomialRingsDef_1072 c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), core_arithmetic_eq_lem_11822 X t r₀ h_dvd_hyp_208 fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => core_arithmetic_eq_zero_lem_224 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.galois_mem_lem_4 τ (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (ArtinGaloisNs790.tensor_liouville_le_lem_2 b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.IsIntegralExistsPred.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := core_arithmetic_exists_lem_1102 γ.1 (S ∪ Finset.univ.image fun i => (β i : AlgebraicNumbers))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsNormAbsPrimeLePred ι 1 (γ ^ k).1 := by simpa only [one_pow] using core_arithmetic_prop_of_prime_lem_24 f k
  refine core_arithmetic_eq_lem_12492 (fun n z => (PolynomialRingsNs410.sumDef_10 K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine core_arithmetic_eq_lem_15348 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.combinatorics_graph_eq_lem_462 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.combinatorics_graph_eq_lem_462 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.galois_mem_lem_4 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (core_arithmetic_prop_lem_1860 X t r₀ h_dvd_hyp_208 u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end CoreArithmeticNs2522
