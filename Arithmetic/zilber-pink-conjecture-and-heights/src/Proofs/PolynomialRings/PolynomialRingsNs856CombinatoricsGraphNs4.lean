import Proofs.PolynomialRings.PolynomialRingsNs856PolynomialRingsInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open MatrixLinearNs2372.CurveReduction PureShimura.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def CombinatoricsGraphNs4 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure CoreArithmeticNs2664 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  matrix_linear_mem_lem_1776 : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  WittSubspaceWeightNs10 : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ
  core_arithmetic_eq_lem_20322 : ∀ ψ ∈ Ψ, ∀ c, CombinatoricsGraphNs4 j 𝒪 z c ψ → CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ
  wittMvpolyPolyDef_84 : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ PolynomialRingsNs1006 O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ
def ConvexMeasureNs1308 (x t : Fin n → K) (Ψ h_step_hyp_19362 B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ h_step_hyp_19362, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure CombinatoricsGraphNs618 (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  prod_mem_of_submodule_lem_12 : ConvexMeasureNs1308 x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, CoreArithmeticNs2664 j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ
def CoreArithmeticNs2062 (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) ∧
  (∀ b ∈ B, b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) ∧ ∀ a, ∃ t, CombinatoricsGraphNs618 x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem CoreArithmeticNs2664.mono (c : CoreArithmeticNs2664 j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (MatrixLinearNs996 : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : CoreArithmeticNs2664 j 𝒪 z A N' a t' Φ :=
  ⟨c.matrix_linear_mem_lem_1776, fun O o => polynomial_rings_mem_lem_386 (c.WittSubspaceWeightNs10 O o) MatrixLinearNs996 d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.core_arithmetic_eq_lem_20322 ψ (s m), fun ψ m ψ' m' k => c.wittMvpolyPolyDef_84 ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem polynomial_rings_prop_lem_452 (H : ∀ F, F ≠ 0 → CoreArithmeticNs2062 x {mvpolyPolyDef_146 x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) : CoreArithmeticNs2062 x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, artinGaloisDef_144, hF⟩ := polynomial_rings_exists_lem_412 (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, MatrixLinearNs996, hΨ, hB, H⟩ := H F artinGaloisDef_144
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (mvpolyPolyDef_146 x F / ·) _, b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, MatrixLinearNs996, h1, h2, fun a => (H a).imp fun t absDef_436 => ?_⟩
  have sp : ConvexMeasureNs1308 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (mvpolyPolyDef_146 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, coreArithmeticDef_2492, e⟩ := absDef_436.prod_mem_of_submodule_lem_12 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ coreArithmeticDef_2492, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (absDef_436.mem i), absDef_436.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := absDef_436.ord L j 𝒪 z A (c.mono MatrixLinearNs996 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x, j b ∈ O := fun O o b hb => artin_galois_iff_lem_48.1 hb (O.comap j) (absDef_436.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.matrix_linear_mem_lem_1776 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.WittSubspaceWeightNs10 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o matrix_linear_mem_lem_1776 g polynomial_rings_eq_lem_4404 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (combinatorics_graph_lt_lem_574 (val_le_lem_4 (az O o b (h2 b hb))) (polynomial_rings_eq_lem_4404 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, matrix_linear_mem_lem_1776, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (mvpolyPolyDef_146 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (val_le_lem_4 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem matrix_linear_prop_of_surj_lem_4 (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (artinGaloisDef_144 : F ≠ 0) : CoreArithmeticNs2062 x {mvpolyPolyDef_146 x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 artinGaloisDef_144
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.core_arithmetic_eq_lem_20322 ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact poly_eq_zero_lem_8 (k.WittSubspaceWeightNs10 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem prod_mem_lem_20 (S : Multiset K) (h : ∀ q ∈ S, CombinatoricsGraphNs4 j 𝒪 z (a q) q) : CombinatoricsGraphNs4 j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem polynomial_rings_eq_lem_1696 (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem abelian_heights_eq_lem_18 {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem convexMeasureDef_712 (sh : MvpolyPolyTotDegStruct6) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) → CoreArithmeticNs2062 x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (artinGaloisDef_144 : F ≠ 0) : CoreArithmeticNs2062 x {mvpolyPolyDef_146 x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, MatrixLinearNs996, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := matrixLinearDef_14 sh hx artinGaloisDef_144
  have az : ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x', b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x := fun b h => artin_galois_iff_lem_48.2 fun O o => artin_galois_iff_lem_48.1 h O fun i => artin_galois_iff_lem_48.1 (a1 i) O o
  have core_arithmetic_le_lem_4728 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := polynomial_rings_eq_lem_1696 y x'
    obtain ⟨b, c⟩ := (h (· ∈ mvpolyPolyDef_588 T)).1 (artin_galois_mem_lem_198 T)
    exact (polynomial_rings_eq_lem_5920 hx (hA (mvpolyPolyDef_588 T) c b (by simpa using mvpoly_poly_mem_lem_24 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, h_ne_zero_hyp_38, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) core_arithmetic_le_lem_4728
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have polynomial_rings_prop_lem_664 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (mvpolyPolyDef_146 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (mvpolyPolyDef_146 x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have PolynomialRingsNs1822 := mul_pos MatrixLinearNs996 h_ne_zero_hyp_38
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, PolynomialRingsNs1822, (cs _).2 ⟨⟨(mvpoly_poly_val_eq_lem hx).matrix_linear_ne_zero_of_matrix_lem_2 artinGaloisDef_144, artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_346 x) F⟩,
    fun p m => (hP p m).imp_right fun h => (abelian_heights_eq_lem_18 (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, absDef_436⟩ := H a
  obtain ⟨p, mp, IsMatrixLinearLePred76⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := polynomial_rings_eq_lem_1696 p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (absDef_436.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := absDef_436.int O o' (polynomial_rings_mem_lem_386 h PolynomialRingsNs1822 (dvd_mul_left _ _))
    exact hA O.toSubring this ((abelian_heights_eq_lem_18 (S := O.toSubring) (artin_galois_iff_lem_48.1 (hP p mp).2 O this)).1 o)
      (polynomial_rings_mem_lem_386 (A := O) h PolynomialRingsNs1822 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (absDef_436.prod_mem_of_submodule_lem_12 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have linear_recurrence_eq_lem_228 : ∀ q ∈ P, ι (j q) = j q := fun q m => (polynomial_rings_prop_lem_664 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (abelian_heights_eq_lem_18 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have linear_recurrence_eq_lem_836 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (linear_recurrence_eq_lem_228 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨artin_galois_mem_of_mvpoly_poly_lem_90 _ linear_recurrence_eq_lem_836 F, linear_recurrence_eq_lem_228, f1⟩, linear_recurrence_eq_lem_836⟩
  have M := absDef_436.ord L j 𝒪 z A (c.mono PolynomialRingsNs1822 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_mem_hyp_2892 : ∀ q ∈ P, CombinatoricsGraphNs4 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o) (IsMatrixLinearLePred76 q m))
    obtain e | d := polynomial_rings_prop_lem_664 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o)
      (c.wittMvpolyPolyDef_84 q (s1 q m) p (s1 p mp) (s2 _ d) (IsMatrixLinearLePred76 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ).2 ⟨c.core_arithmetic_eq_lem_20322 _ s0 (S.map a).sum fun O o => ?_, h_mem_hyp_2892, M⟩
  have h := polynomial_rings_mem_lem_386 (c.WittSubspaceWeightNs10 O o) PolynomialRingsNs1822 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, poly_eq_zero_lem_8 h MatrixLinearNs996 d1, poly_eq_zero_lem_8 h MatrixLinearNs996 d2, one_pow, one_mul] at this
  exact this.trans (prod_mem_lem_20 S (fun q m => h_mem_hyp_2892 q (hS q m)) O o)

theorem mvpolyPolyDef_182 (sh : MvpolyPolyTotDegStruct6) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x) → CoreArithmeticNs2062 x Φ := by
  induction n with
  | zero => exact fun x _ _ => polynomial_rings_prop_lem_452 (matrix_linear_prop_of_surj_lem_4 x)
  | succ n ih => exact fun _ _ h => polynomial_rings_prop_lem_452 (convexMeasureDef_712 sh ih h)

end PureShimura.H.PolynomialRingsNs856
