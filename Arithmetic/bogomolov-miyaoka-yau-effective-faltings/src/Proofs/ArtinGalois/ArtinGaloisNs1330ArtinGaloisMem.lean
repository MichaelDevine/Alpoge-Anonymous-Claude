import Proofs.ArtinGalois.ArtinGaloisNs1330Lt230
import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {m : ℕ}
  {Q : Fin m → CoreArithmeticNs226 K L} {R : Subring K} {c : ComplexAnalyticNs64 K L m}

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_mem_lem_880 {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := ideal_eventually_lem.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem coeff_exists_lem_102 : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨witt_subspace_mem_lem_370 (by simp), witt_subspace_mem_lem_370 (by simp), witt_subspace_mem_lem_370 (by simp)⟩

theorem coeff_exists_lem_72 (h : IsDerivCoeffDegIffPred) (g : c.CoreArithmeticNs3170 R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem polynomial_rings_eq_lem_5426 (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : CoreArithmeticNs226 K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  artin_galois_le_of_ideal_lem_6 ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem artin_galois_prop_lem_1158 (h : CoreArithmeticStruct192) (g : c.CoreArithmeticNs3170 ⊤ Q) (le : tendsto_eq_lem_112 (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.IsSmooth ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => core_arithmetic_iff_lem_466 trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    artin_galois_mem_lem_720 (R := ⊤) (fun a _ => hc a) coeff_exists_lem_102.1 coeff_exists_lem_102.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.absDef_38 K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := polynomial_rings_eq_lem_5426 (c.ring ⊤) hc (Ideal.span {⟨_, mem (mvpoly_poly_tot_deg_le_lem c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ coeff_exists_lem_102.1
  refine artin_galois_not_of_deriv_lem_2 P hφ (hP _ coeff_exists_lem_102.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := core_arithmetic_ne_zero_lem_692 g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := coeff_exists_lem_72 h.absDef_38 g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := coeff_exists_lem_72 h.absDef_38 g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ coeff_exists_lem_102.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold ComplexAnalyticNs64.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : Comp2 L W)

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
def IsArtinGaloisLePred192 {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.PolynomialRingsStruct14 :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem val_iff_lem_110 {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : IsArtinGaloisLePred192 V h a = V.zmodZmodDef a :=
  (V.core_arithmetic_eq_zero_lem_240 (h a.2)).symm

theorem val_iff_lem_72 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem val_sum_le_lem_20 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem mvpoly_poly_abs_eq_lem (h : CoreArithmeticStruct192) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ tot_deg_sum_prod_exists_lem W φ)
    (cs : Finset (ComplexAnalyticNs64 K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.CoreArithmeticNs3170 W.toSubring Q ∧ c.z ∈ tendsto_eq_lem_112 W.toSubring φ ∧
      tendsto_eq_lem_112 W.toSubring φ ≤ c.ring W.toSubring ∧ c.IsSmooth W.toSubring) (β : ComplexAnalyticNs64 K L m → L)
    (hβ : ∀ c, β c ∈ tendsto_eq_lem_112 W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.PolynomialRingsStruct14}
    (hy : y ∈ tendsto_eq_lem_112 (⊤ : Subring (ResidueField W)) (V.zmodZmodDef φ)) : ∃ y' ∈ tendsto_eq_lem_112 W.toSubring φ, V.zmodZmodDef y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : tendsto_eq_lem_112 W.toSubring φ ≤ V.V.toSubring := artin_galois_le_lem_1992 (fun a ha => (V.above a).2 ha) hV.1
  set A := (IsArtinGaloisLePred192 V le).range
  have polynomial_rings_le_lem_1280 : ∀ a, a ∈ A ↔ ∃ y' ∈ tendsto_eq_lem_112 W.toSubring φ, V.zmodZmodDef y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, val_iff_lem_110]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, val_iff_lem_110]⟩⟩
  have submoduleDef_132 : ∀ {a}, a ∈ tendsto_eq_lem_112 W.toSubring φ → V.zmodZmodDef a ∈ A := fun m => (polynomial_rings_le_lem_1280 _).2 ⟨_, m, rfl⟩
  have artinGaloisDef_92 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ tendsto_eq_lem_112 W.toSubring φ := fun a m => artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 m)
  have h_mem_hyp_1896 : φ ∈ tendsto_eq_lem_112 W.toSubring φ := artin_galois_le_lem_1586 (witt_subspace_mem_lem_370 rfl)
  have coreArithmeticDef_2748 : ∀ a, algebraMap (ResidueField W) V.PolynomialRingsStruct14 a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.val_iff_lem_208 a ▸ submoduleDef_132 (artinGaloisDef_92 a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.combinatorics_graph_exists_of_prime_zmod_lem y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.val_iff_lem_198.2 s1
  rw [← polynomial_rings_le_lem_1280]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.zmodZmodDef y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := polynomial_rings_eq_lem_5426 A coreArithmeticDef_2748 I (fun e => by
    have : (⟨_, submoduleDef_132 hs⟩ : A) ∈ I := show V.zmodZmodDef s * V.zmodZmodDef y ∈ A from V.zmod_le_lem_74 (le hs) hyV ▸ submoduleDef_132 hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.zmodZmodDef y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨matrixLinearDef_184, hU⟩ := hb' ⟨V, P⟩
  set U := MatrixLinearNs118.ring ⟨V, P⟩
  have h_eq_hyp_106 : tendsto_eq_lem_112 W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (submoduleDef_132 m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ tendsto_eq_lem_112 W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.zmodZmodDef a) = 1 := fun a m l =>
    (hP _ (submoduleDef_132 m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (h_eq_hyp_106 (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, zmodZmodDef_114, lc, a, ha, b, hb, matrix_linear_le_lem_2338⟩ := hc c m
  have hB : c.val c.h ∈ tendsto_eq_lem_112 W.toSubring c.φ := artin_galois_mem_lem_720 artinGaloisDef_92 h_mem_hyp_1896 zmodZmodDef_114 fun i j => (g.coeff i j).2
  have h_le_hyp_6934 : c.ring W.toSubring ≤ U.toSubring := artin_galois_mem_lem_880 (fun a m => h_eq_hyp_106 (artinGaloisDef_92 a m)) (h_eq_hyp_106 h_mem_hyp_1896) (h_eq_hyp_106 zmodZmodDef_114)
    (val_sum_le_lem_20 U ((val_iff_lem_72 U (h_eq_hyp_106 hB)).2 hh))
  obtain ⟨G, hG⟩ := artin_galois_eq_of_coeff_lem_22 c.G fun i j => (g.coeff i j).1
  have IsMatrixDetNeZeroPred8 := fun p => (artin_galois_eq_of_zmod_lem_24 V (le h_mem_hyp_1896) (le zmodZmodDef_114) p).2
  have core_arithmetic_le_lem_4344 : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ tendsto_eq_lem_112 W.toSubring c.φ := fun p =>
    artin_galois_mem_lem_720 artinGaloisDef_92 h_mem_hyp_1896 zmodZmodDef_114 fun i j => by simp
  have t' := (mv _).1 hV
  have : V.zmodZmodDef (s * y) / V.zmodZmodDef s ∈ cont_eventually_lem_24 A P := by
    refine combinatorics_graph_prop_lem_1396 P A hP coreArithmeticDef_2748 (submoduleDef_132 h_mem_hyp_1896) (submoduleDef_132 zmodZmodDef_114) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (submoduleDef_132 hsy) (submoduleDef_132 hs) ?_
    · rw [← IsMatrixDetNeZeroPred8, hG]; exact (congrArg V.zmodZmodDef g.root).trans V.core_arithmetic_eq_zero_lem_196
    · rw [artin_galois_eq_lem_9018, deriv_eq_lem_648, derivative_map, ← IsMatrixDetNeZeroPred8, ← IsMatrixDetNeZeroPred8]
      rw [← hG, artin_galois_eq_lem_9018, deriv_eq_lem_648, derivative_map] at matrix_linear_le_lem_2338
      by_contra! e
      have := U.valuation.map_add_lt (lt a (h_le_hyp_6934 ha) _ (not_not.1 (mt (one _ (core_arithmetic_le_lem_4344 _)) e.1)))
        (lt b (h_le_hyp_6934 hb) _ (not_not.1 (mt (one _ (core_arithmetic_le_lem_4344 _)) e.2)))
      simp [matrix_linear_le_lem_2338] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (polynomial_rings_le_lem_1280 a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := coeff_exists_lem_72 h.absDef_38 g (lc m)
      obtain ⟨p, rfl⟩ := artin_galois_eq_of_coeff_lem_22 p hp
      refine ⟨_, pow_mem (submoduleDef_132 hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (IsMatrixDetNeZeroPred8 p)⟩
      rw [← V.abs_sum_le_lem_66 (le hB), ← V.zmod_le_lem_74 (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.zmod_le_lem_74 (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (submoduleDef_132 h_mem_hyp_1896))
  rw [V.zmod_le_lem_74 (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
