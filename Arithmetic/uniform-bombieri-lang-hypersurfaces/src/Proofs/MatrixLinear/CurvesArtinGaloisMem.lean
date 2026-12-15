module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.CoreArithmetic.CoreArithmeticNs3454CoreArithmeticIff
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField

namespace MatrixLinearNs204
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

theorem artin_galois_eq_lem_688 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem matrix_linear_mem_lem_1568 (t : K) (p : k[X]) : aeval t⁻¹ p ∈ k⟮t⟯ := by
  rw [← artin_galois_eq_lem_688]; exact artin_galois_mem_of_mvpoly_poly_lem_90 _ _

theorem submodule_ne_zero_lem_2 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := fun h =>
  ht (by simpa using h.inv)

theorem matrix_linear_ne_zero_lem_824 {t : K} (ht : Transcendental k t) : t ≠ 0 := fun h =>
  ht (h ▸ isAlgebraic_zero)

theorem artin_galois_eq_of_nat_deg_lem_8 {t : K} (ht : t ≠ 0) {p : k[X]} {N : ℕ} (h : p.natDegree ≤ N) :
    aeval t⁻¹ (reflect N p) * t ^ N = aeval t p := by
  let _ := invertibleOfNonzero ht
  rw [aeval_def, aeval_def, ← invOf_eq_inv]
  exact eval₂_reflect_mul_pow _ _ _ _ h

theorem sum_eq_lem_1194 (𝓑 : CombinatoricsGraphNs10 k K) (r : k⟮𝓑.t⟯) (a : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K
      (algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * ∑ b, algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) = r * a l := by
  have h : ∀ b, algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * (algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) =
      (r * a b) • (𝓑.ω b * 𝓑.dual l) := fun b => by rw [Algebra.smul_def, map_mul]; ring
  simp_rw [Finset.mul_sum, h, map_sum, LinearMap.map_smul, 𝓑.artin_galois_eq_lem_924, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem combinatorics_graph_le_lem_650 (𝓑 : CombinatoricsGraphNs10 k K) {c c' : Fin (𝓑.m + 1) → K} (hc : ∀ b, c b ∈ k⟮𝓑.t⟯)
    (hc' : ∀ b, c' b ∈ k⟮𝓑.t⟯) (h : ∑ b, c b * 𝓑.ω b = ∑ b, c' b * 𝓑.ω b) (l : Fin (𝓑.m + 1)) : c l = c' l := by
  have h1 := sum_eq_lem_1194 𝓑 1 (fun b => ⟨c b, hc b⟩) l
  have h2 := sum_eq_lem_1194 𝓑 1 (fun b => ⟨c' b, hc' b⟩) l
  simp only [map_one, one_mul, IntermediateField.algebraMap_apply] at h1 h2
  rw [h] at h1
  exact congrArg Subtype.val (h1.symm.trans h2)


theorem matrix_linear_prop_lem_10 [CharZero k] (val_fld_256 : WittSubspaceNs276) (𝓑 : CombinatoricsGraphNs10 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) : 𝓑.Smooth2 := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 𝓑.transcendental
  rintro ⟨l, j⟩
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
  unfold LinearRecurrenceNs core_arithmetic_eq_lem_2900
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem 𝓑.t with ht | ht
  · refine (val_fld_256 k K 𝓑.t _ 𝓑.transcendental inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hfin f hf
    have key := sum_eq_lem_1194 𝓑 ⟨𝓑.t ^ (j : ℕ), pow_mem (mem_adjoin_simple_self k _) _⟩
      (fun b => ⟨aeval 𝓑.t (c b), artin_galois_mem_of_mvpoly_poly_lem_90 _ _⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    rw [CombinatoricsGraphNs10.s, key]
    simp only [MulMemClass.coe_mul]
    rw [← aeval_X_pow (R := k), ← map_mul]
    exact aeval_mem_adjoin_singleton k _
  · have deriv_eq_lem_426 := val_fld_256 k K 𝓑.t⁻¹ (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) (submodule_ne_zero_lem_2 𝓑.transcendental)
    rw [artin_galois_eq_lem_688] at deriv_eq_lem_426
    have sumDef_264 : (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) • KaehlerDifferential.D k K 𝓑.t⁻¹ =
        𝓑.s ⟨l, j⟩ • KaehlerDifferential.D k K 𝓑.t := by
      rw [Derivation.leibniz_inv, smul_smul]
      congr 1
      field_simp
    rw [← sumDef_264]
    refine (deriv_eq_lem_426 inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hinf f hf
    have key := sum_eq_lem_1194 𝓑 ⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩
      (fun b => ⟨aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b,
        div_mem (matrix_linear_mem_lem_1568 _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    have hsum : ∑ b, aeval 𝓑.t⁻¹ (c b) * (𝓑.ω b / 𝓑.t ^ 𝓑.d b) =
        ∑ b, aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b * 𝓑.ω b :=
      Finset.sum_congr rfl fun b _ => by ring
    have hs : -𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩ = -𝓑.t ^ ((j : ℕ) + 2) * 𝓑.dual l := by
      rw [CombinatoricsGraphNs10.s]; ring
    rw [hsum, hs, key]
    obtain ⟨e, he⟩ : ∃ e, 𝓑.d l = e + ((j : ℕ) + 2) := ⟨_, (Nat.sub_add_cancel hj).symm⟩
    have zmodDef_48 : ((⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) *
        ⟨aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l,
          div_mem (matrix_linear_mem_lem_1568 _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) =
        (aeval 𝓑.t⁻¹ (-c l * X ^ e) : K) := by
      simp only [MulMemClass.coe_mul, map_mul, map_neg, aeval_X_pow, he, pow_add, inv_pow]
      field_simp
    rw [zmodDef_48]
    exact aeval_mem_adjoin_singleton k _

theorem finrank_mem_lem_8 [CharZero k] (val_fld_256 : WittSubspaceNs276) (h_mem_hyp_3848 : LinIndepSubmoduleBijStruct) (𝓑 : CombinatoricsGraphNs10 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    genus k K = ∑ l, (𝓑.d l - 1) := by
  rw [(h_mem_hyp_3848 k K 𝓑).2.2.2.1 (matrix_linear_prop_lem_10 val_fld_256 𝓑 hfin hinf)]
  simp [CombinatoricsGraphNs10.WittSubspaceNs16, Fintype.card_sigma]

theorem sum_prop_lem_18 (u : K) {m : ℕ} (b : Fin (m + 1) → K) (h0 : b 0 = 1)
    (hmul : ∀ l l', ∃ c : Fin (m + 1) → k[X], b l * b l' = ∑ a, aeval u (c a) * b a) (c : Fin (m + 1) → k[X]) :
    IsIntegral (Algebra.adjoin k {u}) (∑ l, aeval u (c l) * b l) := by
  let N : Submodule (Algebra.adjoin k {u}) K := Submodule.span _ (Set.range b)
  have hmem : ∀ c : Fin (m + 1) → k[X], ∑ l, aeval u (c l) * b l ∈ N := fun c =>
    Submodule.sum_mem _ fun l _ => by
      have := N.smul_mem (⟨aeval u (c l), aeval_mem_adjoin_singleton k u⟩ : Algebra.adjoin k {u})
        (Submodule.subset_span ⟨l, rfl⟩)
      simpa [Subalgebra.smul_def] using this
  have hle : N * N ≤ N := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := hmul l l'
    show b l * b l' ∈ N
    rw [hc]
    exact hmem c
  have h1 : (1 : K) ∈ N := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (N.toSubalgebra h1 fun x y hx hy => hle (Submodule.mul_mem_mul hx hy))
    (by rw [Submodule.toSubalgebra_toSubmodule]; exact Submodule.fg_span (Set.finite_range b)) _ (hmem c)

theorem sum_eq_lem_50 (𝓑 : CombinatoricsGraphNs10 k K) (l l' : Fin (𝓑.m + 1)) : ∃ c : Fin (𝓑.m + 1) → k[X],
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹ (c a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 𝓑.transcendental
  refine ⟨fun a => reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a), ?_⟩
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  have hle := 𝓑.nat_deg_ne_zero_fld l l' a h
  dsimp only
  rw [← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (by omega)]
  have deriv_coeff_nat_deg_le_lem_6 : 𝓑.t ^ 𝓑.d l * 𝓑.t ^ 𝓑.d l' = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [deriv_coeff_nat_deg_le_lem_6]
  field_simp

theorem core_arithmetic_iff_lem_858 (𝓑 : CombinatoricsGraphNs10 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (x : K) :
    x ∈ Arithmetic2.CoreArithmeticNs3454.IsAbsMemPred44 k K 𝓑.t ↔ ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l := by
  rw [Arithmetic2.CoreArithmeticNs3454.core_arithmetic_eq_lem_9718 k K]
  refine ⟨hfin x, ?_⟩
  rintro ⟨c, rfl⟩
  exact sum_prop_lem_18 _ _ 𝓑.prop_fld_1652 (fun l l' => ⟨𝓑.table l l', 𝓑.mul_eq l l'⟩) c

theorem sum_eq_lem_1144 (𝓑 : CombinatoricsGraphNs10 k K)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (x : K) :
    x ∈ Arithmetic2.CoreArithmeticNs3454.IsAbsMemPred44 k K 𝓑.t⁻¹ ↔
      ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  rw [Arithmetic2.CoreArithmeticNs3454.core_arithmetic_eq_lem_9718 k K]
  refine ⟨hinf x, ?_⟩
  rintro ⟨c, rfl⟩
  exact sum_prop_lem_18 _ _ (by simp [𝓑.prop_fld_1652, 𝓑.d_zero]) (sum_eq_lem_50 𝓑) c

theorem nat_deg_le_lem_148 {t : K} (ht : Transcendental k t) {p q : k[X]} {n d : ℕ}
    (h : aeval t p = t ^ n * aeval t⁻¹ q / t ^ d) : p.natDegree ≤ n - d := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have hE : (reflect q.natDegree q).natDegree ≤ q.natDegree := natDegree_reflect_le.trans (by simp)
  have hq : aeval t⁻¹ q * t ^ q.natDegree = aeval t (reflect q.natDegree q) := by
    have := artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 hE
    rwa [reflect_reflect] at this
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : p * X ^ (d + q.natDegree) = reflect q.natDegree q * X ^ n := by
    apply transcendental_iff_injective.1 ht
    simp only [map_mul, map_pow, aeval_X, ← hq, h, pow_add]
    field_simp
  by_cases hp : p = 0
  · simp [hp]
  have h1 := congrArg natDegree matrix_linear_eq_of_mvpoly_poly_lem_444
  have h2 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ n)
  rw [natDegree_mul_X_pow _ hp] at h1
  simp only [natDegree_X_pow] at h2
  omega

theorem matrix_linear_eq_lem_11236 (hRE : ArtinGaloisNs2778) (val_fld_256 : WittSubspaceNs276) (h_mem_hyp_3848 : LinIndepSubmoduleBijStruct) : FinrankSubmoduleStruct4 := by
  intro k K _ _ _ _ hC t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := hRE k K hC t ht
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 𝓑.transcendental
  refine ⟨∑ l, 𝓑.d l, fun n hn V hV => ?_⟩
  have hdn : ∀ l, 𝓑.d l ≤ n := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hn
  have hV' : ∀ f, f ∈ V ↔ (∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      ∃ c : Fin (𝓑.m + 1) → k[X], f / 𝓑.t ^ n = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
    intro f
    rw [hV, ← core_arithmetic_iff_lem_858 𝓑 hfin, ← sum_eq_lem_1144 𝓑 hinf]
    constructor
    · intro h
      refine ⟨fun O hO ht => (h O hO).resolve_right fun h' => h'.1 ht, fun O hO ht => ?_⟩
      rcases h O hO with h' | h'
      · rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem h' (pow_mem ht _)
      · exact h'.2
    · rintro ⟨h1, h2⟩ O hO
      by_cases ht : 𝓑.t ∈ O
      · exact Or.inl (h1 O hO ht)
      · exact Or.inr ⟨ht, h2 O hO ((O.mem_or_inv_mem _).resolve_left ht)⟩
  have hfd : ∀ N, FiniteDimensional k (degreeLT k N) := fun N =>
    LinearEquiv.finiteDimensional (degreeLTEquiv k N).symm
  let Φ : (∀ l : Fin (𝓑.m + 1), degreeLT k (n + 1 - 𝓑.d l)) →ₗ[k] K :=
    { toFun := fun c => ∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l
      map_add' := fun c c' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext l
    have := combinatorics_graph_le_lem_650 𝓑 (c := fun b => aeval 𝓑.t (c b : k[X])) (c' := fun _ => 0) (fun b => artin_galois_mem_of_mvpoly_poly_lem_90 _ _)
      (fun _ => zero_mem _) (by simp only [zero_mul, Finset.sum_const_zero]; exact hc) l
    apply Subtype.ext
    exact transcendental_iff_injective.1 𝓑.transcendental (by simpa using this)
  have hrange : V = LinearMap.range Φ := by
    ext f
    rw [hV', LinearMap.mem_range]
    constructor
    · rintro ⟨⟨c, rfl⟩, e, he⟩
      refine ⟨fun l => ⟨c l, ?_⟩, rfl⟩
      have matrix_linear_eq_lem_10524 := combinatorics_graph_le_lem_650 𝓑 (c := fun b => aeval 𝓑.t (c b))
        (c' := fun b => 𝓑.t ^ n * aeval 𝓑.t⁻¹ (e b) / 𝓑.t ^ 𝓑.d b) (fun b => artin_galois_mem_of_mvpoly_poly_lem_90 _ _)
        (fun b => div_mem (mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (matrix_linear_mem_lem_1568 _ _))
          (pow_mem (mem_adjoin_simple_self k _) _)) ?_ l
      · have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_148 𝓑.transcendental matrix_linear_eq_lem_10524
        have := hdn l
        rw [mem_degreeLT]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (c l).natDegree < n + 1 - 𝓑.d l))
      · have : ∑ b, aeval 𝓑.t (c b) * 𝓑.ω b = 𝓑.t ^ n * ((∑ b, aeval 𝓑.t (c b) * 𝓑.ω b) / 𝓑.t ^ n) := by
          field_simp
        rw [this, he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    · rintro ⟨c, rfl⟩
      refine ⟨⟨fun l => c l, rfl⟩, fun l => reflect (n - 𝓑.d l) (c l), ?_⟩
      show (∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l) / 𝓑.t ^ n = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc := (c l).2
      rw [mem_degreeLT] at hc
      have IsPolyCoeffNatDegLePred6 : (c l : k[X]).natDegree ≤ n - 𝓑.d l := by
        by_cases h0 : (c l : k[X]) = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at hc
          have : (c l : k[X]).natDegree < n + 1 - 𝓑.d l := by exact_mod_cast hc
          omega
      rw [← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 IsPolyCoeffNatDegLePred6]
      have hp : 𝓑.t ^ n = 𝓑.t ^ (n - 𝓑.d l) * 𝓑.t ^ 𝓑.d l := by rw [← pow_add, Nat.sub_add_cancel (hdn l)]
      rw [hp]
      field_simp
  have hdim : ∀ N, finrank k (degreeLT k N) = N := fun N => by
    rw [(degreeLTEquiv k N).finrank_eq, Module.finrank_fin_fun]
  have hm : finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [finrank_mem_lem_8 val_fld_256 h_mem_hyp_3848 𝓑 hfin hinf, hm, hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp only [hdim]
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ, 𝓑.d_zero]
  have h1 : ∀ i : Fin 𝓑.m, n + 1 - 𝓑.d i.succ + (𝓑.d i.succ - 1) = n := fun i => by
    have := 𝓑.d_pos i.succ (Fin.succ_ne_zero _)
    have := hdn i.succ
    omega
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, tsub_zero]
  ring

theorem artin_galois_mem_of_ideal_lem_2 {t z : K} (ht : Transcendental k t) (hz : z ∈ k⟮t⟯) (ha : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hz
  by_cases hQ : aeval t Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have h_ne_zero_hyp_604 : Q ≠ 0 := by rintro rfl; simp at hQ
  have : FiniteDimensional k k⟮aeval t P / aeval t Q⟯ := adjoin.finiteDimensional ha.isIntegral
  let H : (k⟮aeval t P / aeval t Q⟯)[X] := P.map (algebraMap k _) -
    C (AdjoinSimple.gen k (aeval t P / aeval t Q)) * Q.map (algebraMap k _)
  have hH : aeval t H = 0 := by
    simp only [H, map_sub, map_mul, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen]
    field_simp
    ring
  by_cases h_ne_zero_hyp_280 : H = 0
  · obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! h
      exact h_ne_zero_hyp_604 (Polynomial.ext fun i => by simp [h i])
    have := congrArg (fun p => algebraMap _ K (p.coeff i)) h_ne_zero_hyp_280
    simp only [H, coeff_sub, coeff_C_mul, coeff_map, map_sub, map_mul, AdjoinSimple.algebraMap_gen,
      coeff_zero, map_zero] at this
    refine ⟨P.coeff i / Q.coeff i, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    have hi' : algebraMap k K (Q.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀, sub_eq_zero.1 this, mul_div_cancel_right₀ _ hi']
  · exact absurd (IsAlgebraic.restrictScalars k (⟨H, h_ne_zero_hyp_280, hH⟩ : IsAlgebraic _ t)) ht

theorem matrix_linear_eq_zero_of_nat_deg_lem_4 {f P Q : k[X]} {γ : k} (hf : Squarefree f) (IsPolyCoeffNatDegLePred6 : 0 < f.natDegree)
    (h : P ^ 2 * f = C γ * Q ^ 2) : P = 0 := by
  classical
  by_contra hP
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
  have hQ : Q ≠ 0 := by rintro rfl; simp [hP, core_arithmetic_eq_zero_lem_46] at h
  have hg : gcd P Q ≠ 0 := fun h0 => hQ ((gcd_eq_zero_iff P Q).1 h0).2
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
  have h_tot_deg_le_hyp_60 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have h_eq_hyp_8364 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  set P' := P / gcd P Q
  set Q' := Q / gcd P Q
  have h' : P' ^ 2 * f = C γ * Q' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have h2 : (gcd P Q * P') ^ 2 * f = C γ * (gcd P Q * Q') ^ 2 := by rw [h_tot_deg_le_hyp_60, h_eq_hyp_8364]; exact h
    linear_combination h2
  have hdvd : Q' ^ 2 ∣ f * P' ^ 2 := ⟨C γ, by rw [mul_comm f, h']; ring⟩
  have hunit := hf Q' (by rw [← sq]; exact hcop.symm.pow.dvd_of_dvd_mul_right hdvd)
  have hP' : P' ≠ 0 := by rintro hz; rw [hz, mul_zero] at h_tot_deg_le_hyp_60; exact hP h_tot_deg_le_hyp_60.symm
  have h1 := congrArg natDegree h'
  rw [natDegree_mul (pow_ne_zero 2 hP') core_arithmetic_eq_zero_lem_46, natDegree_pow] at h1
  have h2 : (C γ * Q' ^ 2).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ((isUnit_C.2 (Ne.isUnit fun hγ => by simp [hγ, hP', core_arithmetic_eq_zero_lem_46] at h')).mul (hunit.pow 2))
  omega

theorem matrix_linear_eq_lem_4390 (hRE : ArtinGaloisNs2778) (val_fld_256 : WittSubspaceNs276) (h_mem_hyp_3848 : LinIndepSubmoduleBijStruct) : NatDegStruct12 := by
  intro k K _ _ _ _ f t y polynomial_rings_eq_of_mvpoly_poly_lem_1140 IsPolyCoeffNatDegLePred6 hM
  have ht := hM.transcendental
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
  have h2K : (2 : K) ≠ 0 := by
    have := (algebraMap k K).injective.ne (two_ne_zero (α := k))
    rwa [map_ofNat, map_zero] at this
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have h2 : finrank k⟮t⟯ K = 2 := by rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  have hy : y ∉ k⟮t⟯ := by
    intro hyL
    have hle : k⟮t, y⟯ ≤ k⟮t⟯ := by
      rw [adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · exact hyL
    rw [hM.adjoin_eq, top_le_iff] at hle
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 hle
    omega
  have hind : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → a + b * y = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb h
    by_cases polynomial_rings_eq_lem_496 : b = 0
    · subst polynomial_rings_eq_lem_496
      simpa using h
    refine absurd ?_ hy
    rw [show y = -a / b by field_simp; linear_combination h]
    exact div_mem (neg_mem ha) hb
  let complexAnalyticDef_48 : Basis (Fin 2) k⟮t⟯ K := basisOfLinearIndependentOfCardEqFinrank (b := ![1, y])
    (LinearIndependent.pair_iff.2 fun s u h => by
      have := hind s u s.2 u.2 (by simpa [Algebra.smul_def] using h)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩) (by simp [h2])
  have polynomial_rings_eq_lem_496 : complexAnalyticDef_48 0 = 1 := by simp [complexAnalyticDef_48]
  have hb1 : complexAnalyticDef_48 1 = y := by simp [complexAnalyticDef_48]
  have h_step_hyp_17550 : ∀ x : K, ∃ a ∈ k⟮t⟯, ∃ b ∈ k⟮t⟯, x = a + b * y := by
    intro x
    refine ⟨_, (complexAnalyticDef_48.repr x 0).2, _, (complexAnalyticDef_48.repr x 1).2, ?_⟩
    conv_lhs => rw [← complexAnalyticDef_48.sum_repr x]
    simp [Fin.sum_univ_two, polynomial_rings_eq_lem_496, hb1, Algebra.smul_def]
  have h_step_hyp_42242 : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [Algebra.trace_eq_matrix_trace complexAnalyticDef_48, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, polynomial_rings_eq_lem_496, hb1, mul_one]
    have e1 : y * y = (⟨aeval t f, artin_galois_mem_of_mvpoly_poly_lem_90 t f⟩ : k⟮t⟯) • complexAnalyticDef_48 0 := by
      rw [polynomial_rings_eq_lem_496, ← sq, witt_subspace_prop_of_mvpoly_poly_lem_138, Algebra.smul_def, mul_one]
      rfl
    rw [e1, ← hb1, complexAnalyticDef_48.repr_self, LinearEquiv.map_smul, complexAnalyticDef_48.repr_self]
    simp
  have htrace : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → (Algebra.trace k⟮t⟯ K (a + b * y) : K) = 2 * a := by
    intro a b ha hb
    have e : a + b * y = algebraMap k⟮t⟯ K ⟨a, ha⟩ + (⟨b, hb⟩ : k⟮t⟯) • y := by
      rw [Algebra.smul_def]
      rfl
    rw [e, map_add, LinearMap.map_smul, h_step_hyp_42242, smul_zero, add_zero, Algebra.trace_algebraMap, h2]
    simp
  have hclosed : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := h_step_hyp_17550 x
    have matrix_linear_mem_lem_1702 : IsIntegral k (2 * a) := by
      rw [← htrace a b ha hb]
      exact (Algebra.isIntegral_trace (L := k⟮t⟯) hx.isIntegral).algebraMap
    have ha' : IsIntegral k a := by
      have := matrix_linear_mem_lem_1702.mul (isIntegral_algebraMap (x := (2⁻¹ : k)) (A := K))
      rwa [map_inv₀, map_ofNat, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2K, one_mul] at this
    obtain ⟨α, rfl⟩ := artin_galois_mem_of_ideal_lem_2 ht ha ha'.isAlgebraic
    have hby : IsIntegral k (b * y) := by
      have := hx.isIntegral.sub (isIntegral_algebraMap (x := α) (A := K))
      rwa [add_sub_cancel_left] at this
    have hsq : IsIntegral k (b ^ 2 * aeval t f) := by
      have := hby.pow 2
      rwa [mul_pow, witt_subspace_prop_of_mvpoly_poly_lem_138] at this
    obtain ⟨γ, hγ⟩ := artin_galois_mem_of_ideal_lem_2 ht (mul_mem (pow_mem hb 2) (artin_galois_mem_of_mvpoly_poly_lem_90 t f)) hsq.isAlgebraic
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hb
    by_cases hQ : aeval t Q = 0
    · exact ⟨α, by simp [hQ]⟩
    have hP : P = 0 := by
      refine matrix_linear_eq_zero_of_nat_deg_lem_4 polynomial_rings_eq_of_mvpoly_poly_lem_1140 IsPolyCoeffNatDegLePred6 (γ := γ) (Q := Q) (transcendental_iff_injective.1 ht ?_)
      simp only [map_mul, map_pow, aeval_C]
      rw [hγ]
      field_simp
    exact ⟨α, by simp [hP]⟩
  have hC : MatrixLinearNs232 k K := ⟨⟨t, ht, inferInstance⟩, hclosed⟩
  refine ⟨hC, ?_⟩
  obtain ⟨𝓑, h_finite_hyp_156, hfin, hinf⟩ := hRE k K hC t ht
  subst h_finite_hyp_156
  rw [finrank_mem_lem_8 val_fld_256 h_mem_hyp_3848 𝓑 hfin hinf]
  have hm : 𝓑.m + 1 = 2 := by rw [← h2, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  let core_arithmetic_le_lem_4728 : Fin (𝓑.m + 1) := ⟨1, by omega⟩
  have hi1 : core_arithmetic_le_lem_4728 ≠ 0 := by simp [core_arithmetic_le_lem_4728, Fin.ext_iff]
  have core_arithmetic_eq_lem_7230 : ∀ l : Fin (𝓑.m + 1), l ≠ 0 ∧ l ≠ core_arithmetic_le_lem_4728 → False := fun l ⟨h0, h1⟩ => by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, core_arithmetic_le_lem_4728] at h0 h1
    omega
  have hsum : ∀ F : Fin (𝓑.m + 1) → K, ∑ l, F l = F 0 + F core_arithmetic_le_lem_4728 := fun F =>
    Fintype.sum_eq_add 0 core_arithmetic_le_lem_4728 hi1.symm fun l hl => (core_arithmetic_eq_lem_7230 l hl).elim
  rw [Fintype.sum_eq_add 0 core_arithmetic_le_lem_4728 hi1.symm fun l hl => (core_arithmetic_eq_lem_7230 l hl).elim, 𝓑.d_zero]
  obtain ⟨α, hα, c, hc, hω⟩ := h_step_hyp_17550 (𝓑.ω core_arithmetic_le_lem_4728)
  have hα0 : α = 0 := by
    have := htrace α c hα hc
    rw [← hω, 𝓑.prod_mem_lem_156 core_arithmetic_le_lem_4728 hi1] at this
    simp at this
    exact this.resolve_left h2K
  rw [hα0, zero_add] at hω
  have h_step_hyp_7018 : IsIntegral (Algebra.adjoin k {𝓑.t}) y := IsIntegral.of_pow two_pos (by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
    exact isIntegral_algebraMap (x := (⟨aeval 𝓑.t f, aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t})))
  obtain ⟨p, hp⟩ := hfin y h_step_hyp_7018
  rw [hsum, 𝓑.prop_fld_1652, hω] at hp
  have h_step_hyp_37394 : aeval 𝓑.t (p core_arithmetic_le_lem_4728) * c = 1 := sub_eq_zero.1 (hind (aeval 𝓑.t (p 0)) (aeval 𝓑.t (p core_arithmetic_le_lem_4728) * c - 1)
    (artin_galois_mem_of_mvpoly_poly_lem_90 _ _) (sub_mem (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ _) hc) (one_mem _)) (by linear_combination -hp)).2
  have h_exists_hyp_210 := 𝓑.mul_eq core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728
  rw [hsum, 𝓑.prop_fld_1652, hω] at h_exists_hyp_210
  have val_fld_2864 : aeval 𝓑.t (𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0) = c ^ 2 * aeval 𝓑.t f := (sub_eq_zero.1 (hind
    (aeval 𝓑.t (𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0) - c ^ 2 * aeval 𝓑.t f) (aeval 𝓑.t (𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728) * c)
    (sub_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ _) (mul_mem (pow_mem hc 2) (artin_galois_mem_of_mvpoly_poly_lem_90 _ _))) (mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ _) hc)
    (by linear_combination -h_exists_hyp_210 + c ^ 2 * witt_subspace_prop_of_mvpoly_poly_lem_138)).1)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0 * p core_arithmetic_le_lem_4728 ^ 2 = f := by
    apply transcendental_iff_injective.1 𝓑.transcendental
    simp only [map_mul, map_pow]
    rw [val_fld_2864]
    linear_combination aeval 𝓑.t f * (aeval 𝓑.t (p core_arithmetic_le_lem_4728) * c + 1) * h_step_hyp_37394
  have hunit : IsUnit (p core_arithmetic_le_lem_4728) := polynomial_rings_eq_of_mvpoly_poly_lem_1140 _ ⟨𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0, by rw [← matrix_linear_eq_of_mvpoly_poly_lem_444]; ring⟩
  have h_nat_deg_eq_zero_hyp_2 : (p core_arithmetic_le_lem_4728).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have h_ne_zero_hyp_1788 : 𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at matrix_linear_eq_of_mvpoly_poly_lem_444
    exact core_arithmetic_eq_zero_lem_46 matrix_linear_eq_of_mvpoly_poly_lem_444.symm
  have h_nat_deg_eq_hyp_40 : (𝓑.table core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0).natDegree = f.natDegree := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_444, natDegree_mul h_ne_zero_hyp_1788 (pow_ne_zero _ hunit.ne_zero), natDegree_pow, h_nat_deg_eq_zero_hyp_2]
    simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : f.natDegree ≤ 𝓑.d core_arithmetic_le_lem_4728 + 𝓑.d core_arithmetic_le_lem_4728 := by
    have := 𝓑.nat_deg_ne_zero_fld core_arithmetic_le_lem_4728 core_arithmetic_le_lem_4728 0 h_ne_zero_hyp_1788
    rw [𝓑.d_zero] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, p core_arithmetic_le_lem_4728 = C κ := ⟨_, eq_C_of_natDegree_eq_zero h_nat_deg_eq_zero_hyp_2⟩
  rw [hκ, aeval_C] at h_step_hyp_37394
  have h_le_hyp_5262 : κ ≠ 0 := by rintro rfl; simp [hκ] at hunit
  set e := (f.natDegree + 1) / 2 with he
  have hz : (y / 𝓑.t ^ e) ^ 2 = aeval 𝓑.t⁻¹ (reflect (2 * e) f) := by
    rw [div_pow, witt_subspace_prop_of_mvpoly_poly_lem_138, ← artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318 (show f.natDegree ≤ 2 * e by omega), ← pow_mul, mul_comm e 2,
      mul_div_cancel_right₀ _ (pow_ne_zero _ matrix_linear_exists_lem_1318)]
  have hzint : IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (y / 𝓑.t ^ e) := IsIntegral.of_pow two_pos (by
    rw [hz]
    exact isIntegral_algebraMap
      (x := (⟨aeval 𝓑.t⁻¹ (reflect (2 * e) f), aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t⁻¹})))
  obtain ⟨q, hq⟩ := hinf _ hzint
  rw [hsum, 𝓑.prop_fld_1652, 𝓑.d_zero, hω] at hq
  have hrel := sub_eq_zero.1 (hind (-aeval 𝓑.t⁻¹ (q 0))
    ((𝓑.t ^ e)⁻¹ - aeval 𝓑.t⁻¹ (q core_arithmetic_le_lem_4728) * c / 𝓑.t ^ 𝓑.d core_arithmetic_le_lem_4728)
    (neg_mem (matrix_linear_mem_lem_1568 _ _)) (sub_mem (inv_mem (pow_mem (mem_adjoin_simple_self k _) _))
      (div_mem (mul_mem (matrix_linear_mem_lem_1568 _ _) hc) (pow_mem (mem_adjoin_simple_self k _) _)))
    (by linear_combination hq)).2
  rw [eq_div_iff (pow_ne_zero _ matrix_linear_exists_lem_1318), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ matrix_linear_exists_lem_1318)] at hrel
  have mvpoly_poly_ideal_exists_lem_42 := nat_deg_le_lem_148 (p := C κ * X ^ 𝓑.d core_arithmetic_le_lem_4728) (q := q core_arithmetic_le_lem_4728) (n := e) (d := 0) 𝓑.transcendental (by
    simp only [map_mul, aeval_C, map_pow, aeval_X, pow_zero, div_one]
    linear_combination algebraMap k K κ * hrel + 𝓑.t ^ e * aeval 𝓑.t⁻¹ (q core_arithmetic_le_lem_4728) * h_step_hyp_37394)
  rw [natDegree_C_mul_X_pow _ _ h_le_hyp_5262] at mvpoly_poly_ideal_exists_lem_42
  omega

end MatrixLinearNs204

open MatrixLinearNs204 in
theorem matrix_linear_eq_lem_8142 : MatrixLinearNs204 := fun hRE val_fld_256 h_mem_hyp_3848 =>
  ⟨matrix_linear_eq_lem_4390 hRE val_fld_256 h_mem_hyp_3848, matrix_linear_eq_lem_11236 hRE val_fld_256 h_mem_hyp_3848⟩
end Corollaries.Curves
