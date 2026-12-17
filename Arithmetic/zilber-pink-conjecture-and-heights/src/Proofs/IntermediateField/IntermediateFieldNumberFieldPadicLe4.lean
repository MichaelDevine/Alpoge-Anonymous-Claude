import Proofs.NumberField.NumberFieldPolyMatrixLe15
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
open Filter Topology
variable {S : aux_sym_10109}
theorem le_of_prime_log_lem_2 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_5655 : F.AuxNs5713) (aux_sym_4537 : matrixSubmoduleSubmonoidDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_7536 : primeDef_80) (aux_sym_5615 : auxDef_11148) (aux_sym_7331 : complexDef_296)
    (h_step_26993 : Ext S → primeDef_152 S) (x : Ext S) (rk : primeDef_49 S) {D U₀} (s : Top.AuxNs3660 D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (aux_sym_7269 : ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y) {c c' ζ} (_ : c' ≤ aux_sym_6930) (aux_sym_3262 : aux_sym_4729.AuxNs5718.auxDef_2196 S D r₀ c c' ζ) (aux_sym_1573 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2140 S D c)
    (id : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10694 D c) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, aux_sym_3262⟩ := aux_sym_3262
  obtain ⟨c₁, _, aux_sym_1573⟩ := aux_sym_1573
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, aux_sym_6612, r1, aux_sym_1573⟩ := aux_sym_1573 y k η hi hh
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i aux_sym_6691 aux_sym_9087 aux_sym_5404 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (aux_sym_4811 aux_sym_9368 r1 ((Real.log_le_self (by positivity)).trans (aux_sym_7853 aux_sym_9368 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -, ce, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (R := R) (by omega) mk).1 m) (by omega)
    (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2 _ hz) (aux_sym_1573 p w (mt (·.mul_right _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2)) (aux_sym_9087 ▸ mk)
  obtain ⟨θ, e1, e2, aux_sym_7858, ⟨N, n1, j, aux_sym_6544⟩, N', aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := ce x.ar.1
  obtain ⟨aux_sym_1305, -, d1, d2, ⟨_, -, d3⟩, -⟩ := aux_sym_3262.frob
  have aux_sym_403 : aux_sym_4062 δ *ᵥ z = z := aux_lem_31391 (W := (aux_sym_4062 δ).mulVecLin.eqLocus .id).2 (fun a h => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (d2 a h))) aux_sym_3262.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z aux_sym_3262.tor.1.1 θ N N' (p ^ j) aux_sym_7858.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aux_mem_lem_1247 (Rat.castHom ℝ) e1) ((aux_lem_29620 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) aux_sym_403)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_52353 D).1 𝔱 δ (Submodule.ext fun b =>
      aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) aux_sym_6544 aux_sym_9071 aux_sym_9878
  have t := aux_sym_7536 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W', -, aux_sym_4648, h_step_39768, aux_sym_2875, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o aux_sym_6360 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast aux_le_lem_5854 (aux_sym_4811 p2 (aux_sym_4811 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast aux_sym_1186))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := t l o
  have u := aux_sym_3055.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {aux_sym_9701 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_6235, rfl⟩ := ne_zero_of_log_lem log aux_sym_6360 (mul_pos c0 aux_sym_1305)
    rw [← aux_eq_lem_10227, aux_sym_8511]
    refine mem_of_subalgebra_lem_12 ?_ _ (aux_mem_lem_1247 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l _)).2 a h_step_6235).1 q))
    rintro _ rfl
    refine ⟨aux_sym_9701 δ ^ f, pow_mem (aux_mem_lem_1247 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← eq_of_ring_hom_prime_lem_2 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map aux_sym_9490 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => aux_sym_7331 D U y _ (aux_sym_5615 D U y ex.1).1 (iff_of_complex_lem_50.2 (Submodule.span_mono (Set.image_mono (aux_lem_6213 aux_sym_5655 ex.1 ex.2.1))
    (iff_of_complex_lem_50.1 (aux_iff_lem_794.2 (aux_mem_lem_1918 (aux_decl_445 (aux_decl_43 R mk) (x.aux_sym_3262.2.2.2.2.1 D σ y γ _ mk (aux_lem_32166 hi.1)) v.κ) (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).2 a aux_sym_6360).1)))))) (complex_of_poly_aeval_lem_2 (sep.map (f := Rat.castHom ℂ)) ((aeval_eq_of_poly_lem_10 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (complex_le_of_log_lem aux_sym_4537 log h_step_52353 v e (fun τ => h_step_26993 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) aux_sym_6360 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := mem_of_subalgebra_lem_12 (W := W.map v.κ) (𝒜 := aux_sym_299 D (aux_sym_9701 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (aux_sym_8630 v.κ aux_sym_2416 ω h).symm⟩]) π m
    have := (aux_sym_8736.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (aux_sym_3055.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (aux_sym_3055.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 aux_sym_3055.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 aux_sym_1305) o
  rw [← pow_mul] at h
  rw [← eq_of_log_lem_2 i aux_sym_4826 log (show σ ∈ K R (3 ^ 2) from top.1) e o', aux_eq_lem_14260 i h_step_52353 aux_sym_4648 h_step_39768 aux_sym_2875 e, ← aux_eq_lem_14260 v.κ h_step_52353 aux_sym_3055 aux_sym_2416 aux_sym_9490 e]
  obtain ⟨a', q, q0, h_step_6235, e'⟩ := ne_zero_of_log_lem log aux_sym_6360 o'
  refine aux_le_lem_4845 D.mem (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ (Algebra.adjoin_le ?_ (mem_of_log_lem log h h_step_6235))) (aux_lem_29620 _ (aux_sym_5702 R l _).1.2)
    ((aux_sym_5702 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', aux_sym_8511]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end aux_sym_6671.aux_sym_3065.B
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
variable {S : aux_sym_10109}
theorem le_of_prime_log_lem_3 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_2275 : linearMapComplexDef_21) (aux_sym_5923 : primeNormDef_6) (log : auxDef_13449) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_5615 : auxDef_11148) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (ty : finrankSubmoduleLinearMapDef_2) {D U₀}
    (gen : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_12718 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ aux_sym_6930) (r2 : 2 < r₀) (aux_sym_7269 : ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y)
    {c c' mm} (_ : c' ≤ aux_sym_6930) (aux_sym_3262 : aux_sym_4729.AuxNs5718.primeDef_32 S D r₀ c c' mm) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_315 S D U₀ mm c r₀ := by
  obtain ⟨-, aux_sym_3262⟩ := aux_sym_3262
  obtain ⟨b, _, aux_sym_10007⟩ := gen
  obtain ⟨w⟩ := (aux_sym_3843 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.aux_sym_3986.1).1
  obtain ⟨g1, ⟨N, n1, aux_sym_6544⟩, -⟩ := aux_sym_10007 y U t B g m
  have n0 := aux_sym_6544.1
  obtain ⟨r, k₁, _, aux_sym_6612, aux_sym_8942, aux_sym_3939, aux_sym_6987, h⟩ := aux_sym_3262 y k η _ t ((B + 1) * N) (aux_sym_7269 y i.1 hy) i o g1 (aux_lem_23574 (by positivity) (B + 1) (by simp) fun a =>
    (aux_sym_6544.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [aux_sym_7755], h⟩) fun j => (g.aux_sym_6069.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have aux_sym_5940 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_9368 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    aux_le_lem_5854 (le_of_eq_of_le (by push_cast; ring) (aux_sym_4811 (aux_sym_9368 p q) (aux_decl_233 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (aux_le_lem_4120 (aux_sym_9368 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (aux_le_lem_5854 (aux_decl_233 (a := B + 2) (by simp only [X]; linarith)) b))
        (aux_decl_233 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := aux_sym_9368 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, aux_sym_1149 x0 aux_sym_6612 (by omega) (aux_sym_8942.trans h0) (log_le_lem_88 x0 _), inferInstance,
    aux_sym_3939.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_step_21356 k₁).2 q O σ p fun e => n ((aux_sym_6987 q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn aux_sym_7974 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (aux_sym_5702 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ aux_iff_lem_440.1 σ.2 a (l j)) (e ▸ hγ)
    ((aux_iff_lem_1104 (by omega) hγ).1 cn) (aux_sym_5923 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (complex_iff_of_ring_hom_lem_5 w.κ).1 (aux_decl_305 aux_sym_2275 aux_sym_5615 g m ((aux_sym_7974.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.aux_sym_3986.1)
        ((complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 hA p)) ((complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 hA q)) (eq_of_ring_hom_complex_lem_74 w.κ (aux_sym_7755 t) ▸ (complex_iff_of_ring_hom_lem_5 _).2 p') (eq_of_ring_hom_complex_lem_74 w.κ (aux_sym_7755 t) ▸ (complex_iff_of_ring_hom_lem_5 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨aux_lt_lem_149 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (aux_sym_9368 p p.cast_nonneg)) (by omega))⟩
end aux_sym_6671.aux_sym_3065.aux_sym_6115
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_sym_3742 aux_sym_6326)
theorem aux_le_lem_1390 {D : AuxStruct54} {c : ℕ} (h : aux_sym_4729.AuxNs4961.auxDef_8190 D c) : ∀ {C : D.AuxNs171} {y V t p} {v : AuxNs5604 p} {E x w 𝔱 δ₀}, N.auxDef_5209 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aux_sym_251 D V ⊔ D.aux_sym_5619 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ aux_sym_3156 D 𝔱 N z f d := fun ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => aux_iff_lem_1823.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
end aux_sym_6671.aux_sym_3065.aux_sym_2249
namespace aux_sym_6671.aux_sym_3065.aux_sym_3631
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Finset
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 AuxNs34)
open E (aux_sym_274)
open aux_sym_2639 (aux_sym_8252 aux_sym_5717 aux_sym_9275 aux_sym_251)
open aux_sym_6929 (aux_sym_7730 aux_sym_5566 aux_sym_9710 aux_sym_8265 aux_sym_9587)
open aux_sym_6929.Ab (aux_sym_4730)
open A (aux_sym_8874 norm_le_lem_24 aux_sym_6326 aux_sym_3742 aux_decl_65 norm_iff_lem_30)
open aux_sym_2249 (aux_sym_5690 norm_le_lem_229 norm_le_lem_183 aux_sym_6996)
theorem aux_eq_lem_9897 {G : Type} [Group G] (u x : G) (k : ℕ) : (u⁻¹ * x * u) ^ k = u⁻¹ * x ^ k * u := by
  simpa using conj_pow (a := u⁻¹) (b := x) (i := k)
theorem aux_lem_19080 {n : ℕ} {A : aux_sym_5046 n ℚ} {b : aux_sym_3583 n ℚ} (h : A *ᵥ b = b) (k : ℕ) : A ^ k *ᵥ b = b := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ, ← mulVec_mulVec, h, i]
theorem le_of_det_lem_6 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_6407 : detNormExpDef) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (S : aux_sym_10109) (aux_sym_6198 : aux_sym_2639.submodulePrimeCoprimeDef) (ty : aux_sym_2639.finrankSubmoduleLinearMapDef_2) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930)
    (hk : (aux_sym_9261 D.L ℤ).det.natAbs ≤ aux_sym_6930) (ta : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_8190 D c) {mm : ℕ} (aux_sym_2003 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_10139 D mm c) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_506 S D mm c := by
  classical
  obtain ⟨c₁, _, ta⟩ := ta
  obtain ⟨c₂, _, aux_sym_2003⟩ := aux_sym_2003
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = (2 * D.n + 3).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  refine ⟨c₁ + (c₁ + 2) * c₂ + 1 + c₀ + 2 * D.n, by subst hc; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun k y R U t B _ G p v σ E x w 𝔱 δ₀ aux_sym_4233 h => ?_⟩
  obtain ⟨-, N₀, z, f, d₁, n0, ta⟩ := aux_sym_2249.aux_le_lem_1390 ta h.aux_sym_6542
  have nm := (aux_sym_2249.N.aux_eq_lem_157 st G h.aux_sym_6542).2 _ ((ta.ker _).1.2 (aux_sym_6513 _))
  obtain ⟨aux_sym_838, r₀, γ, c, e', δ, mk, h_step_24051, ⟨mp, aux_sym_1771⟩, aux_sym_6786⟩ := h
  rw [aux_sym_4233] at mk
  obtain ⟨d₂, d2, d3, aux_sym_2003⟩ := aux_sym_2003 𝔱 x _ z f d₁ h_step_24051.tor.1 ta mp
  obtain ⟨N₁, n1, aux_sym_9054⟩ := G.aux_sym_3986.2
  obtain ⟨tg, ce, -⟩ := st D U y G.aux_sym_3986.1.1
  have aux_sym_7367 : ∀ M, AuxNs34 p M → aux_sym_9587 (w M) ∈ aux_sym_4730 D := fun M q => ((aux_lem_8125 D 3).2 _ (((aux_lem_8125 D 3).1 _).1 (h_step_24051.aux_sym_6375 M q).1).1).2.2
  have h1 : ∀ M, AuxNs34 p M → ∀ a ∈ aux_sym_251 D U, aux_sym_3395 (w M).1 *ᵥ a ∈ aux_sym_251 D U := fun M q => by
    rw [← ((aux_sym_10007 D).choose_spec y U t B G (ty D U y G.aux_sym_3986.1).1).2.2.1]
    refine (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (aux_sym_6786.2.2.1 M q).2 a i, _, (aux_sym_6786.2.2.1 M q).2 b j, aux_sym_10576.aux_sym_1028 (aux_sym_7367 M q).1 a b⟩
  obtain ⟨𝒢, hG⟩ : ∃ 𝒢 : Submonoid (aux_sym_5566 D.n), ∀ g, g ∈ 𝒢 ↔ g ∈ aux_sym_4730 D ∧ g.1 *ᵥ aux_sym_7755 t = aux_sym_7755 t :=
    ⟨⟨⟨{g | g ∈ aux_sym_4730 D ∧ g.1 *ᵥ aux_sym_7755 t = aux_sym_7755 t}, fun a b => ⟨mul_mem a.1 b.1, by rw [Units.val_mul, ← mulVec_mulVec, b.2, a.2]⟩⟩,
      one_mem _, one_mulVec _⟩, fun _ => Iff.rfl⟩
  obtain ⟨𝔅, hB⟩ : ∃ 𝔅 : Set aux_sym_7730, ∀ l, l ∈ 𝔅 ↔ ¬ l.1 ∣ d₁ * d₂ * N₁ * c₀ * p ∧ ∃ W, aux_sym_1633 p w W ∧
    ¬ aux_sym_3505 (2 * D.n) (aux_sym_1211 l (aux_sym_251 D U)) ((aux_sym_1211 l 𝔱).map W.mulVecLin) (R.ϱ l σ) := ⟨_, fun _ => Iff.rfl⟩
  have aux_sym_7269 : ∀ l ∈ 𝔅, 2 * D.n + 3 < l.1 ∧ l.1 ≠ p := fun l m => ⟨not_le.1 fun a => ((hB l).1 m).1
    (((hc ▸ (l.2.dvd_factorial.2 a).mul_right _ : l.1 ∣ c₀).mul_left _).mul_right _), fun a => ((hB l).1 m).1 (a ▸ dvd_mul_left _ _)⟩
  have key : ∀ l ∈ 𝔅, ∀ M : ℕ, 0 < M → M.Coprime l → ∃ u : aux_sym_9710 D.n l, (aux_sym_5777 u ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, u⁻¹ * aux_sym_8265 l α ∈ aux_sym_2706 D.n l ∧
        ∀ l' : aux_sym_7730, l' ≠ l → aux_sym_8265 l' α ∈ aux_sym_2706 D.n l' ∧ ‖(aux_sym_8265 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) ∧
      (∃ s ∈ aux_sym_4730 D, ∃ (q : ℕ) (A : _), (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ q.Coprime (l * M) ∧ aux_sym_10647 q s.1 ∧ (q : ℚ) • (s.1 - 1) = (M : ℚ) • aux_sym_3395 A ∧
        s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 z)} ∧ ¬ ‖(u⁻¹ * aux_sym_8265 l (s ^ mm) * u).1‖ ≤ 1) ∧ ∀ N, AuxNs34 p N → l.1 ^ (2 * D.n) ∣ N →
      ‖u⁻¹.1 * ((aux_sym_8265 l (aux_sym_9587 (w N)))⁻¹.1 * aux_sym_274 (aux_sym_3395 (γ N)) * (aux_sym_8265 l (aux_sym_9587 (w N))).1) * u.1‖ ≤ 1 := fun l m M M0 aux_sym_3979 => by
    obtain ⟨nd, W, aux_sym_3055, aux_sym_1168⟩ := (hB l).1 m
    obtain ⟨W', h_step_32168, aux_sym_2416, -, -, aux_sym_9490⟩ := aux_sym_3262 D _ _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ aux_sym_838 mk h_step_24051 l (aux_sym_7269 l m).2
    obtain rfl := aux_eq_lem_3732 aux_sym_3055 h_step_32168 v.hp.1 aux_sym_838 (aux_sym_7269 l m).2
    have aux_sym_4648 := aux_sym_2249.aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 (aux_sym_7269 l m).2 _ fun M q => aux_sym_2249.aux_mem_lem_355 (h1 M q)
    simp only [hc, l.2.dvd_mul, not_or] at nd
    obtain ⟨s, q, A, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, sj, aux_sym_2697⟩ := aux_sym_2003 l M nd.1.1.1.2 M0 aux_sym_3979
    obtain ⟨s, rfl⟩ := (isUnit_iff_isUnit_det s).2 aux_sym_9858.2.1.isUnit
    have aux_sym_6329 := aux_sym_2730.1 (show aux_sym_8265 l (s ^ mm) ∈ aux_sym_2706 D.n l by
      rw [map_pow]; exact pow_mem (aux_mem_lem_1321 aux_sym_9858 (l.2.coprime_iff_not_dvd.1 (aux_sym_7098.of_dvd_right (dvd_mul_right _ _)).symm)) mm)
    obtain ⟨π, pj⟩ := aux_sym_2249.aux_decl_188 (l := l) tg.1.2.1 aux_sym_9054 nd.1.1.2
    obtain ⟨r1, r2⟩ := R.lim σ γ mk l
    obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_6407 _ D.L l ⟨_, D.mem⟩ (by have := (aux_sym_7269 l m).1; omega) (by
        rw [← aux_eq_lem_6327 (Int.castRingHom ℚ_[l]), ← RingHom.map_det, eq_intCast]
        exact (Padic.norm_int_le_one _).antisymm (not_lt.1 fun a => nd.1.2.2 (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 a))))
      _ π _ (W⁻¹ * R.ϱ l σ * W) (aux_sym_8265 l (s ^ mm)).1 (aux_sym_2249.aux_sym_8463 ta nd.1.1.1.1) pj (aux_sym_2249.aux_mem_lem_855 nm) (aux_sym_2249.aux_lem_15787 (aux_sym_2249.aux_lem_15787 (aux_sym_2249.aux_lem_17792 aux_sym_2416) r1) aux_sym_2416)
      (norm_iff_lem_30.2 ⟨of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) (show D.Hom D (s ^ mm).1 from (aux_sym_4730 D).pow_mem (x := s) s1 mm).1, aux_sym_6329.1, _, (aux_sym_8265 l (s ^ mm)).mul_inv, aux_sym_6329.2⟩)
      (aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_2249.aux_le_lem_10121 (S := LinearMap.eqLocus (mulVecLin _) .id ⊓ LinearMap.eqLocus (mulVecLin _) .id) fun b a =>
        ⟨show (W⁻¹ * R.ϱ l σ * W) *ᵥ aux_sym_9275 b = aux_sym_9275 b by rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_9490 b a, mulVec_mulVec, (aux_sym_6996 aux_sym_2416.1.1).2, one_mulVec],
          (aux_sym_2249.aux_sym_3727 _ b).trans (congrArg aux_sym_9275 (aux_lem_19080 (s2 b a) mm))⟩) (aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_2697) fun a => aux_sym_1168 fun b q => by
        obtain ⟨⟨b, q'⟩, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (W.mulVecLin.restrict aux_sym_4648) from fun _ _ e =>
          Subtype.ext (mulVec_injective_iff_isUnit.2 aux_sym_2416.1.1 (congrArg Subtype.val e))) ⟨b, q⟩
        obtain rfl : W *ᵥ b = _ := congrArg Subtype.val e
        obtain ⟨b₀, aux_sym_8407, aux_sym_6691⟩ := a b q'
        refine ⟨W *ᵥ b₀, ⟨aux_sym_4648 _ aux_sym_8407.1, _, aux_sym_2249.aux_sym_2826 (l := l) ta ▸ aux_sym_8407.2, rfl⟩, ?_⟩
        rw [← mulVec_sub]
        refine (norm_le_lem_24 (norm_le_lem_183 aux_sym_2416).1 _).trans (aux_sym_6691.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_24 (norm_le_lem_183 aux_sym_2416).2 _)) (by positivity)))
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, (aux_sym_6996 aux_sym_2416.1.1).2, one_mulVec]
    obtain ⟨u, hu⟩ := aux_sym_619.isUnit_exp
    simp only [← hu, ← coe_units_inv, aux_sym_8874 zero_le_one, aux_sym_8874 (pow_nonneg l.1.cast_nonneg D.n)] at aux_sym_2634
    refine ⟨u, ⟨⟨aux_sym_2634.1, aux_sym_2634.2.1⟩, fun M M0 aux_sym_3979 => ?_⟩, ⟨s, s1, q, A, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, sj, aux_sym_2634.2.2.2⟩, fun N lv aux_sym_3308 => ?_⟩
    · have aux_sym_7933 : (0 : ℝ) < l.1 ^ D.n := pow_pos (Nat.cast_pos.2 l.2.pos) _
      obtain ⟨α, ⟨a1, ⟨j, a2⟩, i, A', a3⟩, aux_sym_6438, -, aux_sym_6135⟩ := aux_sym_6198 D _ y l M Z tg M0 aux_sym_3979 aux_sym_7014 aux_sym_619 _ (inv_pos.2 aux_sym_7933)
      obtain ⟨α, rfl⟩ := (isUnit_iff_isUnit_det α).2 a2.2.1.isUnit
      have nd : ∀ l' : aux_sym_7730, l' ≠ l → ∀ j, ¬ l'.1 ∣ l.1 ^ j := fun l' a j b =>
        a (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l'.2 l.2).1 (l'.2.dvd_of_dvd_pow b)))
      refine ⟨α, (hG α).2 ⟨a1, aux_sym_6438 _ (ce ▸ G.aux_sym_6069.1.1)⟩, aux_sym_3679 ?_, fun l' a => ⟨aux_mem_lem_1321 a2 (nd l' a j), aux_sym_8639 (by rwa [Nat.cast_pow]) (nd l' a i)⟩⟩
      rw [Units.val_mul, ← u.inv_mul, ← mul_sub, hu]
      exact (norm_mul_le_of_le aux_sym_2634.2.1 le_rfl).trans_lt ((lt_inv_mul_iff₀ aux_sym_7933).1 (by rw [mul_one]; exact (aux_sym_580 (inv_pos.2 aux_sym_7933)).2 aux_sym_6135))
    · obtain ⟨ω, o⟩ : ∃ ω, ω = aux_sym_8265 l (aux_sym_9587 (w N)) := ⟨_, rfl⟩
      have aux_sym_9003 : ‖ω.1‖ ≤ 1 ∧ ‖ω⁻¹.1‖ ≤ 1 ∧ ‖W - ω.1‖ ≤ ‖(N : ℚ_[l])‖ := o ▸ ⟨aux_sym_5690 _, aux_sym_5690 _, (aux_sym_8874 (norm_nonneg _)).1 (aux_sym_3055 N lv)⟩
      rw [← o, show ω⁻¹.1 * aux_sym_274 (aux_sym_3395 (γ N)) * ω.1 = W⁻¹ * R.ϱ l σ * W + ω⁻¹.1 * ((W - ω.1) * W⁻¹ * R.ϱ l σ * W - (R.ϱ l σ * (W - ω.1) +
        (R.ϱ l σ - aux_sym_274 (aux_sym_3395 (γ N))) * ω.1)) by
          simp only [sub_mul, mul_sub, mul_add, (aux_sym_6996 aux_sym_2416.1.1).1, ← mul_assoc, Units.inv_mul, one_mul]; abel, mul_add, add_mul]
      exact aux_sym_6326 aux_sym_2634.2.2.1 (norm_le_lem_325 ⟨aux_sym_2634.1, aux_sym_2634.2.1⟩ (((aux_sym_1545 aux_sym_9003.2.1 _).trans (aux_sym_3742 ((aux_sym_10648 (norm_le_lem_183 aux_sym_2416).1 _).trans ((aux_sym_10648 (norm_le_lem_183 r1).1 _).trans
        ((aux_sym_10648 (norm_le_lem_183 aux_sym_2416).2 _).trans aux_sym_9003.2.2))) (aux_sym_6326 ((aux_sym_1545 (norm_le_lem_183 r1).1 _).trans aux_sym_9003.2.2) ((aux_sym_10648 aux_sym_9003.1 _).trans
          ((aux_sym_8874 (norm_nonneg _)).1 (r2 N lv.1)))))).trans ((norm_le_lem_229 aux_sym_3308).trans_eq (mul_one _).symm)))
  have aux_sym_4293 : ∀ T : Finset aux_sym_7730, ↑T ⊆ 𝔅 → 2 ^ T.card ≤ E := fun T hT => by
    choose! u u1 aux_sym_8753 aux_sym_10939 using fun l (m : l ∈ T) => key l (hT m) (3 * ∏ a ∈ T.erase l, a.1 ^ (2 * D.n + 1))
      (Nat.mul_pos three_pos (prod_pos fun a _ => pow_pos a.2.pos _)) (((Nat.coprime_primes Nat.prime_three l.2).2 (by
        have := (aux_sym_7269 l (hT m)).1; omega)).mul_left (aux_sym_1175 (notMem_erase l T) _))
    clear key
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * ∏ a ∈ T, a.1 ^ D.n := ⟨_, rfl⟩
    have lv : AuxNs34 p N := hN ▸ aux_sym_2249.aux_sym_862 v.hp.1 aux_sym_838 (v.hp.1.coprime_iff_not_dvd.1 (aux_sym_1175 (l := ⟨p, v.hp.1⟩) (fun a => (aux_sym_7269 _ (hT a)).2 rfl) _).symm)
    have h_step_14353 : AuxNs34 p (N ^ 2) := ⟨pow_pos lv.1 _, lv.2.1.pow two_ne_zero, lv.2.2.pow_left _⟩
    have aux_sym_2809 : ∀ l ∈ T, l.1 ^ D.n ∣ N := fun l m => hN ▸ (dvd_prod_of_mem (fun a : aux_sym_7730 => a.1 ^ D.n) m).mul_left _
    obtain ⟨g, g1, g2⟩ := aux_sym_229 𝒢 u T u1
    obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Submonoid (aux_sym_5566 D.n), ∀ s, s ∈ 𝒮 ↔ s ∈ aux_sym_4730 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ aux_sym_10647 d s.1 :=
      ⟨⟨⟨{s | s ∈ aux_sym_4730 D ∧ (∀ b ∈ 𝔱, s.1 *ᵥ b = b) ∧ ∃ d : ℕ, d.Coprime N ∧ aux_sym_10647 d s.1}, fun ⟨a, b, _, c, d⟩ ⟨a', b', _, c', d'⟩ =>
        ⟨mul_mem a a', fun x m => by rw [Units.val_mul, ← mulVec_mulVec, b' x m, b x m], _, c.mul_left c', aux_lem_16410 d d'⟩⟩,
        one_mem _, fun _ _ => one_mulVec _, 1, N.coprime_one_left, one_pos, by simp, 1, 1, by simp [aux_sym_3395], by simp [aux_sym_3395]⟩, fun _ => Iff.rfl⟩
    obtain ⟨𝒯, hT'⟩ : ∃ 𝒯 : Submonoid (aux_sym_5566 D.n), ∀ r, r ∈ 𝒯 ↔ ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 z)} ∧ s ^ mm = r :=
      ⟨⟨⟨{r | ∃ s ∈ 𝒮, s.1 ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 z)} ∧ s ^ mm = r}, by
        rintro _ _ ⟨a, a1, a2, rfl⟩ ⟨b, aux_sym_8407, aux_sym_6691, rfl⟩
        exact ⟨a * b, mul_mem a1 aux_sym_8407, mul_mem a2 aux_sym_6691, Commute.mul_pow (Units.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute aux_sym_6691
          (Algebra.commute_of_mem_adjoin_self a2).symm)) mm⟩⟩, 1, one_mem _, one_mem _, one_pow _⟩, fun _ => Iff.rfl⟩
    have aux_sym_6281 := aux_decl_413 𝒯 u T fun l m => by
      obtain ⟨s, s1, q, A, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, sj, aux_sym_2697⟩ := aux_sym_8753 l m
      have aux_sym_3308 : ∀ a ∈ T, a ≠ l → a.1 ^ (2 * D.n + 1) ∣ _ := fun a b c =>
        (dvd_prod_of_mem (fun a : aux_sym_7730 => a.1 ^ (2 * D.n + 1)) (mem_erase.2 ⟨c, b⟩)).mul_left 3
      have aux_sym_8218 : ∀ a ∈ T, q.Coprime a := fun a b => aux_sym_7098.of_dvd_right ((eq_or_ne a l).elim (fun e => e ▸ dvd_mul_right _ _) fun c =>
        ((dvd_pow_self _ (by omega)).trans (aux_sym_3308 a b c)).mul_left _)
      exact ⟨s ^ mm, (hT' _).2 ⟨s, (hS s).2 ⟨s1, s2, q, hN ▸ (aux_sym_7098.of_dvd_right ((dvd_mul_right _ _).mul_left _)).mul_right
        (Nat.Coprime.prod_right fun a b => (aux_sym_8218 a b).pow_right _), aux_sym_9858⟩, sj, rfl⟩, aux_sym_2697, fun a b c => by
          rw [map_pow, ← aux_eq_lem_9897]; exact pow_mem (mem_of_norm_lem_3 (u1 a b).1 (aux_sym_3308 a b c) (aux_sym_8639 aux_sym_4813 (a.2.coprime_iff_not_dvd.1 (aux_sym_8218 a b).symm))) mm⟩
    clear aux_sym_8753 hB aux_sym_3262 aux_sym_2003 ta aux_sym_10007 st aux_sym_6407
    obtain ⟨ω, o⟩ : ∃ ω, ω = aux_sym_9587 (w (N ^ 2)) := ⟨_, rfl⟩
    have aux_sym_9003 : ∀ l : aux_sym_7730, aux_sym_8265 l ω ∈ aux_sym_2706 D.n l := fun l => o ▸ aux_sym_2730.2 ⟨aux_sym_5690 _, aux_sym_5690 _⟩
    have aux_sym_8244 := (hG _).1 (mul_mem ((hG ω).2 (o ▸ ⟨aux_sym_7367 _ h_step_14353, (funext fun i => ((Int.castRingHom ℚ).map_mulVec _ t i).symm).trans
      (congrArg aux_sym_7755 (aux_sym_6786.2.2.1 _ h_step_14353).1)⟩)) g1)
    have aux_sym_10718 : ∀ l : aux_sym_7730, ‖(N : ℚ_[l])‖ * ‖(aux_sym_8265 l (ω * g)).1‖ ≤ 1 ∧ ‖(N : ℚ_[l])‖ * ‖(aux_sym_8265 l (ω * g))⁻¹.1‖ ≤ 1 := fun l => by
      rw [map_mul]
      by_cases m : l ∈ T
      · have k : ∀ r : ℝ, 0 ≤ r → r ≤ l.1 ^ D.n → ‖(N : ℚ_[l])‖ * r ≤ 1 := fun r a b => (mul_le_mul (norm_le_lem_229 (aux_sym_2809 l m)) b a (by positivity)).trans_eq (by
          rw [Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 l.2.ne_zero), one_pow])
        exact ⟨k _ (norm_nonneg _) (aux_sym_130 (inv_mem (aux_sym_9003 l)) (aux_sym_2468 (inv_mem ((g2 l).1 m)) (by simpa using (u1 l m).1.1))),
          k _ (norm_nonneg _) (aux_sym_2468 (aux_sym_9003 l) (aux_sym_130 ((g2 l).1 m) (by simpa only [_root_.mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel_right] using (u1 l m).1.2)))⟩
      · exact (aux_sym_2730.1 (mul_mem (aux_sym_9003 l) ((g2 l).2 m))).imp (mul_le_one₀ (aux_sym_6929.AuxNs1318.aux_lem_18451 N) (norm_nonneg _)) (mul_le_one₀ (aux_sym_6929.AuxNs1318.aux_lem_18451 N) (norm_nonneg _))
    obtain ⟨A₁, e1⟩ := eq_of_norm_lem_10 fun l => (norm_eq_lem_75 N (ω * g).1).trans_le (aux_sym_10718 l).1
    obtain ⟨A₂, e2⟩ := eq_of_norm_lem_10 fun l => (norm_eq_lem_75 N (ω * g)⁻¹.1).trans_le (aux_sym_10718 l).2
    obtain ⟨A₃, aux_sym_7858⟩ := eq_of_norm_lem_10 (X := (ω * g)⁻¹.1 * aux_sym_3395 (γ (N ^ 2)) * (ω * g).1) fun l => by
      rw [aux_eq_lem_6871, map_mul]
      by_cases m : l ∈ T
      · have := (aux_sym_10648 (aux_sym_2730.1 ((g2 l).1 m)).1 _).trans ((aux_sym_1545 (aux_sym_2730.1 ((g2 l).1 m)).2 _).trans (aux_sym_10939 l m _ h_step_14353 (pow_mul' l.1 _ _ ▸ pow_dvd_pow_of_dvd (aux_sym_2809 l m) 2)))
        simpa only [← o, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using this
      · have := aux_sym_2730.1 (mul_mem (aux_sym_9003 l) ((g2 l).2 m))
        exact (aux_sym_10648 this.1 _).trans ((aux_sym_1545 this.2 _).trans (aux_sym_5690 _))
    have := aux_sym_1771 N _ lv aux_sym_8244.1 aux_sym_8244.2 ⟨lv.1, (ω * g).det_ne_zero, A₁, A₂, e1, coe_units_inv (ω * g) ▸ e2⟩
      ⟨A₃, by rw [aux_sym_7858, ← mul_assoc, Units.mul_inv_cancel_left]⟩
    rw [← card_powerset, ← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard fun J m => ?_) ((Set.encard_image_le
      (fun Λ : Set (aux_sym_5046 D.n ℚ) => T.filter fun l => ¬ ∀ B ∈ Λ, ‖(u l)⁻¹.1 * aux_sym_274 B‖ ≤ 1) _).trans this)
    obtain ⟨s, s1, s2⟩ := aux_sym_6281 J (mem_powerset.1 m)
    obtain ⟨s₀, s1, -, aux_sym_4847⟩ := (hT' s).1 s1
    obtain ⟨aux_sym_7098, aux_sym_9858, d, aux_sym_4813, aux_sym_2697⟩ := (hS s₀).1 s1
    have aux_sym_755 : s₀.1 ^ mm * aux_sym_3395 (w (N ^ 2))⁻¹.1 * (ω * g).1 = (s * g).1 := congrArg Units.val (show s₀ ^ mm * (aux_sym_9587 (w (N ^ 2)))⁻¹ * (ω * g) = s * g by
      rw [aux_sym_4847, ← o, mul_assoc, inv_mul_cancel_left])
    have aux_sym_6595 : ∀ l, (u l)⁻¹.1 * aux_sym_274 (s * g).1 = ((u l)⁻¹ * aux_sym_8265 l s * u l * ((u l)⁻¹ * aux_sym_8265 l g)).1 := fun l =>
      congrArg Units.val (show (u l)⁻¹ * aux_sym_8265 l (s * g) = _ by simp [mul_assoc])
    refine ⟨_, ⟨s₀.1, d, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697, rfl⟩, Finset.ext fun l => mem_filter.trans ⟨fun a => by_contra fun b => a.2 ?_, fun a =>
      ⟨mem_powerset.1 m a, fun b => (s2 l (mem_powerset.1 m a)).2 a (aux_sym_2468 ((g2 l).1 (mem_powerset.1 m a)) (aux_sym_6595 l ▸ b _
        ⟨1, 1, N.coprime_one_left, by rw [aux_sym_755]; simp [aux_sym_3395]⟩))⟩⟩⟩
    rintro X ⟨d', A, c, e⟩
    obtain n0 | n0 := D.n.eq_zero_or_pos
    · exact (aux_sym_10707 zero_le_one).2 fun i => (n0 ▸ i).elim0
    have := (aux_sym_10648 (aux_sym_5690 A) _).trans (aux_sym_2730.1 (mul_mem ((s2 l a.1).1 b) ((g2 l).1 a.1))).1
    rwa [← aux_sym_6595, mul_assoc, show aux_sym_274 _ * aux_sym_274 _ = _ from (map_mul (aux_decl_38 ℚ_[l]) _ _).symm, ← aux_sym_755, ← e, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, aux_sym_2249.aux_sym_9727 (l.2.coprime_iff_not_dvd.1
        (c.of_dvd_right ((dvd_pow_self _ n0.ne').trans (aux_sym_2809 l a.1))).symm), one_mul] at this
  have fin : 𝔅.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i E
    (aux_sym_4293 T a).not_gt (b ▸ Nat.lt_two_pow_self)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + E + 2 := ⟨_, rfl⟩
  have aux_sym_2778 : N₀ ≤ Y ^ c₁ := n0.trans (Nat.pow_le_pow_left (by omega) _)
  have y2 : N₀ + 2 ≤ Y ^ (c₁ + 2) := by
    have := Nat.mul_le_mul_left (Y ^ c₁) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 2)
    have := Nat.pow_pos (n := c₁) (show 0 < Y by omega)
    rw [pow_add]; omega
  refine ⟨d₁ * d₂ * N₁ * c₀, fin.toFinset.image (·.1), Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ta.aux_sym_6495.1 d2) aux_sym_9054.1) (hc ▸ Nat.mul_pos
    (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))), ?_,
    (Nat.pow_le_pow_right two_pos card_image_le).trans (aux_sym_4293 _ fin.coe_toFinset.le), fun l _ W a b c x m => ?_⟩
  · rw [← hY, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ta.aux_sym_6495.2.1.trans aux_sym_2778) (d3.trans (Nat.pow_le_pow_left y2 _))) (by omega))
      (Nat.lt_pow_self (by omega)).le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · obtain ⟨x₀, p, q⟩ := not_not.1 (fun k => b (mem_image.2 ⟨⟨l, Fact.out⟩, fin.mem_toFinset.2 ((hB _).2 ⟨a, W, c, k⟩), rfl⟩)) x m
    exact ⟨x₀, p, q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) (by omega)) (norm_nonneg _))⟩
end aux_sym_6671.aux_sym_3065.aux_sym_3631
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
theorem aux_le_lem_3849 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (ch : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_648 c) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_10565 : auxDef_13979) (aux_sym_4826 : auxDef_146) (aux_sym_1282 : auxDef_13874) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (aux_sym_7869 : auxDef_10196)
    (sl : auxDef_11408) (aux_sym_2297 : finrankNormDef) (S : aux_sym_10109) (ty : finrankSubmoduleLinearMapDef_2) {f₀ : ℕ} (_ : f₀ ≤ aux_sym_6930) (D : AuxStruct54) (hn : D.n ≤ aux_sym_6930) {mm : ℕ} (aux_sym_1032 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_506 S D mm c)
    (tr : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_8190 D c) : ∃ c ≤ aux_sym_4729.A 20 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_299 S D mm f₀ c := by
  obtain ⟨c₁, _, ch⟩ := ch
  obtain ⟨c₂, _, aux_sym_1032⟩ := aux_sym_1032
  obtain ⟨c₃, _, tr⟩ := tr
  obtain ⟨c₄, h₄, wf⟩ := aux_le_lem_1425 D.n
  obtain ⟨h_step_17870, h₅, aux_sym_4711⟩ := aux_sym_6929.aux_sym_1633.aux_lem_29847 ((D.n + 1) ^ (D.n + 1))
  replace h₄ : c₄ ≤ aux_sym_4729.A 1 aux_sym_6930 := h₄.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  replace h₅ : h_step_17870 ≤ aux_sym_4729.A 6 aux_sym_6930 := h₅.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_step_17870 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, by subst e₆; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h aux_sym_4002 => ?_⟩
  have aux_sym_1372 := (ty D U y G.aux_sym_3986.1).1
  obtain ⟨s1, -, aux_sym_7098⟩ := st D U y G.aux_sym_3986.1.1
  obtain ⟨aux_sym_10448, -, cm, -⟩ := aux_sym_7098 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := aux_le_lem_1390 tr h.aux_sym_6542
  obtain ⟨-, aux_sym_741, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.aux_sym_3986.1.1 F T le
  obtain ⟨fd, fr, aux_sym_638, st'⟩ := aux_sym_4696 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := aux_sym_1319 F₁
  have aux_sym_5884 := aux_sym_4711 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.aux_sym_5331.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.aux_sym_5331.2.2.2.2 _ (aux_sym_638 σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, aux_sym_3338, aux_sym_3044, aux_sym_1032⟩ := aux_sym_1032 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  replace h := h.aux_sym_6542
  obtain ⟨h_step_2047, nb, aux_sym_9054⟩ := G.aux_sym_3986.2
  obtain ⟨⟨Ω, aux_sym_1860, aux_sym_9003, aux_sym_5928⟩, -⟩ := wf D.L e _ (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_step_2047 := ⟨_, rfl⟩
  have aux_sym_838 := h.1
  have aux_sym_6612 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.aux_sym_6495.1; have := aux_sym_9054.1; rw [hr]; positivity
  have aux_sym_5270 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => aux_sym_4002 _ (aux_sym_9003 ω.2)
  choose l u _ l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 using fun ω : Ω => ch (aux_sym_2949 F₁ ⊓ aux_sym_2949 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (aux_sym_3065.B.aux_le_lem_4969 le_sup_left) (aux_sym_3065.B.aux_le_lem_4969 le_sup_right)⟩ (fun ρ m => ⟨aux_iff_lem_440.2 fun a i => (congrArg (τ ω)
      (aux_iff_lem_440.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (aux_sym_2949 K).mul_mem ((aux_sym_2949 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_step_21356 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_step_21356 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have aux_sym_3308 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' h_step_6848 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := aux_le_lem_1390 tr h'
    obtain ⟨-, ca', -, aux_sym_2758, -⟩ := sl D U y e h_step_6848 _ z' f' d' G.aux_sym_3986.1.1 F T' le'
    have lv := aux_sym_862 v.hp.1 aux_sym_838 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have aux_sym_5988 := aux_sym_862 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin aux_sym_1282 (a := aux_sym_9701 (aux_sym_3395 (w (3 * N)).1)) (a' := (aux_sym_9701 (aux_sym_3395 (w' (3 * N)).1))⁻¹) aux_sym_10448 aux_sym_741 aux_sym_5928 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := aux_sym_1319 (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', aux_sym_7769, aux_sym_4870⟩, -⟩ := aux_sym_10565 _ (u ω) (F₁ ⊔ K)
    have h_step_40670 : ∀ {A : AuxStruct297}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ aux_sym_2949 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (aux_sym_4870 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (aux_iff_lem_440.1 j a m))
    exact aux_sym_2249.N.aux_sym_302 aux_sym_4826 aux_sym_3262 aux_sym_10007 st aux_sym_7869 aux_sym_2297 R G aux_sym_1372 F s s' h h' T T' aux_sym_741 ca' aux_sym_2758 aux_sym_9054 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (aux_sym_3308 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (aux_sym_3308 ω) cn
      (fun W => aux_sym_1032 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (aux_sym_1247 ω)) lv aux_sym_5988 aux_sym_7769
      (aux_iff_lem_440.2 fun a m => (h_step_40670 le_sup_right (aux_sym_2187 ω).2 a m).trans (aux_iff_lem_440.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_step_40670 le_sup_left (aux_sym_2187 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have aux_sym_7933 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_step_47956 := Real.log_nonneg q0
    have aux_sym_3389 : (0 : ℝ) ≤ B := B.cast_nonneg
    have aux_sym_2778 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux_sym_5884.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.aux_sym_6495.2.1.trans ‹_›)) (aux_sym_3338.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_step_28263 := Real.log_le_log (Nat.cast_pos.2 aux_sym_6612) (Nat.cast_le.2 y2)
    have aux_sym_9215 := Real.log_le_log (by positivity) (Nat.cast_le.2 (aux_sym_3044.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_step_28263 aux_sym_9215
    have h_step_20990 : ((aux_sym_2949 F₁ ⊓ aux_sym_2949 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_step_21356 F₁).1.trans_le fr) ((h_step_21356 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at aux_sym_3490
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have aux_sym_9368 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using aux_sym_1860)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((aux_sym_3490 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (aux_sym_3065.B.aux_sym_7853 aux_sym_9368 _) (by linarith))) _)) _
    push_cast at aux_sym_9215 h_step_28263 aux_sym_2778 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]
end aux_sym_6671.aux_sym_3065.aux_sym_2249
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
open aux_sym_6929 (AuxNs5577 AuxNs30 aux_sym_10453)
open aux_sym_6929 (AuxNs5577 AuxNs30 aux_sym_10453)
open aux_sym_6929.AuxNs5395 (inj aux_sym_9551 aux_lem_23168)
open aux_sym_2639.R (aux_lem_19479 exists_of_matrix_complex_lem_9)
theorem of_log_lem_36 {S : aux_sym_10109} (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_3681 : auxDef_11946) (val : auxDef_663) (aux_sym_7536 : primeDef_80) (log : auxDef_13449) (wf : AuxNs406) (ta : aux_sym_9778) (aux_sym_9828 : auxDef_11408) (aux_sym_5615 : auxDef_11148)
    (gen : aux_sym_8992) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (aux_sym_4428 : AuxNs2521.auxDef_11578 S) (ty : finrankSubmoduleLinearMapDef_2) (D' D : AuxStruct54) (mm : ℕ) : aux_sym_4729.AuxNs4961.auxDef_9336 S D D' mm 1 := by
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex aux_sym_8248 ev ⟨aux_sym_838, r₀, γ, c, f, δ₁, mk, aux_sym_3262, -, -, aux_sym_6682, aux_sym_4640, -⟩ aux_sym_4002 aux_sym_7974 m0 H M aux_sym_2908
  rw [ev] at mk
  rw [pow_one]
  have h_step_23122 := gp.aux_sym_3986.1.1
  obtain ⟨aux_sym_10448, ae, ce, -, aux_sym_8995, ge⟩ := (aux_sym_5615 D U y h_step_23122).2.2 e aux_sym_8248.fac.1
  obtain ⟨_, aux_sym_10007⟩ := gen D
  obtain ⟨g1, -, g2, aux_sym_8244⟩ := aux_sym_10007 y U t B gp (ty D U y gp.aux_sym_3986.1).1
  have aux_sym_1771 : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun b => aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm
  obtain ⟨N, aux_sym_7388, aux_sym_9054⟩ := aux_sym_3262.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N aux_sym_3262.tor.1 aux_sym_1771 aux_sym_3262.reg.1 aux_sym_9054 aux_sym_3262.tor.2.2
  obtain ⟨⟨aux_sym_9152⟩, aux_sym_1814, -⟩ := aux_sym_9828 D U y e 𝔱 _ _ _ _ h_step_23122 aux_sym_8248.fac.1 T (aux_sym_6682.trans (sup_le_sup_left inf_le_left _))
  clear aux_sym_10007 tt T
  have aux_sym_6886 := aux_lem_23168 aux_sym_8248 h_step_23122.1.2.1 (aux_lem_19479 aux_sym_5655 h_step_23122) (aux_lem_19479 aux_sym_5655 ex.1)
  have hw : ∀ γ ∈ D.aux_sym_5807 3, D.Hom D (aux_sym_3395 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have aux_sym_4323 : ∀ M, AuxNs34 p M → Commute (aux_sym_9701 (aux_sym_3395 (w M).1)) e := fun M u => ge _ (aux_sym_3262.aux_sym_6375 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, aux_sym_8753, rfl⟩
      exact Submodule.subset_span ⟨_, (aux_sym_4640 M u).2 a u1, _, (aux_sym_4640 M u).2 b aux_sym_8753, aux_sym_10576.aux_sym_1028 (hw _ (aux_sym_3262.aux_sym_6375 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : aux_sym_360 l), l ≠ p → ∃ W : aux_sym_5046 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, AuxNs34 p M → aux_sym_8736 u.toVal (u.ν M) (W - aux_sym_9701 (aux_sym_3395 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {aux_sym_9701 δ}, π * π = π →
        ∃ π' : aux_sym_5046 D'.n ℂ, aux_sym_8736 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := aux_sym_7536 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ aux_sym_838 mk aux_sym_3262 l lp
    have aux_sym_6360 := log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := matrix_eq_lem_163 aux_sym_6360.1 (log _ _ l _ ⟨_, D'.mem⟩ (aux_sym_5702 R' l σ)).1 m0
    obtain ⟨id, aux_sym_5923⟩ := aux_sym_7974.2 l u A' lp a2
    replace aux_sym_5923 := aux_sym_5923 U' ex
    have cm := of_ring_hom_complex_lem_20 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 aux_sym_838.ne).mul_left ((cp l lp).pow_left j)⟩) aux_sym_4323
    have hm := aux_lem_29620 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, aux_sym_9307 D.L (D.aux_decl_364 y) ≤ aux_sym_9307 D.L V → u.κ ∘ A ∈ aux_sym_9307 D.L (aux_sym_13 V) := fun h => iff_of_complex_lem_50.2 (Submodule.span_mono (Set.image_mono h)
      (iff_of_complex_lem_50.1 (aux_iff_lem_794.2 (aux_eq_lem_10227 u.κ A ▸ aux_mem_lem_1918 (aux_decl_445 (aux_decl_43 R mk) (aux_sym_4428 D _ y γ _ mk (aux_lem_32166 h_step_23122.1.1)) u.κ) (aux_mem_lem_1247 u.κ (aux_sym_6360.2 A a1).1)))))
    have aux_sym_8407 : ∀ a ∈ aux_sym_13 U, ad D'.L ℂ (u.κ ∘ A') *ᵥ aux_sym_9701 β *ᵥ a = aux_sym_9701 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (aux_lem_4604 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (aux_sym_9701 β).mulVecLin).eqLocus ((aux_sym_9701 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (aux_sym_7848 β) (aux_sym_9275 a) fun j => (congrArg (_ *ᵥ ·) (aux_sym_6929.AuxNs1318.aux_eq_lem_91 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [aux_sym_6929.AuxNs1318.aux_eq_lem_91, aux_eq_lem_10227, eq_of_ring_hom_complex_lem_74, show (aux_sym_7848 β).map u.κ = aux_sym_9701 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have aux_sym_6691 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := aux_sym_8995.ge ⟨z, rfl⟩
      have aux_sym_6544 := ce _ (n0 (aux_lem_6213 aux_sym_5655 h_step_23122 gp.aux_sym_3986.1.2.1))
      rw [← aux_sym_9551 aux_sym_8248.psi.1 q, aux_sym_8248.psi.2 a h, mulVec_mulVec, ((aux_sym_5615 D' U' y' ex.1).2.2 e' aux_sym_8248.fac.2).2.2.1 _ aux_sym_5923.1, ← mulVec_mulVec, aux_sym_8407 a h,
        ← aux_sym_8248.psi.2 _ (aux_iff_lem_794.1 (n0 (aux_le_lem_7646 aux_sym_5655 h_step_23122 gp.aux_sym_3986.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact aux_sym_9551 aux_sym_8248.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← aux_sym_6544, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (aux_sym_3681 _ _ D.L D'.L _ aux_sym_9152 e e' (ψ * W.map u.κ) (aux_sym_9701 δ) _ (det_ne_zero_lem_7 D.mem)
      ⟨aux_sym_10448, aux_sym_6886.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (aux_iff_lem_794.2 (aux_mem_lem_556 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, aux_sym_6682 u, b, le_sup_left (a := aux_sym_251 D U) v, rfl⟩)) s hs)), (aux_lem_4604 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (eq_of_matrix_lem_336 δ a).trans (congrArg _ ((aux_sym_3262.tor.2.2 a).1 h))) hs, aux_sym_5923.2.2 _ (aux_sym_8248.fac.2.2.2.prop.2.1 (aux_sym_6886.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (aux_lem_29620 (Rat.castHom ℂ) aux_sym_3262.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← eq_of_ring_hom_prime_lem_2 u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, aux_sym_8248.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), aux_sym_6886.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, aux_sym_6886.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine aux_sym_6691 _ ((mulVec_mulVec _ _ _).trans (aux_lem_7480 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← eq_of_ring_hom_complex_lem_74 u.κ, ← aux_sym_6929.AuxNs1318.aux_eq_lem_91]
    exact (complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 a1 (fx a h))
  obtain ⟨N₁, n1, aux_sym_7014⟩ := aux_decl_110 aux_sym_3262.sep.1
  obtain ⟨N₂, aux_sym_6544, _, aux_sym_619⟩ := exists_of_matrix_complex_lem_9 aux_sym_5655 h_step_23122 ex.1 aux_sym_8248 1
  rw [one_pow, mul_one] at aux_sym_619
  obtain ⟨X, N₃, hX, aux_sym_1186, aux_sym_2634⟩ := aux_lem_2822 (inj aux_sym_6886) (fun i j => aux_sym_10894 aux_sym_6544 (aux_sym_619 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, aux_sym_8077⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have aux_sym_3979 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_step_49172 : AuxNs34 p (M * M₁) := ⟨mul_pos aux_sym_2908.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), aux_sym_2908.2.1.mul_right _, aux_sym_2908.2.2.mul_left aux_sym_3979⟩
  obtain ⟨hg, cg, st, aux_sym_4640, lc⟩ := And.intro (aux_sym_3262.aux_sym_6375 _ h_step_49172).1 (And.intro (aux_sym_4323 _ h_step_49172) (And.intro (aux_sym_3262.step _ h_step_49172) (And.intro (aux_sym_4640 _ h_step_49172).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_step_49172))))))
  clear loc aux_sym_4323
  generalize w (M * M₁) = g at *
  have e1 : aux_sym_3395 g.1 * aux_sym_3395 g⁻¹.1 = 1 := (aux_eq_lem_10532 g).1
  have mm : ∀ A B : aux_sym_5046 D.n ℚ, aux_sym_9701 (A * B) = aux_sym_9701 A * aux_sym_9701 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have aux_sym_7858 : aux_sym_9701 (aux_sym_3395 g.1) * aux_sym_9701 (aux_sym_3395 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have aux_sym_10248 := IsUnit.of_mul_eq_one _ aux_sym_7858
  obtain ⟨mp, t1, t2, aux_sym_9222⟩ := finrank_iff_lem_2 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨aux_sym_3262.tor.1, aux_sym_1771, aux_sym_3262.tor.2.2⟩ aux_sym_9054 rfl rfl
  have aux_sym_8367 : 𝔱.map (aux_sym_3395 g.1).mulVecLin ≤ aux_sym_251 D U ⊔ aux_sym_6077 D U t := Submodule.map_le_iff_le_comap.2 fun a h => aux_sym_4640 a (aux_sym_6682 h)
  rw [← aux_sym_122.aux_eq_lem_9447] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨aux_lem_4254 (aux_lem_4254 (hw _ hg) aux_sym_3262.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ aux_sym_9222 ▸ aux_sym_3262.sep⟩,
    aux_sym_8244 _ ⟨t1.1.1, g1.1.2.1, aux_sym_2070.2 aux_sym_8367 t1.1.2.2⟩, aux_sym_8367⟩, ⟨d, by omega, aux_sym_7974.1, j, fun π hπ e2 a aux_sym_3384 i => ?_⟩,
    aux_sym_4779 wf aux_sym_10448 aux_sym_1814 aux_sym_4002 (hw _ hg).1 aux_sym_10248 cg, aux_lem_13978 st.2 (by omega) (dvd_mul_right _ _), aux_lem_13978 st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := mem_of_subalgebra_lem_12 (W := aux_sym_9701 (aux_sym_3395 g.1)) (𝒜 := Algebra.adjoin ℂ {aux_sym_9701 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 aux_sym_7858, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := aux_sym_10248.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have aux_sym_9717 := complex_of_matrix_lem_62 (aux_lem_22009 g⁻¹.1) (complex_of_matrix_lem_62 (N := 1) aux_sym_2634 (by rwa [Nat.cast_one, one_smul]))
  have aux_sym_2279 := hn ▸ complex_of_matrix_lem_62 aux_sym_619 (complex_of_matrix_lem_62 (aux_lem_22009 g.1) (complex_of_matrix_lem_62 (aux_sym_7014 π₀ h0 e0) aux_sym_9717)) i
  have aux_sym_5270 : aux_sym_9701 (aux_sym_3395 g.1) *ᵥ aux_sym_9701 (aux_sym_3395 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, aux_sym_7858, one_mulVec, mulVec_mulVec, hX]
  generalize aux_sym_9701 (aux_sym_3395 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, aux_sym_9701 (aux_sym_3395 g.1) = G at aux_sym_9717 aux_sym_2279 aux_sym_5270 sc aux_sym_10248 cg lc
  have aux_sym_5336 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (aux_sym_3843 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u aux_sym_838.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, aux_sym_8248.psi.1])
    have r : e * π * e = e * π := aux_sym_10248.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact aux_sym_9551 aux_sym_8248.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, aux_sym_5270, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', aux_sym_5621⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (aux_sym_10894 n0 aux_sym_2279)) fun l _ u lp => by
    obtain ⟨W, -, -, aux_sym_10648, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, aux_sym_8077, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (aux_sym_9727 u.toVal _) (u.ν.nonneg _)
    refine aux_sym_6827 q ((one_le_inv₀ s0).2 (aux_sym_9727 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => of_complex_lem_159 aux_sym_3843 _ (aux_sym_619 i) ⟨_, hn⟩ n0)
      (fun i => of_complex_lem_159 aux_sym_3843 _ (aux_sym_7014 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) aux_sym_10648 a1 (of_complex_lem_159 aux_sym_3843 _ aux_sym_9717 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (aux_sym_3843 3).2.1 _ _ (by rw [aux_sym_5270, mulVec_mulVec, aux_sym_8248.psi.1]; exact aux_sym_3384 i)) i
    field_simp
    exact s1
  rw [aux_sym_5336]
  simp only [Pi.smul_apply, smul_eq_mul] at aux_sym_2279 aux_sym_5621 ⊢
  refine of_coprime_complex_lem (aux_sym_3979.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul aux_sym_2279 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) aux_sym_8077
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul aux_sym_5621 using 1
    push_cast
    ring
end aux_sym_6671.aux_sym_3065.aux_sym_6115
