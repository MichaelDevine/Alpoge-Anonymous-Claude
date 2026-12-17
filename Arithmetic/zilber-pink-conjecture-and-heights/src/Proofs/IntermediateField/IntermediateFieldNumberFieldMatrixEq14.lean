import Proofs.NumberField.NumberFieldPadicPolyMem2
import Proofs.Galois.GaloisIntermediateFieldNumberField58

set_option autoImplicit false
noncomputable section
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
section
variable {n m : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime]
theorem aux_eq_lem_3237 {R : Type} [CommRing R] {g : aux_sym_5046 n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem aux_eq_zero_lem_1374 {g : aux_sym_5046 n ℚ_[l]} {a b} (h : aux_sym_5128 L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, aux_eq_lem_3237 e])
theorem eq_of_ring_hom_complex_lem_74 (κ : ℚ_[l] →+* ℂ) (a : aux_sym_3583 n ℚ) : κ ∘ aux_sym_9275 a = aux_sym_5937 n a := funext fun _ => map_ratCast κ _
theorem complex_iff_of_ring_hom_lem_5 (κ : ℚ_[l] →+* ℂ) {a b : aux_sym_3583 n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← aux_eq_lem_10227, ← aux_sym_6929.AuxNs1318.aux_eq_lem_91]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem linear_map_mem_of_complex_lem {t : aux_sym_3583 n ℚ} {b} (h : ad L ℂ (aux_sym_5937 n t) *ᵥ b = 0) : b ∈ aux_sym_13 (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  aux_lem_3956.2 fun φ => funext fun i => by
    simpa [aux_sym_10566, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem complex_eq_zero_lem_54 {V W : aux_sym_5898 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ aux_sym_13 V, ∀ b ∈ aux_sym_13 W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (aux_lem_4604 (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (aux_mem_lem_556 (W' := ⊥) h a u b v)
end
theorem aux_sym_1149 {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (aux_sym_3389 : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact aux_sym_4811 x p q
theorem log_le_lem_88 {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (aux_sym_7853 x c)
theorem aux_decl_233 {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : AuxStruct54} {S : aux_sym_10109}
theorem aux_decl_305 (aux_sym_2275 : linearMapComplexDef_21) (aux_sym_5615 : auxDef_11148) {y U t B} (g : aux_sym_11009 D y U t B) (m : aux_sym_2561 D (aux_sym_251 D U)) {A a b : aux_sym_3583 D.n ℂ} (r : aux_sym_7723 D (aux_sym_251 D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := aux_sym_5615 D U y g.aux_sym_3986.1.1
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_2275 D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (aux_sym_619 a (aux_sym_7014 a p))
  rw [mulVec_add, aux_eq_lem_10312, complex_eq_zero_lem_54 (fun a u b v => aux_iff_lem_1823.1 v a u) s hs.1 _ (aux_lem_15541 (s2.ge g.aux_sym_6069.1.1)), neg_zero, zero_add] at p'
  rw [aux_sym_5935, add_mulVec, aux_sym_7014 b q s hs, zero_add]
  exact complex_eq_zero_lem_54 g.aux_sym_6069.2.2 c (aux_eq_lem_4102.ge ⟨s2 ▸ hc, linear_map_mem_of_complex_lem p'⟩) b (linear_map_mem_of_complex_lem q')
theorem aux_lem_23574 {U : aux_sym_5898 D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', aux_sym_7755 b' = q • aux_sym_7755 b ∧ aux_sym_7755 b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 b) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) : D.AuxNs313 U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem aux_sym_8784 (gen : aux_sym_8992) (aux_sym_2275 : linearMapComplexDef_21) (aux_sym_5923 : primeNormDef_6) (log : auxDef_13449) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_5615 : auxDef_11148) (aux_sym_3843 : aux_sym_6929.auxDef_3310) : auxDef_1808 S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, aux_sym_7269⟩ := x.aux_sym_3262.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, aux_sym_3262⟩ := x.aux_sym_3262.2.2.1 x.ar.1 D (aux_lem_30466 s) ⟨by_contra fun e => d.cut.aux_sym_10990.1.1 (funext fun i => absurd i.pos e),
    d.cut.aux_sym_10990.1.2⟩ r₀ r2
  obtain ⟨b, aux_sym_10007⟩ := gen D
  obtain ⟨w⟩ := (aux_sym_3843 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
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
