import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5478

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem of_laurent_alg_hom_lem_15 (j : K →ₐ[k] k⸨X⸩) {φ f : K} (hφ : (j φ).order < 0)
    (hf : laurentAlgHomDef_5 j f) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have hmem : f ∈
      (integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {φ})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hf V.1 (fun a => V.2 (Or.inl ⟨a, rfl⟩)) ⟨φ, V.2 (Or.inr rfl), hφ⟩
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

def aux_sym_90 (j : K →ₐ[k] k⸨X⸩) : Subalgebra k K where
  carrier := {f | laurentAlgHomDef_5 j f}
  mul_mem' ha hb P h1 h2 := P.mul_mem _ _ (ha P h1 h2) (hb P h1 h2)
  add_mem' ha hb P h1 h2 := P.add_mem _ _ (ha P h1 h2) (hb P h1 h2)
  algebraMap_mem' a _ h1 _ := h1 a

theorem iff_of_laurent_alg_hom_lem_12 {j : K →ₐ[k] k⸨X⸩} {f : K} : f ∈ aux_sym_90 j ↔ laurentAlgHomDef_5 j f := Iff.rfl

theorem alg_hom_of_laurent_lem {j : K →ₐ[k] k⸨X⸩} {φ : K} (hφ : (j φ).order < 0) :
    φ ∉ (algebraMap k K).range := by
  rintro ⟨a, rfl⟩
  rw [AlgHom.commutes] at hφ
  have h : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
    exact LaurentSeries.algebraMap_apply (K := k) a
  by_cases ha : a = 0
  · simp [ha] at hφ
  · rw [h, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

theorem poly_aeval_ne_zero_of_laurent_lem_2 [CharZero k] (e : AuxStruct306) (j : K →ₐ[k] k⸨X⸩) {g : ℕ}
    (hK : auxDef_11259 k K g) {φ c : K} (hφ : (j φ).order < 0) (h_step_44134 : laurentAlgHomDef_5 j φ) (hc : c ≠ 0)
    (aux_sym_8282 : laurentAlgHomDef_5 j c) : ∃ P : k[X], P ≠ 0 ∧ ∃ q : K, laurentAlgHomDef_5 j q ∧ aeval φ P = c * q := by
  obtain ⟨aux_sym_6778, hfd, -⟩ := hK.2 φ (alg_hom_of_laurent_lem hφ)
  obtain ⟨-, -, hint, -, -⟩ := e.closure k K φ aux_sym_6778 hfd
  obtain ⟨r, hr, hr0, m, hm, h_step_37784⟩ := hint c⁻¹
  set n := m.natDegree
  have h1 : ∑ i ∈ Finset.range (n + 1), (m.coeff i : K) * (r * c⁻¹) ^ i = 0 := by
    rw [← h_step_37784, eval₂_eq_sum_range]; rfl
  have key : ∀ i < n, (m.coeff i : K) * (r * c⁻¹) ^ i * c ^ n =
      c * ((m.coeff i : K) * r ^ i * c ^ (n - 1 - i)) := by
    intro i hi
    have : c ^ n = c ^ i * c * c ^ (n - 1 - i) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this, mul_pow, inv_pow]; field_simp
  have last : (m.coeff n : K) * (r * c⁻¹) ^ n * c ^ n = r ^ n := by
    rw [hm.coeff_natDegree, OneMemClass.coe_one, mul_pow, inv_pow]; field_simp
  have h2 : r ^ n = c * -∑ i ∈ Finset.range n, (m.coeff i : K) * r ^ i * c ^ (n - 1 - i) := by
    have h3 := congrArg (· * c ^ n) h1
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_mul, zero_mul] at h3
    rw [last, Finset.sum_congr rfl (fun i hi => key i (Finset.mem_range.1 hi)),
      ← Finset.mul_sum] at h3
    linear_combination h3
  have hA : Algebra.adjoin k {φ} ≤ aux_sym_90 j := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_step_44134)
  refine ?_
  obtain ⟨P0, hP0⟩ := (AlgHom.mem_range _).1 (show r ∈ (aeval (R := k) φ).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  refine ⟨P0 ^ n, ?_, _, ?_, by rw [map_pow, hP0, h2]⟩
  · intro h
    apply hr0
    rw [← hP0, pow_eq_zero_iff'.1 h |>.1, map_zero]
  · refine (iff_of_laurent_alg_hom_lem_12).1 (Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => ?_))
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hA (m.coeff i).2) ?_) ?_
    · exact Subalgebra.pow_mem _ (hA hr) _
    · exact Subalgebra.pow_mem _ aux_sym_8282 _


theorem mem_of_laurent_alg_hom_lem (j : K →ₐ[k] k⸨X⸩) {f : K} (hf : laurentAlgHomDef_5 j f) : j f ∈ regularOff_2 j :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

def aux_decl_412 (j : K →ₐ[k] k⸨X⸩) : aux_sym_90 j →ₐ[k] regularOff_2 j :=
  (j.comp (aux_sym_90 j).val).codRestrict (regularOff_2 j) fun f => mem_of_laurent_alg_hom_lem j f.2

def pull (j : K →ₐ[k] k⸨X⸩) (χ : regularOff_2 j →+* ℂ) : aux_sym_90 j →+* ℂ :=
  χ.comp (aux_decl_412 j).toRingHom

theorem aux_eq_lem_14644 (j : K →ₐ[k] k⸨X⸩) (χ : regularOff_2 j →+* ℂ) {f : K} (hf : f ∈ aux_sym_90 j) :
    pull j χ ⟨f, hf⟩ = χ ⟨j f, mem_of_laurent_alg_hom_lem j hf⟩ := rfl

theorem aux_eq_lem_8272 (j : K →ₐ[k] k⸨X⸩) {σ : k →+* ℂ} (χ : regularOff_2 j →+* ℂ)
    (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) :
    (pull j χ).comp (algebraMap k (aux_sym_90 j)) = σ := by
  rw [← hχ]
  ext a
  simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

theorem aeval_lem_50 {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k B) = σ) (b : B) (P : k[X]) :
    ε (aeval b P) = (P.map σ).eval (ε b) := by
  rw [aeval_def, hom_eval₂, hε, eval_map]

theorem eq_zero_of_poly_alg_hom_lem_5 {j : K →ₐ[k] k⸨X⸩} (ε : aux_sym_90 j →+* ℂ) {σ : k →+* ℂ}
    (hε : ε.comp (algebraMap k (aux_sym_90 j)) = σ) {φ c q : K} (h_step_44134 : φ ∈ aux_sym_90 j) (aux_sym_8282 : c ∈ aux_sym_90 j)
    (h_step_49821 : q ∈ aux_sym_90 j) {P : k[X]} (hP : aeval φ P = c * q) (h : ε ⟨c, aux_sym_8282⟩ = 0) :
    (P.map σ).eval (ε ⟨φ, h_step_44134⟩) = 0 := by
  have e : aeval (⟨φ, h_step_44134⟩ : aux_sym_90 j) P = ⟨c, aux_sym_8282⟩ * ⟨q, h_step_49821⟩ := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hP]
    exact Polynomial.aeval_subalgebra_coe P (aux_sym_90 j) ⟨φ, h_step_44134⟩
  rw [← aeval_lem_50 ε hε, e, map_mul, h, zero_mul]

theorem laurent_eq_lem_5 :
    LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  ext n
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 (HahnSeries.single (1 : ℤ) (1 : k)) n
  simp only [Function.iterate_one] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have : n + 1 ≠ 1 := by omega
    simp [this, hn]

theorem aeval_eq_of_derivation_poly_lem_4 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 aux_sym_3129 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : aux_sym_3129 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * aux_sym_3129) :
    D f * (2 * aux_sym_3129 * aeval x0 s ^ 2) = 2 * aux_sym_3129 * ((aeval x0 (derivative p) +
      aeval x0 (derivative q) * aux_sym_3129) * aeval x0 s - (aeval x0 p + aeval x0 q * aux_sym_3129) *
        aeval x0 (derivative s)) + aeval x0 q * aeval x0 (derivative G) * aeval x0 s := by
  have h1 := congrArg D hf
  have h2 := congrArg D hy
  simp only [Derivation.leibniz, Derivation.map_add, Derivation.map_aeval, hx, smul_eq_mul,
    mul_one] at h1
  simp only [Derivation.leibniz_pow, Derivation.map_aeval, hx, smul_eq_mul, nsmul_eq_mul,
    mul_one] at h2
  linear_combination (2 * aux_sym_3129 * aeval x0 s) * h1 + (aeval x0 q * aeval x0 s) * h2 -
    (2 * aux_sym_3129 * aeval x0 (derivative s)) * hf

section Eval
variable {B : Subalgebra k K} (ε : B →+* ℂ) {σ : k →+* ℂ} {c x : K} (hc : c ∈ B) (hcx : c * x ∈ B)

theorem alg_hom_finset_lem (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) :
    c ^ N * aeval x r = ∑ i ∈ Finset.range (N + 1),
      algebraMap k K (r.coeff i) * (c * x) ^ i * c ^ (N - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Algebra.smul_def, mul_pow, ← pow_sub_mul_pow c hi']
  ring

include hc hcx in
theorem aeval_mem_lem_14 (r : k[X]) {N : ℕ} (hN : r.natDegree ≤ N) : c ^ N * aeval x r ∈ B := by
  rw [alg_hom_finset_lem r hN]
  exact B.sum_mem fun i _ =>
    B.mul_mem (B.mul_mem (B.algebraMap_mem _) (B.pow_mem hcx _)) (B.pow_mem hc _)

theorem eval_of_poly_alg_hom_lem (hε : ε.comp (algebraMap k B) = σ) (r : k[X]) {N : ℕ}
    (hN : r.natDegree ≤ N) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    ε ⟨_, aeval_mem_lem_14 hc hcx r hN⟩ =
      ε ⟨c, hc⟩ ^ N * (r.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have he : (⟨_, aeval_mem_lem_14 hc hcx r hN⟩ : B) = ∑ i ∈ Finset.range (N + 1),
      algebraMap k B (r.coeff i) * (⟨_, hcx⟩ : B) ^ i * (⟨c, hc⟩ : B) ^ (N - i) := by
    apply Subtype.ext
    simp [alg_hom_finset_lem r hN]
  have hσ : ∀ a, ε (algebraMap k B a) = σ a := fun a => by rw [← hε]; rfl
  rw [he, eval_map, eval₂_eq_sum_range' σ (Nat.lt_succ_of_le hN), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [map_mul, map_mul, map_pow, map_pow, hσ, div_pow, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hi']
  field_simp

include hc hcx in
theorem eval_eq_of_poly_alg_hom_lem_2 (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_step_52055 : c * y ∈ B) {f : K}
    (hf : f ∈ B) {s p q : k[X]} (hfr : f * aeval x s = aeval x p + aeval x q * y)
    (h0 : ε ⟨c, hc⟩ ≠ 0) (hs : (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) ≠ 0) :
    ε ⟨f, hf⟩ = ((p.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) +
      (q.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) * (ε ⟨_, h_step_52055⟩ / ε ⟨c, hc⟩)) /
        (s.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  set N := max s.natDegree (max p.natDegree q.natDegree)
  have hsN : s.natDegree ≤ N := le_max_left _ _
  have h_step_13302 : p.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_23624 : q.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have key : (⟨_, aeval_mem_lem_14 hc hcx s hsN⟩ : B) * ⟨f, hf⟩ * ⟨c, hc⟩ =
      ⟨c, hc⟩ * ⟨_, aeval_mem_lem_14 hc hcx p h_step_13302⟩ +
        ⟨_, aeval_mem_lem_14 hc hcx q h_step_23624⟩ * ⟨_, h_step_52055⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    linear_combination (c ^ N * c) * hfr
  have h := congrArg ε key
  simp only [map_mul, map_add] at h
  rw [eval_of_poly_alg_hom_lem ε hc hcx hε s hsN h0, eval_of_poly_alg_hom_lem ε hc hcx hε p h_step_13302 h0,
    eval_of_poly_alg_hom_lem ε hc hcx hε q h_step_23624 h0] at h
  have hC : ε ⟨c, hc⟩ ^ N ≠ 0 := pow_ne_zero _ h0
  have hY : ε ⟨_, h_step_52055⟩ = ε ⟨c, hc⟩ * (ε ⟨_, h_step_52055⟩ / ε ⟨c, hc⟩) := (mul_div_cancel₀ _ h0).symm
  rw [hY] at h
  rw [eq_div_iff hs]
  apply mul_left_cancel₀ (mul_ne_zero hC h0)
  linear_combination h

include hc hcx in
theorem aux_eq_lem_1838 (hε : ε.comp (algebraMap k B) = σ) {y : K} (h_step_52055 : c * y ∈ B) {G : k[X]}
    (hy : y ^ 2 = aeval x G) (hG : 2 ≤ G.natDegree) (h0 : ε ⟨c, hc⟩ ≠ 0) :
    (ε ⟨_, h_step_52055⟩ / ε ⟨c, hc⟩) ^ 2 = (G.map σ).eval (ε ⟨_, hcx⟩ / ε ⟨c, hc⟩) := by
  have key : (⟨_, aeval_mem_lem_14 hc hcx G le_rfl⟩ : B) =
      ⟨_, h_step_52055⟩ ^ 2 * ⟨c, hc⟩ ^ (G.natDegree - 2) := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hy]
    rw [← pow_sub_mul_pow c hG]
    ring
  have h := congrArg ε key
  rw [eval_of_poly_alg_hom_lem ε hc hcx hε G le_rfl h0, map_mul, map_pow, map_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero G.natDegree h0)
  rw [h, ← pow_sub_mul_pow (ε ⟨c, hc⟩) hG, div_pow]
  field_simp

end Eval

section h_step_611

def aux_sym_76 (i : Fin 4) (k : ℤ) : ℂ := ((3 * k + (i : ℕ) : ℤ) : ℂ)

def aux_sym_314 (n : ℤ) : Set ℂ := {u | (n : ℝ) < u.re ∧ u.re < n + 1}

theorem aux_lem_26322 (n : ℤ) : IsOpen (aux_sym_314 n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def aux_sym_204 (u : ℂ) : Fin 4 × ℤ := (⟨(⌊u.re⌋ % 4).toNat, by omega⟩, ⌊u.re⌋ / 4)

theorem aux_eq_lem_3233 {u : ℂ} {i : Fin 4} {k : ℤ} (hu : u ∈ aux_sym_314 (4 * k + (i : ℕ))) : aux_sym_204 u = (i, k) := by
  have hf : ⌊u.re⌋ = 4 * k + (i : ℕ) := by
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hu
    push_cast at h1 h2 ⊢
    exact ⟨h1.le, h2⟩
  have hi := i.2
  simp only [aux_sym_204, hf, Prod.mk.injEq]
  constructor
  · ext; simp only; omega
  · omega

theorem iff_of_complex_lem_15 {u : ℂ} {i : Fin 4} {k : ℤ} :
    u ∈ aux_sym_314 (4 * k + (i : ℕ)) ↔ u - aux_sym_76 i k ∈ aux_sym_314 k := by
  simp only [aux_sym_314, aux_sym_76, Set.mem_ofPred_eq, Complex.sub_re, Complex.intCast_re]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def aux_sym_2433 (U : Fin 4 → Set ℂ) (p : Fin 4 × ℤ) : Set ℂ :=
  aux_sym_314 (4 * p.2 + (p.1 : ℕ)) ∩ (fun u => u - aux_sym_76 p.1 p.2) ⁻¹' U p.1

def aux_sym_6434 (U : Fin 4 → Set ℂ) : Set ℂ := ⋃ p, aux_sym_2433 U p

def aux_sym_113 {β : Type} (F : Fin 4 → ℂ → β) (u : ℂ) : β := F (aux_sym_204 u).1 (u - aux_sym_76 (aux_sym_204 u).1 (aux_sym_204 u).2)

theorem of_complex_lem_701 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) : IsOpen (aux_sym_6434 U) :=
  isOpen_iUnion fun p => (aux_lem_26322 _).inter ((hU p.1).preimage (by fun_prop))

theorem aux_eq_lem_9179 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ aux_sym_314 (4 * k + (i : ℕ))) : aux_sym_113 F u = F i (u - aux_sym_76 i k) := by
  simp only [aux_sym_113, aux_eq_lem_3233 hu]

theorem nhds_of_complex_lem_7 {β : Type} (F : Fin 4 → ℂ → β) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ aux_sym_314 (4 * k + (i : ℕ))) : aux_sym_113 F =ᶠ[nhds u] fun v => F i (v - aux_sym_76 i k) :=
  Filter.eventually_of_mem ((aux_lem_26322 _).mem_nhds hu) fun _ aux_sym_6589 => aux_eq_lem_9179 F aux_sym_6589

theorem iff_of_complex_lem_69 {U : Fin 4 → Set ℂ} {u : ℂ} :
    u ∈ aux_sym_6434 U ↔ ∃ (i : Fin 4) (k : ℤ), u ∈ aux_sym_314 (4 * k + (i : ℕ)) ∧ u - aux_sym_76 i k ∈ U i := by
  simp only [aux_sym_6434, aux_sym_2433, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Prod.exists]

theorem aux_lem_8247 (Φ : Fin 4 → ℂ → ℂ) {u : ℂ} {i : Fin 4} {k : ℤ}
    (hu : u ∈ aux_sym_314 (4 * k + (i : ℕ))) : deriv (aux_sym_113 Φ) u = deriv (Φ i) (u - aux_sym_76 i k) := by
  rw [(nhds_of_complex_lem_7 Φ hu).deriv_eq, deriv_comp_sub_const]

theorem complex_deriv_lem_90 {U : Fin 4 → Set ℂ} {Φ : Fin 4 → ℂ → ℂ} (hU : ∀ i, IsOpen (U i))
    (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) : DifferentiableOn ℂ (aux_sym_113 Φ) (aux_sym_6434 U) := by
  intro u hu
  obtain ⟨i, k, hs, hm⟩ := iff_of_complex_lem_69.1 hu
  have hd : DifferentiableAt ℂ (fun v => Φ i (v - aux_sym_76 i k)) u :=
    ((hΦ i _ hm).differentiableAt ((hU i).mem_nhds hm)).comp u (by fun_prop)
  exact (hd.congr_of_eventuallyEq (nhds_of_complex_lem_7 Φ hs)).differentiableWithinAt

theorem measurable_of_complex_ennreal_lem {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (aux_sym_113 h) := by
  have : aux_sym_113 h = (fun q : ℂ × ℤ =>
      h (aux_sym_204 (q.2 : ℂ)).1 (q.1 - aux_sym_76 (aux_sym_204 (q.2 : ℂ)).1 (aux_sym_204 (q.2 : ℂ)).2))
      ∘ fun u => (u, ⌊u.re⌋) := by
    funext u
    simp [aux_sym_113, aux_sym_204]
  rw [this]
  refine Measurable.comp ?_ (measurable_id.prodMk (Int.measurable_floor.comp Complex.measurable_re))
  exact measurable_from_prod_countable_left fun n =>
    (hh (aux_sym_204 (n : ℂ)).1).comp (measurable_id.sub_const (aux_sym_76 (aux_sym_204 (n : ℂ)).1 (aux_sym_204 (n : ℂ)).2))

end h_step_611

section AuxNs2807

theorem aux_lem_3025 : Pairwise (Function.onFun Disjoint aux_sym_314) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

theorem aux_sym_9942 (U : Fin 4 → Set ℂ) (i : Fin 4) (k : ℤ) :
    aux_sym_2433 U (i, k) = (fun u => u - aux_sym_76 i k) ⁻¹' (aux_sym_314 k ∩ U i) := by
  ext u
  simp only [aux_sym_2433, Set.mem_inter_iff, Set.mem_preimage, iff_of_complex_lem_15]

theorem integral_deriv_le_of_measurable_lem_2 {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i)) (Φ : Fin 4 → ℂ → ℂ)
    {h : Fin 4 → ℂ → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ u in aux_sym_6434 U, aux_sym_113 h u * ‖deriv (aux_sym_113 Φ) u‖ₑ ^ 2 ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  refine (lintegral_iUnion_le _ _).trans ?_
  have hp : ∀ p : Fin 4 × ℤ, ∫⁻ u in aux_sym_2433 U p, aux_sym_113 h u * ‖deriv (aux_sym_113 Φ) u‖ₑ ^ 2 =
      ∫⁻ z in aux_sym_314 p.2 ∩ U p.1, h p.1 z * ‖deriv (Φ p.1) z‖ₑ ^ 2 := by
    rintro ⟨i, k⟩
    have hm : MeasurableSet (aux_sym_314 k ∩ U i) := ((aux_lem_26322 k).inter (hU i)).measurableSet
    show _ = ∫⁻ z in aux_sym_314 k ∩ U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2
    rw [← (measurePreserving_sub_right volume (aux_sym_76 i k)).setLIntegral_comp_preimage hm
      (f := fun z => h i z * ‖deriv (Φ i) z‖ₑ ^ 2)
      ((hh i).mul ((measurable_deriv (Φ i)).enorm.pow_const 2)), ← aux_sym_9942]
    refine setLIntegral_congr_fun ((aux_sym_9942 U i k) ▸ hm.preimage (by fun_prop)) fun u hu => ?_
    rw [aux_eq_lem_9179 h hu.1, aux_lem_8247 Φ hu.1]
  simp_rw [hp]
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [← lintegral_iUnion (fun k => ((aux_lem_26322 k).inter (hU i)).measurableSet)
    (fun m n hmn => (aux_lem_3025 hmn).mono Set.inter_subset_left Set.inter_subset_left)]
  exact lintegral_mono_set (Set.iUnion_subset fun k => Set.inter_subset_right)

def aux_sym_51 : Set ℂ := {z | ∃ n : ℤ, z.re = n}

theorem measure_eq_zero_lem_2 : volume aux_sym_51 = 0 := by
  have hl : aux_sym_51 = ⋃ n : ℤ, Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [aux_sym_51]
  rw [hl, measure_iUnion_null_iff]
  intro n
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := {(n : ℝ)} ×ˢ Set.univ)
    ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet
  have e : Complex.measurableEquivRealProd ⁻¹' ({(n : ℝ)} ×ˢ Set.univ) =
      Complex.re ⁻¹' {(n : ℝ)} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [e] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem measure_eq_zero_of_complex_deriv_lem_2 {U : Set ℂ} {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ U) :
    volume (Φ '' (U ∩ aux_sym_51)) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    ((hΦ.mono Set.inter_subset_left).restrictScalars ℝ)
    (measure_mono_null Set.inter_subset_right measure_eq_zero_lem_2)

theorem aux_lem_11434 {U : Fin 4 → Set ℂ} (Φ : Fin 4 → ℂ → ℂ) (h : Fin 4 → ℂ → ℝ≥0∞) {T : ℂ}
    (hT : T ∉ ⋃ i, Φ i '' (U i ∩ aux_sym_51)) :
    ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑' u : {u ∈ aux_sym_6434 U | aux_sym_113 Φ u = T ∧ deriv (aux_sym_113 Φ) u ≠ 0}, aux_sym_113 h u := by
  have hl : ∀ i (z : ℂ), z ∈ U i → Φ i z = T → z.re ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro i z hz h_step_36618 ⟨n, hn⟩
    exact hT (Set.mem_iUnion.2 ⟨i, z, ⟨hz, n, hn.symm⟩, h_step_36618⟩)
  have hs : ∀ i (z : ℂ), z ∈ U i → Φ i z = T →
      z + aux_sym_76 i ⌊z.re⌋ ∈ aux_sym_314 (4 * ⌊z.re⌋ + (i : ℕ)) := by
    intro i z hz h_step_36618
    rw [iff_of_complex_lem_15, add_sub_cancel_right]
    exact ⟨lt_of_le_of_ne (Int.floor_le z.re) fun e => hl i z hz h_step_36618 ⟨_, e⟩,
      Int.lt_floor_add_one z.re⟩
  let e : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) →
      {u ∈ aux_sym_6434 U | aux_sym_113 Φ u = T ∧ deriv (aux_sym_113 Φ) u ≠ 0} := fun x =>
    ⟨x.2.1 + aux_sym_76 x.1 ⌊x.2.1.re⌋, by
      obtain ⟨i, z, hz, h_step_36618, hd⟩ := x
      have hm := hs i z hz h_step_36618
      refine ⟨iff_of_complex_lem_69.2 ⟨i, _, hm, by rwa [add_sub_cancel_right]⟩, ?_, ?_⟩
      · rw [aux_eq_lem_9179 Φ hm, add_sub_cancel_right, h_step_36618]
      · rw [aux_lem_8247 Φ hm, add_sub_cancel_right]; exact hd⟩
  have he : Function.Injective e := by
    rintro ⟨i, z, hz, h_step_36618, hd⟩ ⟨i', z', hz', h_step_6555, hd'⟩ hee
    have hu : z + aux_sym_76 i ⌊z.re⌋ = z' + aux_sym_76 i' ⌊z'.re⌋ := congrArg Subtype.val hee
    have h1 := aux_eq_lem_3233 (hs i z hz h_step_36618)
    have h2 := aux_eq_lem_3233 (hs i' z' hz' h_step_6555)
    rw [hu, h2] at h1
    obtain ⟨rfl, hk⟩ := Prod.mk.inj h1
    rw [hk] at hu
    exact Sigma.subtype_ext rfl (add_right_cancel hu)
  calc ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z
      = ∑' x : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), aux_sym_113 h (e x) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun i _ => tsum_congr fun z => ?_
        obtain ⟨z, hz, h_step_36618, hd⟩ := z
        simp only [e]
        rw [aux_eq_lem_9179 h (hs i z hz h_step_36618), add_sub_cancel_right]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective he (fun u => aux_sym_113 h u.1)

theorem integral_deriv_ne_zero_of_measurable_lem (h_step_16080 : AuxNs2278) {U : Fin 4 → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {Φ : Fin 4 → ℂ → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (Φ i) (U i)) {h : Fin 4 → ℂ → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) :
    ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, h i z ≤
      ∑ i, ∫⁻ z in U i, h i z * ‖deriv (Φ i) z‖ₑ ^ 2 := by
  have hN : volume (⋃ i, Φ i '' (U i ∩ aux_sym_51)) = 0 :=
    measure_iUnion_null fun i => measure_eq_zero_of_complex_deriv_lem_2 (hΦ i)
  calc _ ≤ ∫⁻ T, ∑' u : {u ∈ aux_sym_6434 U | aux_sym_113 Φ u = T ∧ deriv (aux_sym_113 Φ) u ≠ 0}, aux_sym_113 h u := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with T hT
        exact aux_lem_11434 Φ h hT
    _ ≤ ∫⁻ u in aux_sym_6434 U, aux_sym_113 h u * ‖deriv (aux_sym_113 Φ) u‖ₑ ^ 2 :=
        h_step_16080 _ _ _ (of_complex_lem_701 hU) (complex_deriv_lem_90 hU hΦ) (measurable_of_complex_ennreal_lem hh)
    _ ≤ _ := integral_deriv_le_of_measurable_lem_2 hU Φ hh

end AuxNs2807

section eventuallyDef_17

def complexDef_11 (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else -1

def complexDef_250 (i : Fin 4) : ℂ :=
  (if (i : ℕ) < 2 then 1 else Complex.I) * (if (i : ℕ) % 2 = 0 then 1 else -1)

theorem aux_eq_lem_2467 (i : Fin 4) : complexDef_250 i ^ 2 * complexDef_11 i = 1 := by
  fin_cases i <;> simp [complexDef_250, complexDef_11]

def aux_sym_1028 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : ℂ := complexDef_250 i * (complexDef_11 i * Gc.eval z) ^ (2⁻¹ : ℂ)

def aux_sym_94 (Gc : ℂ[X]) (i : Fin 4) : Set ℂ := {z | complexDef_11 i * Gc.eval z ∈ Complex.slitPlane}

theorem aux_lem_8765 (Gc : ℂ[X]) (i : Fin 4) : IsOpen (aux_sym_94 Gc i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul (Polynomial.continuous Gc))

theorem eval_eq_of_poly_complex_lem_3 (Gc : ℂ[X]) (i : Fin 4) (z : ℂ) : aux_sym_1028 Gc i z ^ 2 = Gc.eval z := by
  rw [aux_sym_1028, mul_pow, Complex.cpow_ofNat_inv_pow, ← mul_assoc, aux_eq_lem_2467, one_mul]

theorem ne_zero_of_poly_complex_lem_7 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ aux_sym_94 Gc i) : aux_sym_1028 Gc i z ≠ 0 := by
  intro h
  have h2 := eval_eq_of_poly_complex_lem_3 Gc i z
  rw [h, zero_pow two_ne_zero] at h2
  have : complexDef_11 i * Gc.eval z = 0 := by rw [← h2, mul_zero]
  exact Complex.slitPlane_ne_zero hz this

theorem deriv_eval_of_poly_lem_2 {Gc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ aux_sym_94 Gc i) :
    HasDerivAt (aux_sym_1028 Gc i) ((derivative Gc).eval z / (2 * aux_sym_1028 Gc i z)) z := by
  have hd : HasDerivAt (fun z => complexDef_11 i * Gc.eval z) (complexDef_11 i * (derivative Gc).eval z) z :=
    (Gc.hasDerivAt z).const_mul _
  have h := (hd.cpow_const (c := 2⁻¹) hz).const_mul (complexDef_250 i)
  refine h.congr_deriv ?_
  have hb := ne_zero_of_poly_complex_lem_7 hz
  have hs : (complexDef_11 i * Gc.eval z) ^ (2⁻¹ : ℂ) ≠ 0 := by
    intro h0; apply hb; rw [aux_sym_1028, h0, mul_zero]
  have e1 : (complexDef_11 i * Gc.eval z) ^ ((2⁻¹ : ℂ) - 1) =
      ((complexDef_11 i * Gc.eval z) ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [show (2⁻¹ : ℂ) - 1 = -2⁻¹ by norm_num, Complex.cpow_neg]
  rw [e1, aux_sym_1028]
  have hk := aux_eq_lem_2467 i
  have hbf : complexDef_250 i ≠ 0 := by
    intro h0; rw [h0] at hk; simp at hk
  generalize (complexDef_11 i * Gc.eval z) ^ (2⁻¹ : ℂ) = r at hs ⊢
  calc complexDef_250 i * (2⁻¹ * r⁻¹ * (complexDef_11 i * (derivative Gc).eval z))
      = (complexDef_250 i ^ 2 * complexDef_11 i) * (derivative Gc).eval z / (2 * (complexDef_250 i * r)) := by
        field_simp
    _ = _ := by rw [hk, one_mul]

theorem eq_of_poly_complex_lem_15 {Gc : ℂ[X]} {z w : ℂ} (hw : w ^ 2 = Gc.eval z) (h0 : w ≠ 0) :
    ∃ i, z ∈ aux_sym_94 Gc i ∧ aux_sym_1028 Gc i z = w := by
  have key : ∀ i, z ∈ aux_sym_94 Gc i → aux_sym_1028 Gc i z = w ∨ aux_sym_1028 Gc i z = -w := by
    intro i _
    have h := eval_eq_of_poly_complex_lem_3 Gc i z
    rw [← hw] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : ∀ i : Fin 4, complexDef_250 (i + 1 + 1 - 1 - 1) = complexDef_250 i := fun i => by simp
  by_cases hs : Gc.eval z ∈ Complex.slitPlane
  · have h_step_51736 : z ∈ aux_sym_94 Gc 0 := by simpa [aux_sym_94, complexDef_11] using hs
    have h_step_48525 : z ∈ aux_sym_94 Gc 1 := by simpa [aux_sym_94, complexDef_11] using hs
    rcases key 0 h_step_51736 with h | h
    · exact ⟨0, h_step_51736, h⟩
    · refine ⟨1, h_step_48525, ?_⟩
      have : aux_sym_1028 Gc 1 z = -aux_sym_1028 Gc 0 z := by simp [aux_sym_1028, complexDef_250, complexDef_11]
      rw [this, h, neg_neg]
  · have hG : Gc.eval z ≠ 0 := by rw [← hw]; exact pow_ne_zero 2 h0
    have hs' : -Gc.eval z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, ne_eq, not_not] at hs
      left
      simp only [Complex.neg_re]
      have : (Gc.eval z).re ≠ 0 := fun aux_sym_8919 => hG (Complex.ext aux_sym_8919 hs.2)
      exact neg_pos.2 (lt_of_le_of_ne hs.1 this)
    have h2' : z ∈ aux_sym_94 Gc 2 := by simpa [aux_sym_94, complexDef_11] using hs'
    have h_step_54981 : z ∈ aux_sym_94 Gc 3 := by simpa [aux_sym_94, complexDef_11] using hs'
    rcases key 2 h2' with h | h
    · exact ⟨2, h2', h⟩
    · refine ⟨3, h_step_54981, ?_⟩
      have : aux_sym_1028 Gc 3 z = -aux_sym_1028 Gc 2 z := by simp [aux_sym_1028, complexDef_250, complexDef_11]
      rw [this, h, neg_neg]

end eventuallyDef_17

section AuxNs5246

def aux_sym_8363 {R : Type} [CommRing R] (G Q S : R[X]) : R[X] :=
  2 * derivative Q * S * G - 2 * Q * derivative S * G + Q * derivative G * S

def aux_decl_818 {R : Type} [CommRing R] (P S : R[X]) : R[X] := 2 * derivative P * S - 2 * P * derivative S

theorem eq_of_poly_ring_hom_lem_23 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (G Q S : R[X]) :
    (aux_sym_8363 G Q S).map f = aux_sym_8363 (G.map f) (Q.map f) (S.map f) := by
  simp [aux_sym_8363, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem eq_of_poly_ring_hom_lem_14 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P S : R[X]) :
    (aux_decl_818 P S).map f = aux_decl_818 (P.map f) (S.map f) := by
  simp [aux_decl_818, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem aux_ne_zero_lem_14 [CharZero k] {f : k⸨X⸩} (hf : f.order < 0) :
    LaurentSeries.derivative k f ≠ 0 := by
  have aux_sym_706 : f ≠ 0 := by intro h; simp [h] at hf
  intro hd
  have h := LaurentSeries.derivative_iterate_coeff (R := k) 1 f (f.order - 1)
  simp only [Function.iterate_one, hd, HahnSeries.coeff_zero] at h
  have hc : f.coeff f.order ≠ 0 := fun h0 => aux_sym_706 (HahnSeries.coeff_order_eq_zero.1 h0)
  simp [descPochhammer_one] at h
  rcases h with h | h
  · omega
  · exact aux_sym_706 h

theorem deriv_eval_of_poly_lem_3 {Gc aux_sym_8100 aux_sym_10966 Sc : ℂ[X]} {i : Fin 4} {z : ℂ} (hz : z ∈ aux_sym_94 Gc i)
    (hS : Sc.eval z ≠ 0) :
    HasDerivAt (fun z => (aux_sym_8100.eval z + aux_sym_10966.eval z * aux_sym_1028 Gc i z) / Sc.eval z)
      (((aux_sym_8363 Gc aux_sym_10966 Sc).eval z + (aux_decl_818 aux_sym_8100 Sc).eval z * aux_sym_1028 Gc i z) /
        (2 * aux_sym_1028 Gc i z * Sc.eval z ^ 2)) z := by
  have h := ((aux_sym_8100.hasDerivAt z).add ((aux_sym_10966.hasDerivAt z).mul (deriv_eval_of_poly_lem_2 hz))).div
    (Sc.hasDerivAt z) hS
  refine h.congr_deriv ?_
  have hb := ne_zero_of_poly_complex_lem_7 hz
  have hsq := eval_eq_of_poly_complex_lem_3 Gc i z
  simp only [Pi.add_apply, Pi.mul_apply, aux_sym_8363, aux_decl_818, eval_add, eval_sub, eval_mul, eval_ofNat]
  field_simp
  linear_combination
    (2 * (derivative aux_sym_10966).eval z * Sc.eval z - 2 * aux_sym_10966.eval z * (derivative Sc).eval z) * hsq

theorem aeval_eq_of_derivation_poly_lem_3 (D : Derivation k k⸨X⸩ k⸨X⸩) {x0 aux_sym_3129 f : k⸨X⸩}
    {G s p q : k[X]} (hx : D x0 = 1) (hy : aux_sym_3129 ^ 2 = aeval x0 G)
    (hf : f * aeval x0 s = aeval x0 p + aeval x0 q * aux_sym_3129) :
    D f * (2 * aux_sym_3129 * aeval x0 s ^ 2) = aeval x0 (aux_sym_8363 G q s) + aeval x0 (aux_decl_818 p s) * aux_sym_3129 := by
  rw [aeval_eq_of_derivation_poly_lem_4 D hx hy hf]
  simp only [aux_sym_8363, aux_decl_818, map_sub, map_add, map_mul, map_ofNat]
  linear_combination (2 * aeval x0 (derivative q) * aeval x0 s -
    2 * aeval x0 q * aeval x0 (derivative s)) * hy

theorem aux_decl_353 {B : Subalgebra k K} {σ : k →+* ℂ} (ε₁ ε₂ : B →+* ℂ)
    (h₁ : ε₁.comp (algebraMap k B) = σ) (h₂ : ε₂.comp (algebraMap k B) = σ) {ι : Type}
    [Fintype ι] (φ D : B) (E : ι → B) (hφ : ε₁ φ = ε₂ φ) (hD : ε₁ D = ε₂ D) (hD0 : ε₁ D ≠ 0)
    (hE : ∀ l, ε₁ (E l) = ε₂ (E l))
    (h_step_26873 : ∀ f : B, ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l) (f : B) :
    ε₁ f = ε₂ f := by
  obtain ⟨R, hR⟩ := h_step_26873 f
  have e₁ := congrArg ε₁ hR
  have e₂ := congrArg ε₂ hR
  simp only [map_mul, map_sum, aeval_lem_50 ε₁ h₁, aeval_lem_50 ε₂ h₂] at e₁ e₂
  simp only [hφ, hE, ← e₂, hD] at e₁
  exact mul_left_cancel₀ (hD ▸ hD0) e₁

theorem aux_lem_3221 [CharZero k] (e : AuxStruct306) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : auxDef_11259 k K g)
    (h_step_26686 : ∀ f : K, ∃ c ≠ 0, laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f)) {φ : K} (hφ : (j φ).order < 0) :
    ∃ (ι : Type) (_ : Fintype ι) (D : K) (E : ι → K), D ≠ 0 ∧ laurentAlgHomDef_5 j D ∧
      (∀ l, laurentAlgHomDef_5 j (E l)) ∧ ∀ f, laurentAlgHomDef_5 j f → ∃ R : ι → k[X], D * f = ∑ l, aeval φ (R l) * E l := by
  classical
  obtain ⟨aux_sym_6778, hfd, -⟩ := hK.2 φ (alg_hom_of_laurent_lem hφ)
  obtain ⟨hfin, -, -, -, -⟩ := e.closure k K φ aux_sym_6778 hfd
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose d aux_sym_6653 h_step_12727 aux_sym_4448 using fun l : s => h_step_26686 (l.1 : K)
  refine ⟨s, inferInstance, ∏ l, d l, fun l => (∏ l, d l) * (l.1 : K),
    Finset.prod_ne_zero_iff.2 fun l _ => aux_sym_6653 l, ?_, ?_, ?_⟩
  · exact (iff_of_laurent_alg_hom_lem_12).1 (Subalgebra.prod_mem _ fun l _ => h_step_12727 l)
  · intro l
    have : (∏ l, d l) * (l.1 : K) = (∏ l' ∈ Finset.univ.erase l, d l') * (d l * l.1) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ l)]; ring
    show laurentAlgHomDef_5 j ((∏ l, d l) * (l.1 : K))
    rw [this]
    exact (iff_of_laurent_alg_hom_lem_12).1 (Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l' _ => h_step_12727 l') (aux_sym_4448 l))
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin k {φ}) f := of_laurent_alg_hom_lem_15 j hφ hf
    have hm : (⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
        Submodule.span (Algebra.adjoin k {φ}) (s : Set _) := by rw [hs]; trivial
    obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hm
    have hr' : f = ∑ a ∈ s, (r a : K) * (a : K) := by
      rw [show f = ((⟨f, hi⟩ : integralClosure (Algebra.adjoin k {φ}) K) : K) from rfl, ← hr]
      simp [Algebra.smul_def]
    choose R hR using fun l : s => (AlgHom.mem_range _).1
      (show (r l : K) ∈ (aeval (R := k) φ).range by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (r l).2)
    refine ⟨R, ?_⟩
    rw [hr', Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hR l]; ring

theorem of_complex_lem_30 [CharZero k] (e : AuxStruct306) (j : K →ₐ[k] k⸨X⸩) {g : ℕ} (hK : auxDef_11259 k K g)
    {φ : K} (hφ : (j φ).order < 0) (h_step_44134 : laurentAlgHomDef_5 j φ) (σ : k →+* ℂ) {u : K} (hu0 : u ≠ 0)
    (huo : laurentAlgHomDef_5 j u) :
    {T : ℂ | ∃ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ ∧
      χ ⟨j φ, mem_of_laurent_alg_hom_lem j h_step_44134⟩ = T ∧ pull j χ ⟨u, huo⟩ = 0}.Countable := by
  obtain ⟨P, hP0, q, h_step_49821, hP⟩ := poly_aeval_ne_zero_of_laurent_lem_2 e j hK hφ h_step_44134 hu0 huo
  refine (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero (f := σ) hP0)).countable.mono ?_
  rintro T ⟨χ, hχ, rfl, h0⟩
  exact eq_zero_of_poly_alg_hom_lem_5 (pull j χ) (aux_eq_lem_8272 j χ hχ) h_step_44134 huo h_step_49821 hP h0

theorem norm_le_of_complex_lem_37 {p w d G : ℂ} (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 ≤ ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
  by_cases hd : d = 0
  · simp [hd]
  refine le_of_eq ?_
  calc ‖p / (w * d)‖ₑ ^ 2 * ‖d‖ₑ ^ 2 = ‖p ^ 2 * (w ^ 2)⁻¹‖ₑ := by
        rw [← enorm_pow, ← enorm_pow, ← enorm_mul]
        congr 1
        field_simp
    _ = ‖p‖ₑ ^ 2 / ‖G‖ₑ := by
        rw [enorm_mul, enorm_pow, hw, enorm_inv (hw ▸ pow_ne_zero 2 hw0), div_eq_mul_inv]

theorem aux_lem_14704 {h_step_30906 h_step_1269 h_step_13764 aux_sym_874 aux_sym_1601 aux_sym_10678 N2 w : ℂ} (aux_sym_4289 : h_step_13764 ≠ 0) (hS : aux_sym_1601 ≠ 0) (hw : w ≠ 0)
    (hd : h_step_30906 + h_step_1269 * w ≠ 0) (hp : aux_sym_10678 + N2 * w ≠ 0) (hm : aux_sym_10678 - N2 * w ≠ 0) :
    (h_step_30906 * (2 * aux_sym_874 * aux_sym_1601 ^ 2 * aux_sym_10678) + h_step_1269 * -(2 * aux_sym_874 * aux_sym_1601 ^ 2 * N2) * w ^ 2 +
      (h_step_30906 * -(2 * aux_sym_874 * aux_sym_1601 ^ 2 * N2) + h_step_1269 * (2 * aux_sym_874 * aux_sym_1601 ^ 2 * aux_sym_10678)) * w) /
        (h_step_13764 * (aux_sym_10678 ^ 2 - N2 ^ 2 * w ^ 2)) / ((h_step_30906 + h_step_1269 * w) / h_step_13764) =
      aux_sym_874 / (w * ((aux_sym_10678 + N2 * w) / (2 * w * aux_sym_1601 ^ 2))) := by
  have e : h_step_30906 * (2 * aux_sym_874 * aux_sym_1601 ^ 2 * aux_sym_10678) + h_step_1269 * -(2 * aux_sym_874 * aux_sym_1601 ^ 2 * N2) * w ^ 2 +
      (h_step_30906 * -(2 * aux_sym_874 * aux_sym_1601 ^ 2 * N2) + h_step_1269 * (2 * aux_sym_874 * aux_sym_1601 ^ 2 * aux_sym_10678)) * w =
      2 * aux_sym_874 * aux_sym_1601 ^ 2 * (h_step_30906 + h_step_1269 * w) * (aux_sym_10678 - N2 * w) := by ring
  have e2 : aux_sym_10678 ^ 2 - N2 ^ 2 * w ^ 2 = (aux_sym_10678 + N2 * w) * (aux_sym_10678 - N2 * w) := by ring
  have hm' : aux_sym_10678 - w * N2 ≠ 0 := by rwa [mul_comm w]
  have hp' : aux_sym_10678 + w * N2 ≠ 0 := by rwa [mul_comm w]
  rw [e, e2]
  field_simp

end AuxNs5246

end AuxNs5478

theorem AuxNs5478 : auxDef_7350 := by
  intro e aux_sym_10181 aux_sym_9307 h_step_16080 k K _ _ _ _ g G p x y a b j hG hH hgen hat hp σ h_step_42243
  classical
  obtain ⟨h2, hsep, aux_sym_8921, -⟩ := hG
  have h_step_51548 : 0 < G.natDegree := by omega
  have aux_sym_7803 : 2 ≤ G.natDegree := by omega
  have h_step_41509 : G ≠ 0 := fun h => by simp [h] at aux_sym_8921
  obtain ⟨h_step_35945, hy, -⟩ := id hH
  have hax : ∀ r : k[X], r ≠ 0 → aeval x r ≠ 0 := fun r hr h => h_step_35945 ⟨r, hr, h⟩
  have hy0 : y ≠ 0 := by
    intro h; apply hax G h_step_41509; rw [← hy, h, zero_pow two_ne_zero]
  have ht : (j (x - algebraMap k K a)).order = 1 := by
    rw [map_sub, AlgHom.commutes, hat.1, add_sub_cancel_left]; simp
  obtain ⟨aux_sym_5027, h_step_44134, hφ⟩ := e.aux_sym_4383 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, -, h_step_26686⟩ := e.aux_sym_7455 k K g j hgen ⟨_, ht⟩
  obtain ⟨aux_sym_7039, -⟩ := e.aux_sym_2113 k K g j hgen ⟨_, ht⟩
  obtain ⟨-, hind, hrep⟩ := aux_sym_9307 k K G x y h2 hsep h_step_51548 hH
  obtain ⟨c1, h_step_25428, h_step_46382, h_step_51566⟩ := h_step_26686 x
  obtain ⟨c2, h_step_33191, h_step_21691, h_step_14572⟩ := h_step_26686 y
  have hc0 : c1 * c2 ≠ 0 := mul_ne_zero h_step_25428 h_step_33191
  have aux_sym_8282 : c1 * c2 ∈ AuxNs5478.aux_sym_90 j := Subalgebra.mul_mem _ h_step_46382 h_step_21691
  have hcx : c1 * c2 * x ∈ AuxNs5478.aux_sym_90 j := by
    rw [show c1 * c2 * x = c1 * x * c2 by ring]; exact Subalgebra.mul_mem _ h_step_51566 h_step_21691
  have h_step_52055 : c1 * c2 * y ∈ AuxNs5478.aux_sym_90 j := by
    rw [show c1 * c2 * y = c1 * (c2 * y) by ring]; exact Subalgebra.mul_mem _ h_step_46382 h_step_14572
  obtain ⟨⟨P, Q, S, hS0, h_step_16293⟩, -⟩ := hrep aux_sym_5027
  obtain ⟨D, hD⟩ := aux_sym_10181 k
  have h_step_14152 : D (j x) = 1 := by
    rw [hat.1, map_add, D.map_algebraMap, zero_add, hD, AuxNs5478.laurent_eq_lem_5]
  have h_step_52459 : (j y) ^ 2 = aeval (j x) G := by rw [← map_pow, hy, aeval_algHom_apply]
  have h_step_33343 : j aux_sym_5027 * aeval (j x) S = aeval (j x) P + aeval (j x) Q * j y := by
    simpa [← aeval_algHom_apply] using congrArg j h_step_16293
  have h_step_12153 := AuxNs5478.aeval_eq_of_derivation_poly_lem_3 D h_step_14152 h_step_52459 h_step_33343
  set n1 := AuxNs5478.aux_sym_8363 G Q S with hn1
  set aux_sym_6544 := AuxNs5478.aux_decl_818 P S with hn2
  set ν := aeval x n1 + aeval x aux_sym_6544 * y with hν
  have h_step_24282 : j ν = aeval (j x) n1 + aeval (j x) aux_sym_6544 * j y := by
    simp only [hν, map_add, map_mul, ← aeval_algHom_apply]
  have hS1 : aeval x S ≠ 0 := hax S hS0
  have h_step_47315 : aeval (j x) S ≠ 0 := by rw [aeval_algHom_apply]; exact (map_ne_zero j).2 hS1
  have h_step_22707 : j y ≠ 0 := (map_ne_zero j).2 hy0
  have h_step_33759 : D (j aux_sym_5027) ≠ 0 := by rw [hD]; exact AuxNs5478.aux_ne_zero_lem_14 hφ
  have h_step_12390 : ν ≠ 0 := by
    intro h
    have h' : j ν = 0 := by rw [h, map_zero]
    rw [h_step_24282, ← h_step_12153] at h'
    have h_step_36067 : (2 : k⸨X⸩) ≠ 0 := by
      have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
    exact mul_ne_zero h_step_33759 (mul_ne_zero (mul_ne_zero h_step_36067 h_step_22707) (pow_ne_zero 2 h_step_47315)) h'
  have hν' : aeval x n1 - aeval x aux_sym_6544 * y ≠ 0 := by
    intro h
    have h' := hind n1 (-aux_sym_6544) (by rw [map_neg]; linear_combination h)
    apply h_step_12390; rw [hν, h'.1, neg_eq_zero.1 h'.2]; simp
  set m := n1 ^ 2 - aux_sym_6544 ^ 2 * G with h_step_20199
  have hm : aeval x m = ν * (aeval x n1 - aeval x aux_sym_6544 * y) := by
    simp only [h_step_20199, hν, map_sub, map_mul, map_pow]; linear_combination (aeval x aux_sym_6544) ^ 2 * hy
  have hm0 : aeval x m ≠ 0 := by rw [hm]; exact mul_ne_zero h_step_12390 hν'
  set f := 2 * aeval x p * aeval x S ^ 2 / ν with h_step_21895
  have hfr : f * aeval x m = aeval x (2 * p * S ^ 2 * n1) +
      aeval x (-(2 * p * S ^ 2 * aux_sym_6544)) * y := by
    rw [hm, h_step_21895]; simp only [map_mul, map_neg, map_pow, map_ofNat]; field_simp; ring
  obtain ⟨d, aux_sym_6653, h_step_12727, h_step_37248⟩ := h_step_26686 f
  obtain ⟨⟨pd, aux_sym_10135, sd, h_step_26338, hdr⟩, -⟩ := hrep d
  set A := 2 * p * S ^ 2 * n1 with hA
  set B := -(2 * p * S ^ 2 * aux_sym_6544) with hB
  have h_step_32883 : d * f * aeval x (sd * m) = aeval x (pd * A + aux_sym_10135 * B * G) +
      aeval x (pd * B + aux_sym_10135 * A) * y := by
    have e1 : d * f * aeval x (sd * m) = (d * aeval x sd) * (f * aeval x m) := by
      rw [map_mul]; ring
    rw [e1, hdr, hfr]
    simp only [map_add, map_mul]
    linear_combination (aeval x aux_sym_10135 * aeval x B) * hy
  have hφA : j aux_sym_5027 ∈ regularOff_2 j := AuxNs5478.mem_of_laurent_alg_hom_lem j h_step_44134
  have h_step_8017 : j d ∈ regularOff_2 j := AuxNs5478.mem_of_laurent_alg_hom_lem j h_step_12727
  have h_step_15760 : j (d * f) ∈ regularOff_2 j := AuxNs5478.mem_of_laurent_alg_hom_lem j h_step_37248
  refine ⟨⟨j aux_sym_5027, hφA⟩, ⟨j (d * f), h_step_15760⟩, ⟨j d, h_step_8017⟩, ?_, ?_, ?_⟩
  · intro h; exact aux_sym_6653 ((map_eq_zero j).1 (congrArg Subtype.val h))
  · show j d * j (aeval x p / y) = j (d * f) * LaurentSeries.derivative k (j aux_sym_5027) ^ 1
    rw [pow_one, ← hD]
    have aux_sym_8036 : 2 * j y * aeval (j x) S ^ 2 ≠ 0 := by
      have h_step_36067 : (2 : k⸨X⸩) ≠ 0 := by
        have := (map_ne_zero (algebraMap k k⸨X⸩)).2 h2; rwa [map_ofNat] at this
      exact mul_ne_zero (mul_ne_zero h_step_36067 h_step_22707) (pow_ne_zero 2 h_step_47315)
    have h_step_40489 : D (j aux_sym_5027) = j (ν / (2 * y * aeval x S ^ 2)) := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, ← aeval_algHom_apply, eq_div_iff aux_sym_8036,
        h_step_24282]
      exact h_step_12153
    rw [h_step_40489, ← map_mul, ← map_mul]
    congr 1
    have h2K : (2 : K) ≠ 0 := by
      have := (map_ne_zero (algebraMap k K)).2 h2; rwa [map_ofNat] at this
    rw [h_step_21895]
    field_simp
  · have hex : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp only [hex, ENNReal.rpow_natCast]
    obtain ⟨ι, _, aux_sym_4596, E, h_step_2705, h_step_33154, h_step_50586, h_step_26873⟩ := AuxNs5478.aux_lem_3221 e j hgen h_step_26686 hφ
    obtain ⟨⟨aux_sym_2382, h_step_55642, h_step_31792, h_step_25007, h_step_21353⟩, -⟩ := hrep aux_sym_4596
    choose pE h_step_43461 aux_sym_4639 h_step_30696 h_step_52888 using fun l => (hrep (E l)).1
    set c := c1 * c2 with h_step_47321
    set Gc := G.map σ with h_step_32086
    set aux_sym_8100 := P.map σ with hPc
    set aux_sym_10966 := Q.map σ with aux_sym_9943
    set Sc := S.map σ with hSc
    set pc := p.map σ with hpc
    let U : Fin 4 → Set ℂ := fun i => AuxNs5478.aux_sym_94 Gc i ∩ {z | Sc.eval z ≠ 0}
    let Φ : Fin 4 → ℂ → ℂ := fun i z => (aux_sym_8100.eval z + aux_sym_10966.eval z * AuxNs5478.aux_sym_1028 Gc i z) / Sc.eval z
    let hh : Fin 4 → ℂ → ℝ≥0∞ := fun i z =>
      ‖pc.eval z / (AuxNs5478.aux_sym_1028 Gc i z * deriv (Φ i) z)‖ₑ ^ 2
    have hUo : ∀ i, IsOpen (U i) := fun i =>
      (AuxNs5478.aux_lem_8765 Gc i).inter (isOpen_ne_fun (Polynomial.continuous _) continuous_const)
    have h_step_26462 : ∀ i, DifferentiableOn ℂ (Φ i) (U i) := fun i z hz =>
      (AuxNs5478.deriv_eval_of_poly_lem_3 hz.1 hz.2).differentiableAt.differentiableWithinAt
    have h_step_47644 : ∀ i, Measurable (hh i) := fun i => by
      have h_step_42392 : Measurable (AuxNs5478.aux_sym_1028 Gc i) := by
        unfold AuxNs5478.aux_sym_1028
        exact measurable_const.mul
          ((measurable_const.mul (Polynomial.continuous Gc).measurable).pow_const _)
      exact ((Polynomial.continuous _).measurable.div
        (h_step_42392.mul (measurable_deriv _))).enorm.pow_const 2
    have h_step_30613 : ∀ r : k[X], c ^ r.natDegree * aeval x r ∈ AuxNs5478.aux_sym_90 j := fun r =>
      AuxNs5478.aeval_mem_lem_14 aux_sym_8282 hcx r le_rfl
    have h_step_11206 : ∀ r : k[X], r ≠ 0 → c ^ r.natDegree * aeval x r ≠ 0 := fun r hr =>
      mul_ne_zero (pow_ne_zero _ hc0) (hax r hr)
    have hmp : m ≠ 0 := fun h => hm0 (by rw [h, map_zero])
    let good : (regularOff_2 j →+* ℂ) → Prop := fun χ =>
      AuxNs5478.pull j χ ⟨c, aux_sym_8282⟩ ≠ 0 ∧ AuxNs5478.pull j χ ⟨c * y, h_step_52055⟩ ≠ 0 ∧
      AuxNs5478.pull j χ ⟨_, h_step_30613 S⟩ ≠ 0 ∧ AuxNs5478.pull j χ ⟨_, h_step_30613 m⟩ ≠ 0 ∧
      AuxNs5478.pull j χ ⟨d, h_step_12727⟩ ≠ 0 ∧ AuxNs5478.pull j χ ⟨_, h_step_30613 sd⟩ ≠ 0 ∧
      AuxNs5478.pull j χ ⟨aux_sym_4596, h_step_33154⟩ ≠ 0 ∧ AuxNs5478.pull j χ ⟨_, h_step_30613 h_step_31792⟩ ≠ 0 ∧
      ∀ l, AuxNs5478.pull j χ ⟨_, h_step_30613 (aux_sym_4639 l)⟩ ≠ 0
    let aux_sym_8494 : Set ℂ := {T | ∃ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ ∧
      χ ⟨j aux_sym_5027, hφA⟩ = T ∧ ¬ good χ}
    have h_step_21078 : aux_sym_8494.Countable := by
      have Z := fun (u : K) (hu0 : u ≠ 0) (huo : laurentAlgHomDef_5 j u) =>
        AuxNs5478.of_complex_lem_30 e j hgen hφ h_step_44134 σ hu0 huo
      refine (((((((((Z _ hc0 aux_sym_8282).union (Z _ (mul_ne_zero hc0 hy0) h_step_52055)).union
        (Z _ (h_step_11206 S hS0) (h_step_30613 S))).union (Z _ (h_step_11206 m hmp) (h_step_30613 m))).union
        (Z _ aux_sym_6653 h_step_12727)).union (Z _ (h_step_11206 sd h_step_26338) (h_step_30613 sd))).union (Z _ h_step_2705 h_step_33154)).union
        (Z _ (h_step_11206 h_step_31792 h_step_25007) (h_step_30613 h_step_31792))).union
        (Set.countable_iUnion fun l => Z _ (h_step_11206 (aux_sym_4639 l) (h_step_30696 l)) (h_step_30613 (aux_sym_4639 l)))).mono ?_
      rintro T ⟨χ, h1, h2, hg⟩
      simp only [good, not_and_or, not_not, not_forall] at hg
      rcases hg with h | h | h | h | h | h | h | h | ⟨l, h⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩))))
      · exact Or.inl (Or.inl (Or.inr (⟨χ, h1, h2, h⟩)))
      · exact Or.inl (Or.inr (⟨χ, h1, h2, h⟩))
      · exact Or.inr (Set.mem_iUnion.2 ⟨l, ⟨χ, h1, h2, h⟩⟩)
    have h_step_23817 : ∀ T, T ∉ aux_sym_8494 → (∑' χ : {χ : regularOff_2 j →+* ℂ //
        χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ ⟨j aux_sym_5027, hφA⟩ = T},
          ‖χ.1 ⟨j (d * f), h_step_15760⟩ / χ.1 ⟨j d, h_step_8017⟩‖ₑ ^ 2) ≤
        ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
      intro T hT
      have h_step_52168 : ∀ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ →
          χ ⟨j aux_sym_5027, hφA⟩ = T → good χ :=
        fun χ h1 h2 => by_contra fun hg => hT ⟨χ, h1, h2, hg⟩
      let zc : (regularOff_2 j →+* ℂ) → ℂ := fun χ =>
        AuxNs5478.pull j χ ⟨c * x, hcx⟩ / AuxNs5478.pull j χ ⟨c, aux_sym_8282⟩
      let aux_sym_1733 : (regularOff_2 j →+* ℂ) → ℂ := fun χ =>
        AuxNs5478.pull j χ ⟨c * y, h_step_52055⟩ / AuxNs5478.pull j χ ⟨c, aux_sym_8282⟩
      have key : ∀ χ : {χ : regularOff_2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ ⟨j aux_sym_5027, hφA⟩ = T},
          ∃ i : Fin 4, ∃ hz : zc χ.1 ∈ U i, Φ i (zc χ.1) = T ∧ deriv (Φ i) (zc χ.1) ≠ 0 ∧
            AuxNs5478.aux_sym_1028 Gc i (zc χ.1) = aux_sym_1733 χ.1 ∧
            ‖χ.1 ⟨j (d * f), h_step_15760⟩ / χ.1 ⟨j d, h_step_8017⟩‖ₑ ^ 2 = hh i (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩
        obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := h_step_52168 χ h1 h2
        have hε := AuxNs5478.aux_eq_lem_8272 j χ h1
        have aux_sym_5848 := AuxNs5478.aux_eq_lem_1838 (AuxNs5478.pull j χ) aux_sym_8282 hcx hε h_step_52055 hy aux_sym_7803 g1
        have hw0 : aux_sym_1733 χ ≠ 0 := div_ne_zero g2 g1
        obtain ⟨i, hzi, h_step_42392⟩ := AuxNs5478.eq_of_poly_complex_lem_15 aux_sym_5848 hw0
        have ev := fun r : k[X] =>
          AuxNs5478.eval_of_poly_alg_hom_lem (AuxNs5478.pull j χ) aux_sym_8282 hcx hε r (le_refl r.natDegree) g1
        have h_step_40194 : Sc.eval (zc χ) ≠ 0 := by
          intro h0; apply aux_sym_8244; rw [ev S, h0, mul_zero]
        have h_step_51707 : (m.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply aux_sym_10718; rw [ev m, h0, mul_zero]
        have h_step_47724 : (sd.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply aux_sym_4651; rw [ev sd, h0, mul_zero]
        have h_step_47166 := AuxNs5478.eval_eq_of_poly_alg_hom_lem_2 (AuxNs5478.pull j χ) aux_sym_8282 hcx hε h_step_52055 h_step_44134 h_step_16293 g1 h_step_40194
        have h_step_24935 := AuxNs5478.eval_eq_of_poly_alg_hom_lem_2 (AuxNs5478.pull j χ) aux_sym_8282 hcx hε h_step_52055 h_step_12727 hdr g1 h_step_47724
        have h_step_42398 := AuxNs5478.eval_eq_of_poly_alg_hom_lem_2 (AuxNs5478.pull j χ) aux_sym_8282 hcx hε h_step_52055 h_step_37248 h_step_32883 g1
          (by rw [Polynomial.map_mul, eval_mul]; exact mul_ne_zero h_step_47724 h_step_51707)
        have aux_sym_2511 := (AuxNs5478.deriv_eval_of_poly_lem_3 (aux_sym_8100 := aux_sym_8100) (aux_sym_10966 := aux_sym_10966) hzi h_step_40194).deriv
        have hN : (m.map σ).eval (zc χ) = (AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) ^ 2 -
            (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) ^ 2 * Gc.eval (zc χ) := by
          simp only [h_step_20199, hn1, hn2, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            AuxNs5478.eq_of_poly_ring_hom_lem_23, AuxNs5478.eq_of_poly_ring_hom_lem_14, eval_sub, eval_mul, eval_pow]
          rfl
        have h_step_13645 : (AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) +
            (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) * aux_sym_1733 χ ≠ 0 := by
          intro h0; apply h_step_51707; rw [hN, ← aux_sym_5848]; linear_combination
            ((AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) - (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) * aux_sym_1733 χ) * h0
        have h_step_16700 : (AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) -
            (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) * aux_sym_1733 χ ≠ 0 := by
          intro h0; apply h_step_51707; rw [hN, ← aux_sym_5848]; linear_combination
            ((AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) + (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) * aux_sym_1733 χ) * h0
        have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
        refine ⟨i, ⟨hzi, h_step_40194⟩, ?_, ?_, h_step_42392, ?_⟩
        · show (aux_sym_8100.eval _ + aux_sym_10966.eval _ * AuxNs5478.aux_sym_1028 Gc i _) / Sc.eval _ = T
          rw [h_step_42392]
          exact h_step_47166.symm.trans h2
        · show deriv (fun z => (aux_sym_8100.eval z + aux_sym_10966.eval z * AuxNs5478.aux_sym_1028 Gc i z) / Sc.eval z)
            (zc χ) ≠ 0
          rw [aux_sym_2511, h_step_42392]
          exact div_ne_zero h_step_13645 (mul_ne_zero (mul_ne_zero h2C hw0) (pow_ne_zero 2 h_step_40194))
        · show ‖χ ⟨j (d * f), h_step_15760⟩ / χ ⟨j d, h_step_8017⟩‖ₑ ^ 2 = ‖pc.eval (zc χ) /
            (AuxNs5478.aux_sym_1028 Gc i (zc χ) * deriv (fun z => (aux_sym_8100.eval z + aux_sym_10966.eval z *
              AuxNs5478.aux_sym_1028 Gc i z) / Sc.eval z) (zc χ))‖ₑ ^ 2
          congr 2
          have ha : χ ⟨j (d * f), h_step_15760⟩ = AuxNs5478.pull j χ ⟨d * f, h_step_37248⟩ := rfl
          have hb : χ ⟨j d, h_step_8017⟩ = AuxNs5478.pull j χ ⟨d, h_step_12727⟩ := rfl
          have hnum : (pd.map σ).eval (zc χ) + (aux_sym_10135.map σ).eval (zc χ) * aux_sym_1733 χ ≠ 0 := by
            intro h0; apply aux_sym_1654; rw [h_step_24935, h0, zero_div]
          rw [ha, hb, h_step_42398, h_step_24935, aux_sym_2511, h_step_42392]
          have h_step_13367 : aux_sym_1733 χ ^ 2 = (G.map σ).eval (zc χ) := aux_sym_5848
          have h_step_5105 : (AuxNs5478.aux_sym_8363 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) +
              (AuxNs5478.aux_decl_818 (P.map σ) (S.map σ)).eval (zc χ) * aux_sym_1733 χ ≠ 0 := h_step_13645
          have h_step_16783 : (AuxNs5478.aux_sym_8363 (G.map σ) (Q.map σ) (S.map σ)).eval (zc χ) -
              (AuxNs5478.aux_decl_818 (P.map σ) (S.map σ)).eval (zc χ) * aux_sym_1733 χ ≠ 0 := h_step_16700
          have h_step_6674 : (S.map σ).eval (zc χ) ≠ 0 := h_step_40194
          have h_step_7257 : (A.map σ).eval (zc χ) = 2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) := by
            rw [hA, hn1]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat, eval_mul,
              eval_pow, eval_ofNat, AuxNs5478.eq_of_poly_ring_hom_lem_23]
            rfl
          have h_step_21099 : (B.map σ).eval (zc χ) = -(2 * pc.eval (zc χ) * Sc.eval (zc χ) ^ 2 *
              (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ)) := by
            rw [hB, hn2]
            simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_ofNat, eval_neg, eval_mul, eval_pow, eval_ofNat, AuxNs5478.eq_of_poly_ring_hom_lem_14]
            rfl
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          have h_step_43525 : (AuxNs5478.aux_sym_8363 Gc aux_sym_10966 Sc).eval (zc χ) ^ 2 -
              (AuxNs5478.aux_decl_818 aux_sym_8100 Sc).eval (zc χ) ^ 2 * aux_sym_1733 χ ^ 2 ≠ 0 := by
            rw [aux_sym_5848]; rwa [hN] at h_step_51707
          rw [h_step_7257, h_step_21099, hN, ← h_step_13367]
          exact AuxNs5478.aux_lem_14704 h_step_47724 h_step_40194 hw0 hnum h_step_13645 h_step_16700
      have aux_sym_4336 : ∀ χ : {χ : regularOff_2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ ⟨j aux_sym_5027, hφA⟩ = T},
          ∀ (u : K) (hu : u ∈ AuxNs5478.aux_sym_90 j) (pu aux_sym_7971 aux_sym_6786 : k[X]),
          u * aeval x aux_sym_6786 = aeval x pu + aeval x aux_sym_7971 * y →
          AuxNs5478.pull j χ.1 ⟨_, h_step_30613 aux_sym_6786⟩ ≠ 0 →
          AuxNs5478.pull j χ.1 ⟨u, hu⟩ = ((pu.map σ).eval (zc χ.1) +
            (aux_sym_7971.map σ).eval (zc χ.1) * aux_sym_1733 χ.1) / (aux_sym_6786.map σ).eval (zc χ.1) := by
        rintro ⟨χ, h1, h2⟩ u hu pu aux_sym_7971 aux_sym_6786 hr aux_sym_8036
        have hε := AuxNs5478.aux_eq_lem_8272 j χ h1
        have g1 := (h_step_52168 χ h1 h2).1
        have aux_sym_2965 : (aux_sym_6786.map σ).eval (zc χ) ≠ 0 := by
          intro h0; apply aux_sym_8036
          rw [AuxNs5478.eval_of_poly_alg_hom_lem (AuxNs5478.pull j χ) aux_sym_8282 hcx hε aux_sym_6786 le_rfl g1, h0,
            mul_zero]
        exact AuxNs5478.eval_eq_of_poly_alg_hom_lem_2 (AuxNs5478.pull j χ) aux_sym_8282 hcx hε h_step_52055 hu hr g1 aux_sym_2965
      choose ii hzi h_step_18790 hdi hwi hsum using key
      let emb : {χ : regularOff_2 j →+* ℂ //
          χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ ⟨j aux_sym_5027, hφA⟩ = T} →
          (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) :=
        fun χ => ⟨ii χ, zc χ.1, hzi χ, h_step_18790 χ, hdi χ⟩
      have h_step_13798 : Function.Injective emb := by
        intro h_step_41719 h_step_26876 h12
        have hi : ii h_step_41719 = ii h_step_26876 := congrArg Sigma.fst h12
        have hz : zc h_step_41719.1 = zc h_step_26876.1 :=
          congrArg (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => (s.2 : ℂ)) h12
        have hw : aux_sym_1733 h_step_41719.1 = aux_sym_1733 h_step_26876.1 := by rw [← hwi h_step_41719, ← hwi h_step_26876, hi, hz]
        obtain ⟨-, -, -, -, -, -, h_step_6715, h_step_39455, h_step_19845⟩ := h_step_52168 h_step_41719.1 h_step_41719.2.1 h_step_41719.2.2
        obtain ⟨-, -, -, -, -, -, -, h_step_11518, h_step_37506⟩ := h_step_52168 h_step_26876.1 h_step_26876.2.1 h_step_26876.2.2
        have h_step_30175 := AuxNs5478.aux_decl_353 (AuxNs5478.pull j h_step_41719.1) (AuxNs5478.pull j h_step_26876.1)
          (AuxNs5478.aux_eq_lem_8272 j h_step_41719.1 h_step_41719.2.1) (AuxNs5478.aux_eq_lem_8272 j h_step_26876.1 h_step_26876.2.1)
          ⟨aux_sym_5027, h_step_44134⟩ ⟨aux_sym_4596, h_step_33154⟩ (fun l => ⟨E l, h_step_50586 l⟩) (h_step_41719.2.2.trans h_step_26876.2.2.symm)
          (by rw [aux_sym_4336 h_step_41719 aux_sym_4596 h_step_33154 aux_sym_2382 h_step_55642 h_step_31792 h_step_21353 h_step_39455, aux_sym_4336 h_step_26876 aux_sym_4596 h_step_33154 aux_sym_2382 h_step_55642 h_step_31792 h_step_21353 h_step_11518, hz, hw])
          h_step_6715
          (fun l => by
            rw [aux_sym_4336 h_step_41719 (E l) (h_step_50586 l) (pE l) (h_step_43461 l) (aux_sym_4639 l) (h_step_52888 l) (h_step_19845 l),
              aux_sym_4336 h_step_26876 (E l) (h_step_50586 l) (pE l) (h_step_43461 l) (aux_sym_4639 l) (h_step_52888 l) (h_step_37506 l), hz, hw])
          (fun f => by
            obtain ⟨R, hR⟩ := h_step_26873 f.1 f.2
            refine ⟨R, Subtype.ext ?_⟩
            simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum,
              Polynomial.aeval_subalgebra_coe]
            exact hR)
        apply Subtype.ext
        ext v
        obtain ⟨f, hfo, hfv⟩ := (aux_sym_7039 v.1).1 v.2
        have aux_sym_6589 : v = ⟨j f, AuxNs5478.mem_of_laurent_alg_hom_lem j hfo⟩ := Subtype.ext hfv.symm
        rw [aux_sym_6589]
        exact h_step_30175 ⟨f, hfo⟩
      calc _ = ∑' χ, (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) =>
            hh s.1 s.2) (emb χ) := tsum_congr fun χ => hsum χ
        _ ≤ ∑' s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}), hh s.1 s.2 :=
            ENNReal.tsum_comp_le_tsum_of_injective h_step_13798
              (fun s : (Σ i, {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}) => hh s.1 s.2)
        _ = _ := by rw [ENNReal.tsum_sigma', tsum_fintype]
    calc _ ≤ ∫⁻ T, ∑ i, ∑' z : {z ∈ U i | Φ i z = T ∧ deriv (Φ i) z ≠ 0}, hh i z := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h_step_21078.measure_zero volume)] with T hT
          exact h_step_23817 T hT
      _ ≤ ∑ i, ∫⁻ z in U i, hh i z * ‖deriv (Φ i) z‖ₑ ^ 2 := AuxNs5478.integral_deriv_ne_zero_of_measurable_lem h_step_16080 hUo h_step_26462 h_step_47644
      _ ≤ ∑ _i : Fin 4, aux_sym_127 pc Gc := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (setLIntegral_mono' (hUo i).measurableSet fun z hz => ?_).trans
            (setLIntegral_le_lintegral _ _)
          exact AuxNs5478.norm_le_of_complex_lem_37 (AuxNs5478.eval_eq_of_poly_complex_lem_3 Gc i z) (AuxNs5478.ne_zero_of_poly_complex_lem_7 hz.1)
      _ = 4 * aux_sym_127 pc Gc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ 1 := h_step_42243

end aux_sym_5167.aux_sym_7962.AuxNs1254
