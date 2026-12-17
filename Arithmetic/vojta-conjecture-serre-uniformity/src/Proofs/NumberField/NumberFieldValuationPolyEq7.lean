module

public import Proofs.NumberField.NumberFieldPolyMatrix28

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace AuxNs3512.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem aux_eq_lem_3327 (hx : x ≠ 0) (hz : z ≠ 0) : aux_sym_7900 w (x * z) = aux_sym_7900 w x + aux_sym_7900 w z := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem aux_sym_7029 (x : L) (n : ℕ) : aux_sym_7900 w (x ^ n) = n * aux_sym_7900 w x := by
  simp [aux_sym_7900, WithZero.log_pow]

theorem aux_eq_lem_14944 (x : L) : aux_sym_7900 w x⁻¹ = -aux_sym_7900 w x := by simp [aux_sym_7900]

theorem aux_iff_lem_466 : 0 ≤ aux_sym_7900 w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, aux_sym_7900]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, aux_sym_7900]; simp

theorem aux_le_lem_6636 (e1 : 1 ≤ aux_sym_8790 w) (μ : ℕ) : aux_sym_7900 w (μ.factorial : L) ≤ μ * aux_sym_8790 w := by
  have := w.isPrime
  have aux_sym_7933 : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [aux_sym_8790, h, aux_sym_7900] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right aux_sym_7933⟩
  obtain ⟨v, t, aux_sym_4826, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact aux_sym_4826
  rw [e, Nat.cast_mul, Nat.cast_pow, aux_eq_lem_3327 (pow_ne_zero _ (by exact_mod_cast aux_sym_7933)) (by
    rintro h; simp [h] at t1), aux_sym_7029, aux_sym_7900.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem aux_ne_zero_lem_191 (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (aux_sym_7900 w s : ℝ) ≤ max 0 (-(aux_sym_7900 w j : ℝ)) := by
  by_cases h : 0 ≤ aux_sym_7900 w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using aux_iff_lem_466.1 h, by simp [aux_sym_7900]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, aux_sym_7900])
    exact ⟨j⁻¹, inv_ne_zero this, aux_iff_lem_466.1 (by rw [aux_eq_lem_14944]; omega), by simp [this], by simp [aux_eq_lem_14944]⟩

def AuxNs5769 (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ aux_decl_264 b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem aux_decl_785 (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem AuxNs5769.add (h : AuxNs5769 a s) (h' : AuxNs5769 b t) : AuxNs5769 (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [aux_decl_264, add_mul]
    rw [finsum_add_distrib (aux_decl_785 h.1) (aux_decl_785 h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem aux_eq_lem_13429 (c : ℝ) : aux_decl_264 (fun w => c * a w) = c * aux_decl_264 a := by
  simp only [aux_decl_264, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem AuxNs5769.mul (h : AuxNs5769 a s) {c : ℝ} (c0 : 0 ≤ c) : AuxNs5769 (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (aux_eq_lem_13429 c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem AuxNs5769.le (h : AuxNs5769 b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : aux_decl_264 a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (aux_decl_785 (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (aux_decl_785 h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (ideal_log_lt_lem_2 w).le) (Nat.cast_nonneg _)).trans h.2

theorem aux_le_lem_7858 (h0 : ∀ w, 0 ≤ a w) : 0 ≤ aux_decl_264 a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (ideal_log_lt_lem_2 w).le) (Nat.cast_nonneg _)

theorem aux_lem_29970 (x : L) (h : ∀ w, aux_sym_7900 w x = 0 → a w = 0) : a.support.Finite :=
  (ne_zero_of_number_field_lem_9 x).subset fun w e z => e (h w z)

theorem finrank_ring_hom_le_lem (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    AuxNs5769 (fun w => max 0 (-(aux_sym_7900 w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := finrank_lem_9 j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(aux_sym_7900 w j : ℝ))) (ideal_log_lt_lem_2 w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, aux_lem_29970 j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem ring_hom_complex_lt_lem_3 (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, aux_sym_1403, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (aux_sym_1403.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def ringHomComplexDef_44 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem aux_lem_18845 (E : Ext) (W : AuxNs6595) (ι : L →+* ℂ) {ξ : ℂ} (h_step_55555 : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, AuxNs5769 o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, ringHomComplexDef_44 ι w O → ι c * ξ ∈ O) → 0 ≤ aux_sym_7900 w c + o w := by
  obtain ⟨d, x, d0, H⟩ := ring_hom_complex_lt_lem_3 E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := aux_sym_9222 0 z
    exact (map_ne_zero σ).2 h_step_55555 z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * aux_sym_7900 w x, ⟨aux_lem_29970 x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [aux_eq_lem_13429, aux_decl_264, ideal_ring_hom_of_number_field_lem x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, aux_sym_9222⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := aux_sym_9222 z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 aux_sym_9222
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := aux_sym_9222 u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← aux_iff_lem_466, aux_eq_lem_3327 (pow_ne_zero _ c0) x0, aux_sym_7029] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem mem_of_complex_exp_lem (h : ringHomComplexDef_44 ι w O) {k : ℕ} {u v : ℂ} (c : AuxNs1940 ι w k u v) (aux_sym_5336 : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem aux_mem_lem_2092 (P : aux_sym_2504) (h : aux_sym_10519 P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← aux_lem_17339, aux_sym_4549, ← P.aux_sym_8326, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← aux_sym_2504.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem aux_lem_10097 (E : Ext) (W : AuxNs6595) (hL : AuxNs6016) (h_step_46249 : Loc) : AuxNs6593 := by
  intro p hp i y U h_step_50943 aux_sym_2778 y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y h_step_50943 aux_sym_2778 y2
  have p0 := hp.out.pos
  choose μ aux_sym_9003 aux_sym_6212 aux_sym_2337 using fun t => C.order U τ t c
  have d := aux_lem_31088 C.toCore c τ
  have J := aux_ne_zero_lem_409 c2
  obtain ⟨ρ, aux_sym_9724, h_step_16186, e⟩ := complex_tendsto_ne_zero_lem p0 d (aux_sym_9003 _) J
  obtain ⟨-, -, -, -, -, z⟩ := complex_analytic_ne_zero_lem_4 p d (aux_sym_9003 P.τ)
  replace aux_sym_2337 := aux_sym_2337 P.τ
  generalize μ P.τ = ν at h_step_16186 e z aux_sym_2337
  have h_step_55555 : (-p : ℂ) ^ ν * (ρ * aux_sym_6023 P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero aux_sym_9724 (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have aux_sym_1305 : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have aux_sym_6848 : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * aux_sym_6023 P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 aux_sym_6438
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at aux_sym_6438
    have := ((of_complex_lem_705 C.toCore c ha a1 a2).aux_sym_1508 p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 aux_sym_6438
    rw [eq_of_complex_lem_907 _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := aux_lem_18845 E W ι h_step_55555 (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (aux_sym_6848 O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ aux_sym_1305, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using aux_sym_8246 C c h_step_50943 J e h_step_55555 z σ
  obtain ⟨t0, t1, t2⟩ := finrank_ring_hom_le_lem j
  obtain ⟨h_step_32677, h_step_20771, h_step_41731⟩ := finrank_ring_hom_le_lem j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ aux_sym_8790 w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → AuxNs5769 (fun w : HeightOneSpectrum (𝓞 L) =>
      if aux_sym_7900 w (l : L) = 0 then 0 else aux_sym_8790 w) (log l) := fun l h =>
    ⟨aux_lem_29970 l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, AuxNs5769 (fun w => if aux_sym_7900 w j < 0 ∧ aux_sym_7900 w (6 * p : L) = 0 then aux_sym_8790 w else 0) (aux_sym_5331 p j) ∧
      0 ≤ aux_sym_5331 p j := fun j => ⟨⟨aux_lem_29970 j fun w h => by simp [h], le_rfl⟩,
        aux_le_lem_7858 fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have aux_sym_3759 : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((h_step_41731.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, aux_sym_7098⟩ := hs w
      by_cases g : aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w j ∧ 0 ≤ aux_sym_7900 w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := of_complex_lem_705 (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact aux_iff_lem_466.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := h_step_46249 O p A (R U τ) h_step_50943 (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (aux_iff_lem_466.1 (show 0 ≤ aux_sym_7900 w (6 * p : L)⁻¹ by rw [aux_eq_lem_14944]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (aux_mem_lem_2092 P (hj' ▸ (hO _).2 (aux_iff_lem_466.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => aux_lem_12312 c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, aux_sym_5336, a, b, c⟩ := aux_sym_7098 Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(mem_of_complex_exp_lem hO a aux_sym_5336 hx).1, (mem_of_complex_exp_lem hO b aux_sym_5336 hx).1, fun v v0 => (mem_of_complex_exp_lem hO (c v v0) le_rfl hx).1⟩,
                  (aux_sym_9003 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (mem_of_complex_exp_lem hO a aux_sym_5336 hx).2, (mem_of_complex_exp_lem hO b aux_sym_5336 hx).2⟩) h_step_16186
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [aux_eq_lem_14944, aux_sym_7029, aux_sym_7900.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast aux_sym_6212 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, aux_sym_8753, aux_sym_10939⟩ := aux_ne_zero_lem_191 w j
        obtain ⟨v, v0, v1, v2, v3⟩ := aux_ne_zero_lem_191 w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) aux_sym_1305)) fun O hO =>
          aux_sym_6848 O u v ((hO _).2 u1) ((hO _).2 aux_sym_8753) ((hO _).2 v1) ((hO _).2 v2)
        rw [aux_eq_lem_3327 (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) aux_sym_1305), aux_eq_lem_3327 (pow_ne_zero _ u0) aux_sym_1305,
          aux_sym_7029, aux_sym_7029, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(aux_sym_7098 Q h).1, (aux_sym_7098 Q h).2.1, (aux_sym_7098 Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (aux_sym_7900 w (ν.factorial : L) : ℝ) ≤ ν * aux_sym_8790 w := by exact_mod_cast aux_le_lem_6636 ((W L).1 w).1 ν
        have f2 : aux_sym_7900 w (6 * p : L) = aux_sym_7900 w (2 : L) + aux_sym_7900 w (3 : L) + aux_sym_7900 w (p : L) := by
          rw [← aux_eq_lem_3327 two_ne_zero three_ne_zero, ← aux_eq_lem_3327 (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left aux_sym_10939 (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have aux_sym_7933 : (37 : ℝ) ≤ p := by exact_mod_cast h_step_50943
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have aux_sym_1247 := le_self_pow₀ l1 three_ne_zero
  have aux_sym_2187 : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have aux_sym_3490 : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have aux_sym_1323 := (q j).2
  have aux_sym_1492 := (q j').2
  have h_step_5294 := ν.cast_nonneg (α := ℝ)
  rw [aux_eq_lem_13429, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + aux_sym_5331 p j + aux_sym_5331 p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le aux_sym_1323, mul_nonneg D.le aux_sym_1492]
  have aux_sym_8380 : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) h_step_5294))))
  refine le_of_mul_le_mul_left ?_ aux_sym_3759
  linarith [mul_le_mul_of_nonneg_right aux_sym_2337 aux_sym_8380, mul_nonneg aux_sym_3759.le aux_sym_8380, mul_nonneg h_step_5294 aux_sym_8380]

end
end AuxNs3512.B
