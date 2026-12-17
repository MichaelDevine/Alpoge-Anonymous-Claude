module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField4

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open NumberField IsDedekindDomain MvPolynomial Module AuxNs4306 Height

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := Nat.le_add_right b 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_7037.aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aux_sym_5016 hG _)

private theorem aux_le_lem_6506 {G G' : ℕ → ℕ} (h : aux_sym_7037.Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hG := h.1
  have h1 : g * G g ≤ G g * G g := Nat.mul_le_mul_right _ (aux_sym_5016 hG g)
  have h2 : G g * G g ≤ (G g + 2) ^ (G g + 2) :=
    calc G g * G g ≤ (G g + 2) * (G g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (G g + 2) ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : G (G g) ≤ G^[99] g := by
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact aux_le_lem_8254 hG _ _
  exact h1.trans (h2.trans ((hG.2 _).trans (h3.trans (h.2 g))))

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
private theorem poly_sum_eq_lem_4 (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have h_step_16576 : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p h_step_16576)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

omit [NumberField k] in
private theorem sum_eq_lem_45 (θ : 𝓞 k) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {θ}) :
    ∃ L : ℕ, ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (R : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  refine ⟨_, fun c => poly_sum_eq_lem_4 θ ?_⟩
  have h := hR c
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  have h' := congrArg (algebraMap (𝓞 k) k) hp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast] at h'
  rw [← h']
  exact Polynomial.aeval_algebraMap_apply k θ p

private theorem eval_eq_of_ring_hom_lem_6 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def auxDef_7015 (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def auxDef_7542 (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem aux_eq_lem_6088 {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : numberFieldAlgHomDef_18 M θ y (auxDef_7015 M i) = y i := by
  unfold numberFieldAlgHomDef_18
  rw [show (auxDef_7015 M i : ℕ) % 2 = 0 by simp only [auxDef_7015, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [auxDef_7015, Fin.val_mk]; omega)

private theorem alg_hom_eq_lem_379 {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    numberFieldAlgHomDef_18 M θ y (auxDef_7542 M i) = y i * algebraMap k F (θ : k) := by
  unfold numberFieldAlgHomDef_18
  rw [show (auxDef_7542 M i : ℕ) % 2 = 1 by simp only [auxDef_7542, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [auxDef_7542, Fin.val_mk]; omega)

private noncomputable def mvpolyCoeffSumDef_14 (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (auxDef_7542 M b) ^ (l : ℕ) * X (auxDef_7015 M b) ^ (L - l) *
    rename (auxDef_7015 M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem of_mvpoly_lem_245 {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (mvpolyCoeffSumDef_14 M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem alg_hom_aeval_of_mvpoly_lem_2 {M L R : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (R : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (numberFieldAlgHomDef_18 M θ y) (mvpolyCoeffSumDef_14 M L n G b) =
      R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have h_step_40408 : numberFieldAlgHomDef_18 M θ y ∘ auxDef_7015 M = y := funext (aux_eq_lem_6088 θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (R : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have aux_sym_5406 : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [mvpolyCoeffSumDef_14, map_sum, map_mul, map_pow, aeval_X, aeval_rename, h_step_40408,
    aeval_monomial, aux_eq_lem_6088, alg_hom_eq_lem_379, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [aux_sym_5406, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

variable {V : AuxNs4306 k} {D : V.X.IdealSheafData}

private def auxDef_3341 (d : V.AuxNs484 D) (R L : ℕ) : Prop :=
  ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
    G.IsHomogeneous e → V.mvpolyDef_336 D G → ∀ b : Fin (V.M + 1),
    ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
      V.sheafMvpolyLocalRingDef d.θ D g ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
        aeval (numberFieldAlgHomDef_18 V.M d.θ y) g = R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

private theorem aux_exists_lem_53 (d : V.AuxNs484 D) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {d.θ}) : ∃ L, auxDef_3341 d R L := by
  obtain ⟨L, h_step_36023⟩ := sum_eq_lem_45 d.θ hR
  choose n hn using h_step_36023
  refine ⟨L, fun G e hG h_step_22868 b => ⟨mvpolyCoeffSumDef_14 V.M L n G b,
    of_mvpoly_lem_245 n hG b, ?_, fun F _ _ y => alg_hom_aeval_of_mvpoly_lem_2 hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, h_step_8070⟩ := h_step_22868.2 x hx _ hxj
  let u : k := ((d.θ : k) ^ (j.val % 2))⁻¹
  have h_step_55675 : (fun i => V.aux_sym_3969 d.θ i / V.aux_sym_3969 d.θ j) = numberFieldAlgHomDef_18 V.M d.θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    have h_step_54337 : algebraMap k V.K (d.θ : k) ≠ 0 :=
      (map_ne_zero _).2 (by exact_mod_cast d.fld_1915)
    funext i
    have h0 := V.aux_sym_10820 0
    have h1 := V.aux_sym_10820 ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.aux_sym_10820 ⟨i / 2, by have := i.isLt; omega⟩
    simp only [aux_sym_3969, numberFieldAlgHomDef_18, u, map_inv₀, map_pow]
    field_simp
  have hmem : (R : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ R)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.aux_sym_7518 _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [h_step_55675, alg_hom_aeval_of_mvpoly_lem_2 hn G b, aeval_def, eval₂_map,
    eval_eq_of_ring_hom_lem_6 _ hG, ← eval₂_map, ← aeval_def, ← h_step_8070, map_mul, hs]
  ring

private theorem aeval_lem_22 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (t : S)
    (z : σ → S) : aeval (fun i => t * z i) p = t ^ n * aeval z p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : ∑ i ∈ m.support, m i = n := by
    by_contra h
    exact (mem_support_iff.mp hm) (hp.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aux_le_lem_8821 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (ha : a ≠ 0) (h : a * x ≤ a) : x ≤ 1 :=
  calc x = a⁻¹ * (a * x) := (inv_mul_cancel_left₀ ha x).symm
    _ ≤ a⁻¹ * a := mul_le_mul_right h _
    _ = 1 := inv_mul_cancel₀ ha

private theorem aux_lt_lem_397 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (h : a * x < a) : x < 1 :=
  lt_of_not_ge fun hx => h.not_ge (by simpa using mul_le_mul_right hx a)

private theorem aeval_le_lem {F : Type} [Field F] [NumberField F] {σ : Type*}
    (v : HeightOneSpectrum (𝓞 F)) (p : MvPolynomial σ ℤ) {z : σ → F}
    (hz : ∀ i, v.valuation F (z i) ≤ 1) : v.valuation F (aeval z p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : aeval z (C a) = algebraMap (𝓞 F) F (a : 𝓞 F) := by simp
    rw [h]
    exact v.valuation_le_one _
  | add p q hp hq =>
    rw [map_add]
    exact Valuation.map_add_le _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz i)

private theorem aux_lt_lem_1294 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x < 1}.Finite := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hs0 : algebraMap (𝓞 F) F s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hI : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun v aux_sym_6589 => ?_
  simp only [Set.mem_ofPred_eq] at aux_sym_6589 ⊢
  rw [Ideal.dvd_span_singleton, ← v.valuation_lt_one_iff_mem (K := F)]
  have h : v.valuation F (algebraMap (𝓞 F) F a) =
      v.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F s) *
        v.valuation F (algebraMap (𝓞 F) F s) := by
    rw [← map_mul, div_mul_cancel₀ _ hs0]
  rw [h]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (v.valuation_le_one s)) aux_sym_6589

private theorem aux_sym_3025 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (hs : ∀ v ∈ s, (n : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log n := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw => v.isCoprime_of_ne w hvw)
      fun v aux_sym_6589 => Ideal.dvd_span_singleton.mpr (hs v aux_sym_6589)
  have hle : ∏ v ∈ s, Ideal.absNorm v.asIdeal ≤ n ^ finrank ℚ F := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) _) h
  have hpos : ∀ v ∈ s, (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  calc ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal)
      = Real.log (∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ)) :=
        (Real.log_prod fun v aux_sym_6589 => (hpos v aux_sym_6589).ne').symm
    _ ≤ Real.log ((n : ℝ) ^ finrank ℚ F) :=
        Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)
    _ = finrank ℚ F * Real.log n := Real.log_pow _ _

private def numberFieldDef_32 (d : V.AuxNs484 D) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ j, ∃ b, v.valuation F (aeval (numberFieldAlgHomDef_18 V.M d.θ y) (d.g j)) <
    v.valuation F (numberFieldAlgHomDef_18 V.M d.θ y b) ^ d.deg j

private theorem of_number_field_lem_5 (d : V.AuxNs484 D) {R L : ℕ} (h_step_18731 : auxDef_3341 d R L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (V.M + 1) → F} (hy : y ≠ 0)
    (v : HeightOneSpectrum (𝓞 F)) (hR : v.valuation F (R : F) = 1) (aux_sym_6589 : numberFieldDef_32 d y v) :
    V.sheafNumberFieldAlgHomDef_2 D y v := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun i => v.valuation F (y i)) Finset.univ_nonempty
  have hb' : ∀ i, v.valuation F (y i) ≤ v.valuation F (y b) := fun i => hb i (Finset.mem_univ _)
  have hyb : y b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    intro h0
    have h := hb' i
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hi h
  have h_step_49044 : v.valuation F (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hyb
  have hθ : v.valuation F (algebraMap k F (d.θ : k)) ≤ 1 :=
    v.valuation_le_one (RingOfIntegers.mapRingHom (algebraMap k F) d.θ)
  have h_step_19072 : ∀ j, v.valuation F (numberFieldAlgHomDef_18 V.M d.θ y j) ≤ v.valuation F (y b) := by
    intro j
    simp only [numberFieldAlgHomDef_18, map_mul, map_pow]
    calc _ ≤ v.valuation F (y b) * 1 := mul_le_mul' (hb' _) (pow_le_one' hθ _)
      _ = _ := mul_one _
  set z : Fin (V.M + 1) → F := fun i => y i / y b with hz
  have hzy : numberFieldAlgHomDef_18 V.M d.θ y = fun j => y b * numberFieldAlgHomDef_18 V.M d.θ z j := by
    funext j
    simp only [numberFieldAlgHomDef_18, hz]
    field_simp
  have h_step_39864 : ∀ j, v.valuation F (numberFieldAlgHomDef_18 V.M d.θ z j) ≤ 1 := by
    intro j
    refine aux_le_lem_8821 h_step_49044 ?_
    rw [← map_mul]
    have h := h_step_19072 j
    rw [hzy] at h
    exact h
  intro G hG
  obtain ⟨e, he⟩ := hG.1
  obtain ⟨g, hg, h_step_234, hgy⟩ := h_step_18731 G e he hG b
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.mp (d.span g (e + L) hg h_step_234)
  refine ⟨b, hyb, hb', ?_⟩
  have aux_sym_1515 : aeval (numberFieldAlgHomDef_18 V.M d.θ z) g = R * aeval z (G.map (algebraMap (𝓞 k) k)) := by
    have hzb : z b = 1 := div_self hyb
    rw [hgy F z, hzb, one_pow, mul_one]
  have h_step_41736 : v.valuation F (aeval (numberFieldAlgHomDef_18 V.M d.θ z) g) < 1 := by
    rw [← hA, map_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul, map_mul]
    have h_step_7165 := aeval_le_lem v (A j) h_step_39864
    have h_step_9107 : v.valuation F (aeval (numberFieldAlgHomDef_18 V.M d.θ z) (d.g j)) < 1 := by
      obtain ⟨b', h_step_55978⟩ := aux_sym_6589 j
      rw [hzy, aeval_lem_22 (d.homogeneous j), map_mul, map_pow] at h_step_55978
      have aux_sym_5406 : v.valuation F (y b * numberFieldAlgHomDef_18 V.M d.θ z b') ^ d.deg j ≤
          v.valuation F (y b) ^ d.deg j := by
        refine pow_le_pow_left' ?_ _
        have h := h_step_19072 b'
        rw [hzy] at h
        exact h
      exact aux_lt_lem_397 (lt_of_lt_of_le h_step_55978 aux_sym_5406)
    calc _ ≤ 1 * v.valuation F (aeval (numberFieldAlgHomDef_18 V.M d.θ z) (d.g j)) := mul_le_mul_left h_step_7165 _
      _ < 1 := by rwa [one_mul]
  rw [aux_sym_1515, map_mul, hR, one_mul] at h_step_41736
  exact h_step_41736

private theorem aux_sym_5099 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

private theorem finrank_log_le_of_number_field_lem_2 (d : V.AuxNs484 D) {R L : ℕ} (h_step_12408 : 0 < R)
    (h_step_18731 : auxDef_3341 d R L) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (hH : ∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      H.IsHomogeneous e ∧ V.mvpolyDef_336 D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0)
    (hy : y ≠ 0) :
    (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ≤
      V.finrankSumDef D y + finrank ℚ k * Real.log R := by
  classical
  obtain ⟨G, e, h_step_23409, h_step_21301, h_step_17485⟩ := hH
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set aux_sym_5458 := {v : HeightOneSpectrum (𝓞 F) | numberFieldDef_32 d y v}
  set aux_sym_8519 := {v : HeightOneSpectrum (𝓞 F) | V.sheafNumberFieldAlgHomDef_2 D y v}
  set aux_sym_5898 := {v : HeightOneSpectrum (𝓞 F) | (R : 𝓞 F) ∈ v.asIdeal}
  have h_step_31395 : aux_sym_5898.Finite := by
    have hI : Ideal.span {(R : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast h_step_12408.ne'
    exact (Ideal.finite_factors hI).subset fun v aux_sym_6589 => Ideal.dvd_span_singleton.mpr aux_sym_6589
  have h_step_54181 : aux_sym_8519.Finite := by
    have hsub : aux_sym_8519 ⊆ ⋃ b ∈ {b | y b ≠ 0}, {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1} := by
      intro v aux_sym_6589
      obtain ⟨b, hb, -, hlt⟩ := aux_sym_6589 G h_step_21301
      exact Set.mem_biUnion (x := b) hb hlt
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun b hb => ?_) hsub
    refine aux_lt_lem_1294 fun h0 => h_step_17485 ?_
    have hb' : y b ≠ 0 := hb
    have h := aeval_lem_22 (h_step_23409.map (algebraMap (𝓞 k) k)) (y b)
      (fun i => y i / y b)
    have h_step_55675 : (fun i => y b * (y i / y b)) = y := funext fun i => by field_simp
    rw [h_step_55675] at h
    rw [h, h0, mul_zero]
  have hsub : aux_sym_5458 ⊆ aux_sym_8519 ∪ aux_sym_5898 := fun v aux_sym_6589 => by
    by_cases h : (R : 𝓞 F) ∈ v.asIdeal
    · exact Or.inr h
    · refine Or.inl (of_number_field_lem_5 d h_step_18731 hy v ?_ aux_sym_6589)
      refine le_antisymm (aux_sym_5099 v _) (not_lt.mp fun hlt => h ?_)
      rw [← v.valuation_lt_one_iff_mem (K := F)]
      simpa using hlt
  have h_step_42190 : aux_sym_5458.Finite := (h_step_54181.union h_step_31395).subset hsub
  have h_step_16059 : d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) =
      (∑ v ∈ h_step_42190.toFinset, f v) / finrank ℚ F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f h_step_42190]
    rfl
  have h_step_40890 : V.finrankSumDef D y = (∑ v ∈ h_step_54181.toFinset, f v) / finrank k F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f h_step_54181]
    rfl
  have hnn : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have hsum : ∑ v ∈ h_step_42190.toFinset, f v ≤
      ∑ v ∈ h_step_54181.toFinset, f v + finrank ℚ F * Real.log R := by
    have h1 : ∑ v ∈ h_step_42190.toFinset, f v ≤ ∑ v ∈ h_step_54181.toFinset ∪ h_step_31395.toFinset, f v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v aux_sym_6589 => ?_) fun v _ _ => hnn v
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub ((Set.Finite.mem_toFinset h_step_42190).mp aux_sym_6589)
    have h2 := Finset.sum_union_inter (s₁ := h_step_54181.toFinset) (s₂ := h_step_31395.toFinset) (f := f)
    have h3 : 0 ≤ ∑ v ∈ h_step_54181.toFinset ∩ h_step_31395.toFinset, f v :=
      Finset.sum_nonneg fun v _ => hnn v
    have h4 : ∑ v ∈ h_step_31395.toFinset, f v ≤ finrank ℚ F * Real.log R :=
      aux_sym_3025 h_step_12408.ne' _ fun v aux_sym_6589 => (Set.Finite.mem_toFinset h_step_31395).mp aux_sym_6589
    linarith
  rw [h_step_16059, h_step_40890]
  have h_step_10240 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hk : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have hF : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  rw [h_step_10240] at hsum ⊢
  rw [mul_div_assoc', mul_div_mul_left _ _ hk.ne', div_add' _ _ _ hF.ne',
    div_le_div_iff_of_pos_right hF]
  nlinarith

private lemma alg_hom_lem_94 {F : Type} [Field F] [Algebra k F]
    (M : ℕ) (θ : 𝓞 k) (y : Fin (M + 1) → F) :
    numberFieldAlgHomDef_18 M θ y =
      (fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2) ∘
        fun j : Fin (2 * M + 1 + 1) ↦
          ((⟨j / 2, by have := j.isLt; omega⟩ : Fin (M + 1)), (⟨j % 2, by omega⟩ : Fin 2)) :=
  rfl

private lemma aux_ne_zero_lem_152 {F : Type} [Field F] (t : F) :
    (fun e : Fin 2 ↦ t ^ e.val) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma aux_eq_lem_12379 {F : Type} [Field F] [AdmissibleAbsValues F] (t : F) :
    logHeight (fun e : Fin 2 ↦ t ^ e.val) = logHeight₁ t := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  congr 1
  funext e
  fin_cases e <;> simp

omit [NumberField k] in
private lemma alg_hom_le_of_number_field_place_lem {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) (w : FinitePlace F) :
    w (algebraMap k F (x : k)) ≤ 1 := by
  have h := FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (algebraMap (𝓞 k) (𝓞 F) x)
  rwa [FinitePlace.norm_embedding_eq] at h

private lemma place_finrank_le_of_number_field_lem_7 {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) :
    logHeight₁ (algebraMap k F (x : k)) ≤
      finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (x : k)) := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (algebraMap k F (x : k))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w ↦ (Real.posLog_eq_zero_iff _).2 ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact alg_hom_le_of_number_field_place_lem x w
  rw [hfin, add_zero]
  have h_step_5457 : (finrank ℚ F : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) := by
    exact_mod_cast (InfinitePlace.sum_mult_eq (K := F)).symm
  rw [h_step_5457, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← InfinitePlace.comap_apply w (algebraMap k F)]
  exact Finset.single_le_sum (f := fun v : InfinitePlace k ↦ Real.posLog (v (x : k)))
    (fun _ _ ↦ Real.posLog_nonneg) (Finset.mem_univ _)

private lemma sum_le_lem_80 (x : k) :
    ∑ v : InfinitePlace k, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace k, Real.posLog (w x) :=
    finsum_nonneg fun _ ↦ Real.posLog_nonneg
  have hinf : ∑ v : InfinitePlace k, Real.posLog (v x) ≤
      ∑ v : InfinitePlace k, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_le_sum fun v _ ↦ le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  linarith

private theorem place_finrank_le_of_number_field_lem_13 (θ : 𝓞 k) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F) (hy : y ≠ 0) :
    logHeight (numberFieldAlgHomDef_18 M θ y) ≤ logHeight y +
      (finrank ℚ k * ∑ v : InfinitePlace k, Real.posLog (v (θ : k))) * finrank k F := by
  calc logHeight (numberFieldAlgHomDef_18 M θ y)
      ≤ logHeight fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2 := by
        rw [alg_hom_lem_94]
        exact logHeight_comp_le _ _
    _ = logHeight y + logHeight₁ (algebraMap k F (θ : k)) := by
        rw [logHeight_fun_mul_eq hy (aux_ne_zero_lem_152 _), aux_eq_lem_12379]
    _ ≤ logHeight y + finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (θ : k)) :=
        add_le_add le_rfl (place_finrank_le_of_number_field_lem_7 θ)
    _ = _ := by
        rw [← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul]
        ring

theorem aux_lem_1652 : auxDef_4994 := by
  intro G G' hGG' hgen g k _ _ V D d h_step_36500 F _ _ _ y hH hy
  obtain ⟨aux_sym_8921, -, h_step_43670, R, h_step_12408, h_step_31068, -, h_step_26250⟩ := hgen g k d.θ d.fld_1915 d.intermediate_field_fld_4 h_step_36500
  have hC : ((g * G g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_6506 hGG' g
  have h_step_13311 : (finrank ℚ k : ℝ) ≤ g := by exact_mod_cast aux_sym_8921
  have hg0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  push_cast at hC
  obtain ⟨L, h_step_18731⟩ := aux_exists_lem_53 d h_step_26250
  constructor
  · have h1 := finrank_log_le_of_number_field_lem_2 d h_step_12408 h_step_18731 y hH hy
    have aux_sym_5417 : Real.log R ≤ G g :=
      (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast h_step_31068)
    have h_step_46413 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
    have h2 : (finrank ℚ k : ℝ) * Real.log R ≤ g * G g :=
      mul_le_mul h_step_13311 aux_sym_5417 h_step_46413 (Nat.cast_nonneg _)
    linarith
  · have h1 := place_finrank_le_of_number_field_lem_13 d.θ V.M y hy
    have hs0 : 0 ≤ ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.posLog_nonneg
    have hs : ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G g :=
      (sum_le_lem_80 _).trans h_step_43670
    have h2 : (finrank ℚ k : ℝ) * ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G' g :=
      (mul_le_mul h_step_13311 hs hs0 (Nat.cast_nonneg _)).trans hC
    have hF : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
    nlinarith

end aux_sym_5167.V.aux_sym_956
