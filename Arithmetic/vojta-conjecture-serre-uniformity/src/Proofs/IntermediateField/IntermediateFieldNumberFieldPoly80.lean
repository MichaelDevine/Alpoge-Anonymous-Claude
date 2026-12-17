module
public import Proofs.NumberField.NumberFieldMatrixFinrank39
public import Proofs.NumberField.NumberFieldPlaceFinrankNe3
public import Proofs.NumberField.NumberFieldPlaceFinrankLe70
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

open AuxNs3019 aux_sym_4157 Real NumberField IsDedekindDomain Module Polynomial
open scoped Classical

namespace AuxNs3512.J

theorem aux_lem_358 {B A Q r h ϖ l ε L S D : ℝ} (hB : 10 ^ 80 ≤ B) (aux_sym_2105 : 0 ≤ A) (AB : A ≤ B) (L1 : 1 ≤ L) (aux_sym_9037 : L ^ 3 ≤ Q)
    (aux_sym_6415 : S ≤ Q) (hr : B * (B * Q) ≤ r) (h0 : 0 ≤ h) (h_step_15856 : 0 ≤ ϖ) (ε0 : 0 ≤ ε) (h_step_22525 : B * ε ≤ 1 / 1000)
    (hϖ : B * Q * ϖ ≤ h / 1000) (aux_sym_10287 : D ≤ r ^ 2) (h1 : l ≤ ε * (h + L ^ 3 + ϖ) + 10 * L ^ 2 * (1 + ϖ))
    (h2 : h ≤ 12 / 11 * (L + 7 / 8 * h + ϖ) + A * (l + S) + 10 ^ 4)
    (h3 : r ^ 4 ≤ 10 ^ 50 * (D + r ^ 2 * √D) * (h + L ^ 3 + ϖ) + 100 * l) : False := by
  have L2 : L ^ 2 ≤ Q := (pow_le_pow_right₀ L1 (by norm_num)).trans aux_sym_9037
  have aux_sym_6390 : L ≤ Q := (le_self_pow₀ L1 (by norm_num)).trans aux_sym_9037
  have aux_sym_10729 : 1 ≤ B := by linarith
  have aux_sym_447 : Q ≤ B * Q := le_mul_of_one_le_left (by linarith) aux_sym_10729
  have aux_sym_5368 : B ≤ B * Q := le_mul_of_one_le_right (by linarith) (by linarith)
  have a1 : ϖ ≤ B * Q * ϖ := le_mul_of_one_le_left h_step_15856 (by linarith)
  have a2 := mul_le_mul_of_nonneg_right h_step_22525 (by positivity : 0 ≤ h + L ^ 3 + ϖ)
  have a3 : B * (L ^ 2 * (1 + ϖ)) ≤ B * (Q * (1 + ϖ)) := by gcongr
  have u0 : 0 ≤ ε * (h + L ^ 3 + ϖ) + 10 * L ^ 2 * (1 + ϖ) := by positivity
  have aux_sym_6438 := (mul_le_mul_of_nonneg_left h1 aux_sym_2105).trans (mul_le_mul_of_nonneg_right AB u0)
  have aux_sym_6135 := h1.trans (le_mul_of_one_le_left u0 aux_sym_10729)
  have aux_sym_1912 := (mul_le_mul_of_nonneg_left aux_sym_6415 aux_sym_2105).trans (mul_le_mul_of_nonneg_right AB (by linarith))
  have a7 : h ≤ 1000 * (B * Q) := by linarith
  have aux_sym_10581 : l ≤ 100 * (B * Q) := by linarith
  have aux_sym_6807 : h + L ^ 3 + ϖ ≤ 3000 * (B * Q) := by linarith
  generalize B * Q = R at *
  have aux_sym_8407 := (mul_le_mul_of_nonneg_right hB (by linarith)).trans hr
  have r1 : 1 ≤ r := by linarith
  have aux_sym_6691 : D + r ^ 2 * √D ≤ r ^ 3 + r ^ 2 * r := add_le_add (aux_sym_10287.trans (pow_le_pow_right₀ r1 (by norm_num)))
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨by linarith, aux_sym_10287⟩) (by positivity))
  have aux_sym_5404 := mul_le_mul aux_sym_6691 aux_sym_6807 (by positivity) (by positivity)
  have aux_sym_9087 := mul_le_mul_of_nonneg_right aux_sym_8407 (by positivity : 0 ≤ r ^ 3)
  have aux_sym_7089 : R ≤ R * r ^ 3 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ r1)
  linarith

theorem aux_decl_373 {B p : ℝ} {m : ℕ} (hB : 10 ^ 80 ≤ B) (m1 : 4 ≤ m) (aux_sym_8287 : m ≤ 5 * B) (h : B ^ (10 ^ 10 * m) ≤ p) :
    1 ≤ log p ∧ B * (B * (1 + log p) ^ m) ≤ p ^ (1 / 160 : ℝ) ∧ exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) ≤ p ^ (1 / 160 : ℝ) := by
  have aux_sym_9577 : 0 < B := by linarith
  have aux_sym_8407 : 1 ≤ log B := (le_log_iff_exp_le aux_sym_9577).2 (by linarith [exp_one_lt_three])
  have k := log_le_log (by positivity) h
  rw [log_pow, Nat.cast_mul] at k
  have aux_sym_3185 : (4 : ℝ) ≤ m := by exact_mod_cast m1
  have aux_sym_5336 := mul_le_mul_of_nonneg_right aux_sym_3185 (zero_le_one.trans aux_sym_8407)
  rw [rpow_def_of_pos (lt_of_lt_of_le (by positivity) h)]
  generalize log p = L at *
  norm_num at k
  have L1 : 4 * 10 ^ 10 ≤ L := by linarith
  have h_step_43083 : 0 < 1 + L := by linarith
  refine ⟨by linarith, (log_le_iff_le_exp (by positivity)).1 ?_, exp_le_exp.2 ?_⟩
  · rw [log_mul aux_sym_9577.ne' (by positivity), log_mul aux_sym_9577.ne' (by positivity), log_pow]
    have a := log_le_sub_one_of_pos (x := (1 + L) / (1000 * m)) (by positivity)
    rw [log_div h_step_43083.ne' (by positivity)] at a
    have b : log (1000 * m) ≤ log (B ^ 2) := log_le_log (by positivity) (by nlinarith)
    rw [log_pow] at b
    have c : m * log (1 + L) ≤ m * ((1 + L) / (1000 * m) + 2 * log B) := by
      gcongr; norm_num at b; linarith
    rw [mul_add, show m * ((1 + L) / (1000 * m)) = (1 + L) / 1000 by field_simp] at c
    linarith
  · obtain ⟨x, x0, x1, aux_sym_9368⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 4 = 1 + L ∧ (1 + L) ^ (3 / 4 : ℝ) = x ^ 3 :=
      ⟨(1 + L) ^ (1 / 4 : ℝ), by positivity, by rw [← rpow_mul_natCast h_step_43083.le]; norm_num,
        by rw [← rpow_mul_natCast h_step_43083.le]; norm_num⟩
    have : 400 ≤ x := le_of_pow_le_pow_left₀ four_ne_zero x0 (by linarith)
    have := mul_le_mul_of_nonneg_right this (pow_nonneg x0 3)
    rw [aux_sym_9368]; linarith

variable {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)

theorem number_field_finrank_le_lem_25 {z : ℂ} {a : K} {n : ℕ} (n0 : n ≠ 0) (h : z ^ n = ι a) : ∃ (L : Type) (_ : Field L)
    (_ : NumberField L) (ι' : L →+* ℂ) (f : K →+* L) (b : L), ι' b = z ∧ (∀ x, ι' (f x) = ι x) ∧
    finrank ℚ L ≤ n * finrank ℚ K := by
  letI := ι.toAlgebra
  have e : aeval z (X ^ n - C a) = 0 := by simp [h, RingHom.algebraMap_toAlgebra]
  have i : IsIntegral K z := ⟨_, monic_X_pow_sub_C a n0, e⟩
  have := IntermediateField.adjoin.finiteDimensional i
  have := NumberField.of_module_finite K (IntermediateField.adjoin K {z})
  refine ⟨IntermediateField.adjoin K {z}, inferInstance, this, algebraMap _ ℂ, algebraMap K _,
    IntermediateField.AdjoinSimple.gen K z, rfl, fun _ => rfl, ?_⟩
  rw [← finrank_mul_finrank ℚ K (IntermediateField.adjoin K {z}), mul_comm, IntermediateField.adjoin.finrank i]
  exact Nat.mul_le_mul_right _ ((natDegree_le_natDegree (minpoly.min K z (monic_X_pow_sub_C a n0) e)).trans_eq
    natDegree_X_pow_sub_C)

theorem aux_decl_66 (hE : Ext) (G : (ℂ ≃+* ℂ) → Prop) (mul : ∀ σ ρ, G σ → G ρ → G (σ.trans ρ))
    (h : ∀ σ, (∀ x, σ (ι x) = ι x) → G σ) : ∃ L : Subfield K, ∀ σ, (∀ x : L, σ (ι x) = ι x) ↔ G σ := by
  refine ⟨⨅ σ : {σ // G σ}, (σ.1.toRingHom.comp ι).eqLocusField ι, fun σ => ⟨fun k => ?_,
    fun g x => Subfield.mem_iInf.1 x.2 ⟨σ, g⟩⟩⟩
  have b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have f : {z | ∃ g, G g ∧ g (ι b.gen) = z}.Finite :=
    (Set.finite_range fun ι' : K →+* ℂ => ι' b.gen).subset fun z ⟨g, _, e⟩ => ⟨g.toRingHom.comp ι, e⟩
  have m : ∀ g : ℂ ≃+* ℂ, (∏ z ∈ f.toFinset, (X - C z)).map g.toRingHom = ∏ z ∈ f.toFinset.image g, (X - C z) :=
    fun g => by simp [Polynomial.map_prod, Finset.prod_image g.injective.injOn]
  have c : ∀ g n, G g → g ((∏ z ∈ f.toFinset, (X - C z)).coeff n) = (∏ z ∈ f.toFinset, (X - C z)).coeff n :=
    fun g n a => by
      have := m g
      rw [Finset.eq_of_subset_of_card_le (t := f.toFinset) (Finset.image_subset_iff.2 fun z hz =>
        let ⟨u, v, w⟩ := f.mem_toFinset.1 hz; f.mem_toFinset.2 ⟨_, mul _ _ v a, congrArg g w⟩)
        (Finset.card_image_of_injective _ g.injective).ge] at this
      exact (coeff_map g.toRingHom n).symm.trans (congrArg (coeff · n) this)
  have e : (∏ z ∈ f.toFinset, (X - C z)).map σ.toRingHom = ∏ z ∈ f.toFinset, (X - C z) := Polynomial.ext fun n => by
    obtain ⟨x, hx⟩ := (hE K ι).2 _ fun g a => c g n (h g a)
    rw [coeff_map, ← hx]
    exact k ⟨x, Subfield.mem_iInf.2 fun g => show g.1 (ι x) = ι x from hx ▸ c g n g.2⟩
  have := congrArg roots ((m σ).symm.trans e)
  rw [roots_prod_X_sub_C, roots_prod_X_sub_C, Finset.val_inj] at this
  obtain ⟨g, a, w⟩ := f.mem_toFinset.1 (this ▸ Finset.mem_image_of_mem σ
    (f.mem_toFinset.2 ⟨_, h (.refl ℂ) fun _ => rfl, rfl⟩))
  have q := b.algHom_ext (f := (σ.toRingHom.comp ι).toRatAlgHom) (g := (g.toRingHom.comp ι).toRatAlgHom) w.symm
  have := mul _ _ (h (σ.trans g.symm) fun x => g.symm_apply_eq.2 (DFunLike.congr_fun q x)) a
  rwa [show (σ.trans g.symm).trans g = σ from RingEquiv.ext fun x => by simp] at this

theorem aux_eq_lem_6672 {L : Type} [Field L] [NumberField L] (f : K →+* L) (x : K) : ht (f x) = ht x :=
  letI := f.toAlgebra; alg_hom_eq_of_number_field_lem_2 x

theorem aux_le_lem_6633 (hW : AuxNs6595) (p M : ℕ) (j : K) :
    0 ≤ aux_sym_5331 p j ∧ AuxNs599.auxDef_3661 (AuxNs599.auxDef_4839 (6 * p) M j) ≤ aux_sym_5331 p j := by
  have e : ∀ w : HeightOneSpectrum (𝓞 K), (1 : ℝ) ≤ aux_sym_8790 w := fun w => by exact_mod_cast ((hW K).1 w).1
  have f : {w | aux_sym_7900 w j < 0}.Finite := (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun w h =>
    lt_of_not_ge fun z => (show aux_sym_7900 w j < 0 from h).not_ge (neg_nonneg.2 (by
      rcases eq_or_ne (w.valuation K j) 0 with y | y
      · simp [y]
      · exact (WithZero.log_le_iff_le_exp y).2 z))
  have n : ∀ w : HeightOneSpectrum (𝓞 K), 0 ≤ (if aux_sym_7900 w j < 0 ∧ aux_sym_7900 w (6 * p : K) = 0 then aux_sym_8790 w else 0 : ℝ) *
      log (Ideal.absNorm w.asIdeal) := fun w => by have := e w; positivity
  refine ⟨div_nonneg (finsum_nonneg n) (by positivity), div_le_div_of_nonneg_right (finsum_le_finsum
    (f.subset fun w h => by_contra fun z => h ?_) (f.subset fun w h => by_contra fun z => h ?_) fun w => ?_)
    (by positivity)⟩
  · exact finsum_eq_if.trans (if_neg fun y => z (neg_pos.1 y.2.1))
  · exact mul_eq_zero_of_left (if_neg fun y => z y.1) _
  · refine finsum_eq_if.trans_le ?_
    by_cases y : w ∈ AuxNs599.auxDef_4839 (6 * p) M j
    · have := AuxNs599.aux_eq_zero_lem_673 w y.1 (pow_one _).symm.dvd
      rw [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [if_pos y]
      exact le_mul_of_one_le_left (by positivity) ((e w).trans_eq (if_pos ⟨neg_pos.1 y.2.1, this⟩).symm)
    · exact (if_neg y).trans_le (n w)

theorem finrank_log_le_lem_13 (hW : AuxNs6595) {A E p : ℕ} (H : GaloisImagesInternal.aux_sym_4781 A E) (p0 : p ≠ 0) {j a b : K} (ha : j = a ^ 3)
    (hb : j - 1728 = b ^ 2) (aux_sym_3336 : j ≠ 0) (aux_sym_7167 : j ≠ 1728) : ht j ≤ 12 / 11 * (log p + 7 / 8 * ht j + aux_sym_5331 p j) +
      A * (finrankLogDef_3 K + (1 + log (finrank ℚ K)) ^ E) + 10 ^ 4 := by
  have d : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h1 : ht (j / 1728) ≤ 12 / 11 * finrankIdealLogDef_6 (j / 1728) + A * (finrankLogDef_3 K + (1 + log (finrank ℚ K)) ^ E) :=
    (div_le_div_of_nonneg_right (H K (j / 1728) (div_ne_zero aux_sym_3336 (by norm_num))
      (mt (div_eq_one_iff_eq (by norm_num)).1 aux_sym_7167)) d.le).trans_eq (by rw [finrankIdealLogDef_6, finrankLogDef_3]; field_simp)
  have h2 := AuxNs599.log_le_lem_331 (M := 24) aux_sym_3336 aux_sym_7167 (dvd_mul_right 6 p) (by omega) (by norm_num)
  have h3 := AuxNs599.log_le_lem_177 j (n := 1728) (by norm_num)
  have h4 := (aux_le_lem_6633 hW p 24 j).2
  have h5 : AuxNs599.auxDef_13828 (6 * p) j = ∅ := Set.eq_empty_of_forall_notMem fun w h => by
    have := h.2
    rw [hb, ha] at this
    simp only [AuxNs599.aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul] at this
    omega
  rw [h5, AuxNs599.auxDef_3661, finsum_mem_empty, Nat.cast_mul, log_mul (by norm_num) (by positivity)] at h2
  have := log_le_sub_one_of_pos (x := 1728) (by norm_num)
  have := log_le_sub_one_of_pos (x := 6) (by norm_num)
  norm_num at h2 h3
  linarith

end AuxNs3512.J
