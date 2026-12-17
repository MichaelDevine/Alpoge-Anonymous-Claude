import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix AuxStruct54
open Top (aux_sym_6424)
open aux_sym_7836 (AuxNs5604)
open aux_sym_4504 (AuxNs6081 AuxNs742)


theorem lin_indep_complex_lem_6 {n : ℕ} {ι : Type} (v : ι → aux_sym_3583 n ℚ) (aux_sym_6589 : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at aux_sym_6589 ⊢
  intro s g hg i hi
  by_contra aux_sym_8036
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact aux_sym_8036 ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (aux_sym_6589 s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem matrix_finrank_le_of_finset_lem {n : ℕ} (A : aux_sym_5046 n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem complex_ne_zero_lem_51 {n : ℕ} (δ : aux_sym_5046 n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : aux_sym_3583 n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have aux_sym_5102 : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at aux_sym_5102
    rw [aux_sym_5102.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, h_step_18726, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, h_step_18726, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem complex_mem_lem_62 {n : ℕ} (δ : aux_sym_5046 n ℚ) {b : ℂ} {z : aux_sym_3583 n ℂ} (h_step_18726 : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have aux_sym_5406 : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have aux_sym_398 : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, aux_sym_5406, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (aux_sym_5046 n ℂ)) r = (r : ℂ) • (1 : aux_sym_5046 n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := aux_sym_398 (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact h_step_18726 (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem complex_eq_lem_143 {n : ℕ} (δ : aux_sym_5046 n ℚ) (v : aux_sym_3583 n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem submodule_complex_ne_zero_of_poly_lem {n : ℕ} (δ : aux_sym_5046 n ℚ) (𝔱 : aux_sym_5898 n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (aux_sym_8921 : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : aux_sym_3583 n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : aux_sym_3583 n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : aux_sym_3583 n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (aux_sym_3583 n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (aux_sym_3583 n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have aux_sym_2080 : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with h_step_29834
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, h_step_18726, hz⟩ := complex_ne_zero_lem_51 δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (aux_sym_2080 b z).2 hz⟩, by simpa using h_step_18726⟩
  have aux_sym_1561 : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : aux_sym_3583 n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    lin_indep_complex_lem_6 _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set aux_sym_5458 := Submodule.span ℂ (Set.range w) with h_step_20365
  have hSp : Module.finrank ℂ aux_sym_5458 = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have h_step_19495 : aux_sym_5458 ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, aux_sym_2080, one_smul, hw]
    simp only
    rw [complex_eq_lem_143, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have h_step_40890 : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := matrix_finrank_le_of_finset_lem A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have h_step_13699 := aux_sym_1561 (R.erase 1) (Finset.erase_subset 1 R)
  have h_step_11677 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono h_step_19495
  constructor
  · intro b hb z z' h_step_18726 hz hz'
    have h_step_25814 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (complex_mem_lem_62 δ h_step_18726 hz)⟩
    have h_step_22516 : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := aux_sym_1561 ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) h_step_25814
      have h5 := Finset.card_erase_add_one h_step_25814
      omega
    have h_step_48525 : Module.finrank ℂ (E b) = 1 := le_antisymm h_step_22516 (hpos b (Finset.mem_of_mem_erase h_step_25814))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (aux_sym_2080 b z).2 hz⟩ : E b) (by simpa using h_step_18726)).1 h_step_48525
      ⟨z', (aux_sym_2080 b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have aux_sym_4735 : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : aux_sym_5458 = E 1 := Submodule.eq_of_le_of_finrank_le h_step_19495 (by rw [hSp]; exact aux_sym_4735)
    have aux_sym_10234 : z ∈ E 1 := (aux_sym_2080 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at aux_sym_10234
    refine Submodule.span_mono ?_ aux_sym_10234
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem aux_eq_lem_3047 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (x y : aux_sym_3583 n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem aux_eq_lem_8427 {n : ℕ} (L : MatrixSumStruct n) (b a : aux_sym_3583 n ℚ) :
    ad L ℝ (aux_sym_8218 b) *ᵥ aux_sym_8218 a = aux_sym_8218 (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [aux_sym_8218, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem aux_eq_zero_lem_1913 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hm : AuxNs6081 D 𝔱 x) {z : aux_sym_3583 D.n ℝ} (hz : z ∈ aux_sym_4713 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (aux_sym_8218 b) *ᵥ aux_sym_8218 a = 0 := fun a ha b hb => by
    rw [aux_eq_lem_8427, (hm.2 a).1 ha b hb]; ext; simp [aux_sym_8218]
  have aux_sym_10407 : ∀ a ∈ 𝔱, ∀ y ∈ aux_sym_4713 𝔱, ad D.L ℝ y *ᵥ aux_sym_8218 a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(aux_eq_lem_3047 D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(aux_eq_lem_3047 D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have aux_sym_6716 : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ aux_sym_8218 a = 0 := fun a ha => aux_sym_10407 a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact aux_sym_6716 a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem aux_eq_zero_lem_524 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hm : AuxNs6081 D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.aux_decl_364 x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : aux_sym_4713 (D.aux_decl_364 x) ≤ aux_sym_4713 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have h_step_31441 : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : aux_sym_4713 (D.aux_decl_364 x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨aux_sym_10234, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := aux_eq_zero_lem_1913 hm (hrs aux_sym_10234)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, h_step_31441.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold AuxStruct54.sd AuxStruct54.aux_sym_5355
  rw [hbot, finrank_bot, Nat.zero_div]

theorem aux_eq_lem_13321 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hm : AuxNs6081 D 𝔱 x) {δ : aux_sym_5046 D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    AuxNs6498.aux_sym_79 δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ aux_sym_8218 a = aux_sym_8218 (δ *ᵥ a) := by ext i; simp [aux_sym_8218, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem le_of_complex_lem_69 {ν : AbsoluteValue ℂ ℝ} (aux_sym_2268 : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => aux_sym_2268.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have h_step_51736 : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [h_step_51736] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h_step_51736, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := aux_sym_2268.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem aux_eq_lem_4134 {p : ℕ} (v : AuxNs5604 p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.aux_sym_2268.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have h_step_51707 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.aux_sym_2268 ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm h_step_51707 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem complex_lt_lem_21 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open aux_sym_7836 (aux_sym_3395)

theorem aux_eq_lem_12893 {p : ℕ} {v : AuxNs5604 p} {k : aux_sym_6424} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.aux_sym_2268 _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra aux_sym_8036
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm aux_sym_8036)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem aux_eq_lem_1954 (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem complex_eq_lem_612 {n : ℕ} (A : aux_sym_5046 n ℝ) (v : aux_sym_3583 n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ aux_sym_135 v = aux_sym_135 (A *ᵥ v) := by
  ext i; simp [aux_sym_135, Matrix.mulVec, dotProduct]

theorem complex_eq_lem_422 {n : ℕ} (L : MatrixSumStruct n) (x : aux_sym_3583 n ℝ) :
    ad L ℂ (aux_sym_135 x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, aux_sym_135, Matrix.sum_apply]

theorem aux_eq_lem_12671 {n : ℕ} (L : MatrixSumStruct n) (a : aux_sym_3583 n ℚ) :
    ad L ℝ (aux_sym_8218 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, aux_sym_8218, Matrix.sum_apply]

theorem complex_eq_lem_583 {n : ℕ} (δ : aux_sym_5046 n ℚ) :
    AuxNs6498.aux_decl_38 δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [AuxNs6498.aux_decl_38]

theorem aux_eq_lem_4218 {n : ℕ} (B : aux_sym_5046 n ℤ) (v : aux_sym_3583 n ℤ) : aux_sym_3395 B *ᵥ aux_sym_7755 v = aux_sym_7755 (B *ᵥ v) := by
  ext i; simp [aux_sym_3395, aux_sym_7755, Matrix.mulVec, dotProduct]

theorem aux_eq_lem_14372 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hm : AuxNs6081 D 𝔱 x) {δ : aux_sym_5046 D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [aux_eq_lem_12671]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(aux_eq_lem_3047 D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(aux_eq_lem_3047 D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem complex_eq_lem_709 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hm : AuxNs6081 D 𝔱 x) {δ₀ : aux_sym_5046 D.n ℚ} (hs : AuxNs163 D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨h_step_40869, -, hfix⟩, -, hsep, aux_sym_8921⟩ := hs
  have hL := submodule_complex_ne_zero_of_poly_lem δ₀ 𝔱 hfix hsep aux_sym_8921
  have hI : ∀ z, ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = Complex.I • (ad D.L ℂ (aux_sym_135 x) *ᵥ z) := fun z => by
    rw [(aux_eq_lem_3047 D.L ℂ (aux_sym_135 x) (aux_sym_135 x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : AuxNs6498.aux_decl_38 δ₀ * ad D.L ℂ (aux_sym_135 x) = ad D.L ℂ (aux_sym_135 x) * AuxNs6498.aux_decl_38 δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (aux_eq_lem_14372 hm h_step_40869.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [complex_eq_lem_422, complex_eq_lem_583]; exact h2
  have aux_sym_5044 : ad D.L ℂ (aux_sym_135 x) ^ 3 = -ad D.L ℂ (aux_sym_135 x) := by
    have h_step_31441 : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix h_step_31441.1
    rw [map_pow, map_neg] at h2
    rw [complex_eq_lem_422]; exact h2
  have h1 : ∀ z, AuxNs6498.aux_decl_38 δ₀ *ᵥ z = z → ad D.L ℂ (aux_sym_135 x) *ᵥ z = 0 := fun z hz => by
    have aux_sym_2720 := hL.2 z hz
    clear hz
    induction aux_sym_2720 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (aux_sym_135 x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = aux_sym_135 (aux_sym_8218 a) := by ext; simp [aux_sym_135, aux_sym_8218]
      rw [e, complex_eq_lem_422, complex_eq_lem_612, aux_eq_zero_lem_1913 hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [aux_sym_135]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : aux_sym_3583 D.n ℂ, z ≠ 0 → AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (aux_sym_135 x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z h_step_18726 hz
    set A := ad D.L ℂ (aux_sym_135 x) with hA
    have h_step_15700 : AuxNs6498.aux_decl_38 δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) h_step_18726 hz h_step_15700
    have aux_sym_7858 : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [aux_sym_7858, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have h_step_54981 : A ^ 3 *ᵥ z = (-l) • z := by rw [aux_sym_5044, Matrix.neg_mulVec, hl, neg_smul]
    have h_step_27671 : l * l * l = -l := smul_left_injective ℂ h_step_18726 (h3.symm.trans h_step_54981)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination h_step_27671
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with aux_sym_10106 | aux_sym_10106
        · exact ⟨1, by push_cast; linear_combination aux_sym_10106⟩
        · exact ⟨-1, by push_cast; linear_combination aux_sym_10106⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have aux_sym_3246 : ∀ b : ℂ, ∃ k : ℤ, ∀ z, AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (aux_sym_135 x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : aux_sym_3583 D.n ℂ, z₀ ≠ 0 ∧ AuxNs6498.aux_decl_38 δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, h_step_6980⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ h_step_6980
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ h_step_6980 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases h_step_18726 : z = 0
        · simp [h_step_18726]
        · exact absurd ⟨z, h_step_18726, hz⟩ hex
  choose wt hwt using aux_sym_3246
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem aux_lem_19615 (D : AuxStruct54) : AuxNs6498.aux_sym_10430 D D 1 1 := by
  have h1 : (1 : aux_sym_5046 D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem aux_lem_7543 : auxDef_5382 := by
  intro h_step_5714 h_step_35089 h_step_33491 h_step_22217 h_step_45638 S h_step_32195 D aux_sym_9291
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_step_32195 D aux_sym_9291
  obtain ⟨c₁, -, hF⟩ := h_step_45638 D (S.C D) g aux_sym_9291
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_step_40869, aux_sym_6395, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 aux_sym_6395
  have hX : x ∈ D.X := hm.1.1
  have aux_sym_6778 : AuxNs6498.aux_sym_79 δ₀ x = x := aux_eq_lem_13321 hm hfix
  have h_step_8297 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_step_40869.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := aux_sym_6778
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_step_27632 : D.Hom D δ₀⁻¹ :=
    (h_step_33491 D x hX δ₀⁻¹ h_step_8297 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_step_12493⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_step_5457 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := complex_lt_lem_21 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose aux_sym_4684 h_step_10968 h_step_54196 using h_step_5457
  obtain ⟨P, hP, h_step_28935⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ aux_sym_638 δ₀, ∀ b' ∈ aux_sym_638 δ₀, aux_sym_4684 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, aux_sym_4684 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_step_10968 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => aux_sym_4684 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, aux_sym_4684 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_step_838 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_step_23624 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_step_19873 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_step_23624 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have aux_sym_6640 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) ha)⟩
  have h_step_9825 : w.σ ζ = ζ := aux_eq_lem_12893 aux_sym_6640 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_step_7586⟩ := hE q w (by omega) hw.1 h_step_9825
  have h_step_36299 := hF q e h_step_7586 (by omega)
  have h_step_3579 : aux_sym_8954 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := complex_eq_lem_709 hm hs
    refine ⟨e.cm x hX (aux_eq_zero_lem_524 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_step_23624 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_step_40869, δ₀⁻¹, h_step_27632, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨aux_eq_lem_1954 _ (h_step_12493 i j).1, aux_eq_lem_1954 _ (h_step_12493 j i).2⟩⟩, aux_sym_6778, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀))
          (IntermediateField.subset_adjoin ℚ (aux_sym_638 δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_step_51704 : b = b'
    · rw [h_step_51704]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_step_31517 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_step_31517).isAlgebraic.inv.isIntegral
      have h1 := le_of_complex_lem_69 e.v.aux_sym_2268 (h_step_54196 _ hint)
      have h2 := aux_eq_lem_4134 e.v (h_step_23624 _ ((h_step_28935 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_step_51704)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_step_6652⟩, hαx, h_step_4236, h_step_44231⟩ := h_step_36299 x δ₀ h_step_3579 x u h_step_838
  refine ⟨α, ⟨h_step_6652.2.1, ?_, ?_⟩, h_step_4236, fun z k a h_step_18726 aux_sym_6646 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_step_6652
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_step_23904⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : aux_sym_3583 D.n ℤ, aux_sym_7755 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (aux_eq_lem_1954 _ (h_step_23904 i))
    have h_step_12634 : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a') = 0 := by
      rw [ha']; exact aux_eq_zero_lem_1913 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_step_5714 D (S.C D) e.v.σ x u h_step_838 a' h_step_12634
    suffices hs' : α *ᵥ aux_sym_7755 a' = aux_sym_7755 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra aux_sym_8036
    have hr : (α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i ≠ 0 := sub_ne_zero.2 aux_sym_8036
    have hs0 : ((α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_step_19755⟩ : ∃ r : ℚ, r = (α *ᵥ aux_sym_7755 a') i - aux_sym_7755 a' i := ⟨_, rfl⟩
    rw [← h_step_19755] at hs0
    obtain ⟨M, h_step_20107⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have aux_sym_7333 : 0 < M := by rw [h_step_20107]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_step_20107 ▸ h))))
    obtain ⟨aux_sym_4775, A, hA⟩ := h_step_4236 M aux_sym_7333 hMq
    obtain ⟨K1, hK1⟩ := hT M i aux_sym_7333
    have e1 := congrFun (congrArg (· *ᵥ aux_sym_7755 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, aux_eq_lem_4218, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_step_10336 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ aux_sym_4775 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ aux_sym_4775 * K1) := by
      rw [h_step_19755]
      have h0 : aux_sym_7755 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : aux_sym_7755 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : aux_sym_7755 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ aux_sym_4775 * h_step_10336
    have aux_sym_5944 : ((q : ℤ) ^ aux_sym_4775 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ aux_sym_4775 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ aux_sym_4775 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ aux_sym_4775 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_step_37899 : M ∣ q ^ aux_sym_4775 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ aux_sym_5944.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_step_39160 : M ∣ r.num.natAbs := (hMq.pow_right aux_sym_4775).dvd_of_dvd_mul_left h_step_37899
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_step_39160
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have aux_sym_10106 : r.num.natAbs < M := by rw [h_step_20107]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 aux_sym_10106)
  · exact h_step_44231 1 1 (Nat.coprime_one_left q) (aux_lem_19615 D)
      (by show (1 : aux_sym_5046 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_step_18726 aux_sym_6646 (by rw [Matrix.one_mul]; exact hza)

end aux_sym_6671.AuxNs5964
