import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix18
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq41
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq9
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero4

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module NumberField Height

theorem submodule_mem_of_ring_hom_complex_lem (e : auxDef_6726 →+* ℂ) {ι : Type} {v : ι → auxDef_6726} {S : Set (ι →
    auxDef_6726)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span auxDef_6726 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap auxDef_6726 ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → auxDef_6726) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span auxDef_6726 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem aux_lem_4669 {K : Type} [Field K] [NumberField K] (i : K →+* auxDef_6726) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact aux_le_lem_8027 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_step_44952, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_step_44952.trans hx) ((norm_le_of_ring_hom_complex_lem_13 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_step_44952.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem AuxNs6166.aux_eq_zero_lem_1360 {g N M r : ℕ} {Ω} {F : auxDef_5114 (Fin g) →
    ℂ} (hF : AuxNs6166 N Ω r F) (h : AuxNs628 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : auxDef_246 (Fin g) (N * M),
      F (aux_decl_185 M (auxDef_12637 l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.aux_ne_zero_lem_225 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := aux_eq_lem_2996 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show auxDef_12637 (0 : auxDef_246 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (aux_decl_185 M (auxDef_12637 a))
  rw [z, aux_decl_655, show aux_decl_185 M (auxDef_12637 a) + _ = aux_decl_185 M l by
    rw [hq, aux_decl_185, aux_decl_185, aux_eq_lem_5877, aux_eq_lem_14980, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : intermediateFieldDef_80} {A : SchemeStruct7 K} {e : auxDef_6726 →+* ℂ} {g k : ℕ}
    {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (AuxNs3789 A (e.comp (algebraMap K auxDef_6726))) (ringHomSubgroupDef (e '' K))}

theorem AuxNs4899.AuxNs151.exp_lem_55 (c : F.AuxNs151 X) : AuxNs769 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have aux_sym_745 (m : AuxNs257 g → ℤ) :
      matrixComplexDef_131 X.Ω (aux_sym_1429 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, matrixComplexDef_131]
    rfl
  refine ⟨X.aux_sym_5808, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (aux_sym_745 m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem AuxNs4899.AuxNs151.aux_eq_lem_11567 (c : F.AuxNs151 X) {σ : ringHomSubgroupDef (e '' K)}
    {γ : auxDef_1946 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : algHomDef_172 A) :
    X.action σ (AuxNs3789.ringHomDef_94 A e rfl P) = AuxNs3789.ringHomDef_94 A e rfl (γ • P) := by
  refine AuxNs3789.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (schemeRingHomDef_6 e) P.schemeRingHomDef) =
    CategoryTheory.CategoryStruct.comp (schemeRingHomDef_6 e)
      (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_6 (γ.1 : auxDef_6726 →+* auxDef_6726))
        P.schemeRingHomDef)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : auxDef_6726 →+* auxDef_6726) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem AuxNs4899.AuxNs151.aux_decl_66 (c : F.AuxNs151 X) {ψ} (h : ∀ σ,
    X.AuxNs2408 σ ψ ψ) {x} (hx : X.map x = 0) {z : auxDef_6726}
    (hz : e z = ψ (4 • x)) (s : auxDef_1946 K) (fix : ∀ P : algHomDef_172 A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := complex_eq_of_ring_hom_lem_17 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.aux_lem_28189 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : ringHomSubgroupDef (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.aux_eq_lem_11567 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem of_number_field_lem_78 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    ringHomPrimeDef_8 n z)
    (good : ∀ (w : auxDef_10727 K) (E : aux_decl_879 w), n < E.p →
      auxDef_2373 A w) {z : auxDef_6726}
    (h : ∀ s : auxDef_1946 K, (∀ P : algHomDef_172 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      ringHomPrimeDef_8 n z := by
  intro p _ ι γ lt fr
  let E : AuxNs6421 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K auxDef_6726))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : auxDef_1946 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ auxDef_12889 (aux_sym_9762.idealAlgHomNormDef_2 (ι.comp (algebraMap K auxDef_6726)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_1166 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem AuxNs5881.AuxNs566.aux_lem_7345 {m : ℕ} {C : AuxNs5881 g k m} {A' : SchemeStruct7 K}
    (h : C.AuxNs566 A')
    (i : AuxNs6453 A A') : C.AuxNs566 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : algHomDef_172 A, (φ P).schemeRingHomDef = P.schemeRingHomDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.aux_sym_4280 ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.schemeRingHomDef = ((P.aux_sym_4280 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : aux_sym_7787 →+* ℂ}

def auxDef_1591 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ auxDef_5114 (Fin g) :=
  .mk' aux_sym_1429 aux_eq_lem_5877

noncomputable def auxDef_6744 (h : AuxNs628 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : aux_sym_280 g k (auxDef_5114 (Fin g) ⧸ L.map (auxDef_1591 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  aux_sym_5808 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (auxDef_1591 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨matrixComplexDef_110 Ω, h.aux_lem_17611, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.complex_eq_lem_72 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem aux_lem_19532 (h : AuxNs628 Ω) (aux_sym_6518 : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (aux_sym_1156 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : auxDef_246 (Fin g) N) :
      IsAlgebraic ℚ (aux_sym_296 N Ω (aux_decl_185 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := eq_of_matrix_complex_lem_154 h M₀ hM l b
  rw [q, mul_div_assoc, ← eq_of_complex_lem_295]
  refine IsAlgebraic.mul (by simpa using aux_lem_16873 (n * (1 / M ^ (2 : ℕ))))
    (of_complex_sum_lem_4 (α := auxDef_246 (Fin g) 2) (y := fun s => aux_sym_1156 M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := complex_sum_eq_lem_29 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (aux_sym_3115 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (ne_zero_of_complex_lem_14 _)).2 (sum_eq_lem_25 h (t d)), mul_div_assoc]
    exact (aux_lem_16873 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (aux_sym_1156 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace aux_sym_280

variable {C : Type} [AddCommGroup C] {X : aux_sym_280 g k C ⊥}

theorem AuxNs431.aux_sym_2455 {F : auxDef_5114 (Fin g) → ℂ} (h : X.AuxNs431 F) (σ) :
    X.AuxNs2408 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := aux_sym_280.aux_eq_lem_15245 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.aux_eq_lem_5051 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [aux_eq_lem_9137] at hz
  rw [aux_eq_lem_15744, aux_eq_lem_9137]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem complex_ne_zero_of_submodule_lem (aux_sym_6518 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (aux_sym_1156 8 X.Ω b / κ)) {w : auxDef_246 (Fin g) (16 * k * M) →
      auxDef_246 (Fin g) (16 * k) → aux_sym_7787}
    (hw : ∀ l b, aux_sym_296 (16 * k) X.Ω (aux_decl_185 M (auxDef_12637 l)) b = κ * e (w l b)) {v : Fin m → _ →
      aux_sym_7787}
    (span : Submodule.span aux_sym_7787 (Set.range v) =
      Submodule.span aux_sym_7787 ((fun b l =>
        w l b) '' {b | AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b)})) :
    ∃ ψ : Fin m → auxDef_5114 (Fin g) → ℂ, X.AuxNs3886 ψ ∧
      (∀ i l, ψ i (aux_decl_185 M (auxDef_12637 l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.AuxNs431 F) (h' : X.AuxNs431 G) : X.AuxNs431 (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.AuxNs431 0 := by simpa using (aux_sym_280.aux_lem_8813 (X := X)).smul 0
  have value {b} (hb : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b)) (x) :
    X.aux_decl_183 b x = aux_sym_296 (16 * k) X.Ω x b := by
    rw [aux_decl_183, ite_eq_left hb, aux_eq_lem_15779 X.aux_sym_5808]
  have lift : ∀ u ∈ Submodule.span aux_sym_7787 (Set.range v), ∃ F, X.AuxNs431 F ∧
    (∀ l, F (aux_decl_185 M (auxDef_12637 l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (aux_lem_14317 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ aux_sym_6518]
      · obtain ⟨l, hl⟩ := X.integral _ (aux_eq_zero_lem_683 hx (dvd_mul_left n M))
        obtain rfl : x = aux_decl_185 (M * n) l := by
          rw [aux_decl_185, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact aux_lem_19532 X.aux_sym_5808 aux_sym_6518 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).aux_sym_2455 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : AuxNs1177 X.map.ker ((16 : ℝ) • auxDef_9866 b)
  swap
  · rw [aux_decl_183, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (aux_lem_14317 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).aux_lem_157.aux_eq_zero_lem_1360 X.aux_sym_5808
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem AuxNs6188.aux_iff_lem_1772 {ψ : Fin m → auxDef_5114 (Fin g) → ℂ} {f Λ} (h : X.AuxNs6188 ψ f Λ)
    (s : X.AuxNs3886 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * auxDef_1742 g (16 * k) ∣ M) {v : Fin m → auxDef_246 (Fin g) (16 * k * M) →
      aux_sym_7787}
    (val : ∀ i l, ψ i (aux_decl_185 M (auxDef_12637 l)) = e (v i l))
      {S : Set ((Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_7787)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span aux_sym_7787 S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (auxDef_1742 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := AuxNs6166.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).aux_lem_157) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.aux_eq_zero_lem_1360 X.aux_sym_5808 (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.aux_sym_3218 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := AuxNs401.complex_sum_lem_15 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize auxDef_1742 g (16 * k) = d at *
    refine ne ((AuxNs3220.sum_iff_of_ring_hom_lem e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end aux_sym_280

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k m n : ℕ} {K : intermediateFieldDef_13}

theorem iff_of_matrix_complex_lem_2 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ auxDef_170 Ω ↔ ∃ l, matrixComplexDef_131 Ω (aux_sym_1429 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      matrixComplexDef_131 Ω (aux_sym_1429 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [matrixComplexDef_131, aux_sym_1429, complexDef_592, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem aux_eq_lem_14530 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : auxDef_246 (Fin g) r) :
    ∃ b' : auxDef_246 (Fin g) t, auxDef_12637 b' = s • auxDef_12637 b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [auxDef_12637, f]⟩

namespace AuxNs5881

variable (c : AuxNs5881 g k m)

def aux_decl_422 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = auxDef_12637 a + k • t}

theorem aux_iff_lem_881 (k₀ : k ≠ 0) (b : auxDef_246 (Fin g) (16 * k)) :
    c.auxDef_11207 b ↔ AuxNs1177 (c.aux_decl_422.map (auxDef_1591 g)) ((16 : ℝ) • auxDef_9866 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, auxDef_850 ((16 : ℝ) • auxDef_9866 b) (auxDef_1591 g l) = z) ↔
    (k : ℤ) ∣ (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 := by
    rw [aux_eq_lem_14743, smul_smul, aux_eq_lem_8181,
      show auxDef_1591 g l = aux_sym_1429 l from rfl, aux_eq_lem_11825,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end AuxNs5881

end AuxNs4304

end
