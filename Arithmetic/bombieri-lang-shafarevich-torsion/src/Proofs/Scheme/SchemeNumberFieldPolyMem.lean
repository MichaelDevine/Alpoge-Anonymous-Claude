import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11

namespace AuxNs4304

open AuxNs5712 AuxNs1944 AuxNs372 AuxNs2092.K Matrix Module NumberField Height

theorem submodule_mem_of_ring_hom_complex_lem (e : aux_sym_4014 →+* ℂ) {ι : Type} {v : ι → aux_sym_4014} {S : Set (ι → aux_sym_4014)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span aux_sym_4014 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap aux_sym_4014 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → aux_sym_4014) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span aux_sym_4014 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem aux_lem_4669 {K : Type} [Field K] [NumberField K] (i : K →+* aux_sym_4014) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact aux_le_lem_8027 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_step_44952, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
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
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_step_44952.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem AuxNs6166.aux_eq_zero_lem_1360 {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : AuxNs6166 N Ω r F) (h : aux_sym_4990 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : aux_sym_6119 (Fin g) (N * M), F (aux_decl_185 M (aux_sym_6445.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.aux_ne_zero_lem_225 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := aux_sym_6445.aux_sym_27 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (aux_decl_185 M (aux_sym_6445.up a))
  rw [z, aux_sym_79, show aux_decl_185 M (aux_sym_6445.up a) + _ = aux_decl_185 M l by
    rw [hq, aux_decl_185, aux_decl_185, aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : AuxStruct297} {A : SchemeGaloisNs.AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (SchemeGaloisNs.aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (SchemeGaloisNs.aux_sym_34 (e '' K))}

theorem AuxNs4899.AuxNs151.exp_lem_55 (c : F.AuxNs151 X) : AuxNs769 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have aux_sym_745 (m : AuxNs257 g → ℤ) :
      aux_sym_5201 X.Ω (aux_sym_5846 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]
    rfl
  refine ⟨X.aux_sym_5808, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (aux_sym_745 m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem AuxNs4899.AuxNs151.aux_eq_lem_11567 (c : F.AuxNs151 X) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {γ : SchemeGaloisNs.AuxNs181 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : SchemeGaloisNs.AuxStruct92 A) :
    X.action σ (SchemeGaloisNs.aux_sym_3628.map A e rfl P) = SchemeGaloisNs.aux_sym_3628.map A e rfl (γ • P) := by
  refine SchemeGaloisNs.aux_sym_3628.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 e) P.aux_decl_92) =
    CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 e)
      (CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 (γ.1 : aux_sym_4014 →+* aux_sym_4014)) P.aux_decl_92)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : aux_sym_4014 →+* aux_sym_4014) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem AuxNs4899.AuxNs151.aux_decl_66 (c : F.AuxNs151 X) {ψ} (h : ∀ σ, X.AuxNs2408 σ ψ ψ) {x} (hx : X.map x = 0) {z : aux_sym_4014}
    (hz : e z = ψ (4 • x)) (s : SchemeGaloisNs.AuxNs181 K) (fix : ∀ P : SchemeGaloisNs.AuxStruct92 A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := aux_sym_2950.T.aux_lem_5192 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.aux_lem_28189 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.aux_eq_lem_11567 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem of_number_field_lem_78 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, ringHomPrimeDef_8 n z)
    (good : ∀ (w : SchemeGaloisNs.AuxNs5604 K) (E : SchemeGaloisNs.AuxNs79 w), n < E.p → SchemeGaloisNs.AuxNs6688 A w) {z : aux_sym_4014}
    (h : ∀ s : SchemeGaloisNs.AuxNs181 K, (∀ P : SchemeGaloisNs.AuxStruct92 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : ringHomPrimeDef_8 n z := by
  intro p _ ι γ lt fr
  let E : AuxNs79 (AuxNs5077.aux_decl_50 (ι.comp (algebraMap K aux_sym_4014))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : SchemeGaloisNs.AuxNs181 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ aux_sym_4569 (AuxNs5077.aux_decl_50 (ι.comp (algebraMap K aux_sym_4014))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private AuxNs6103.aux_sym_254 AuxNs6103.iff_of_scheme_lem_21 from Proofs.Scheme.SchemeNumberFieldMatrixEq2 in
open CategoryTheory in
theorem AuxNs5881.AuxNs566.aux_lem_7345 {m : ℕ} {C : AuxNs5881 g k m} {A' : SchemeGaloisNs.AuxNs4256 K} (h : C.AuxNs566 A')
    (i : AuxNs6453 A A') : C.AuxNs566 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : SchemeGaloisNs.AuxStruct92 A, (φ P).aux_decl_92 = P.aux_decl_92 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨AuxNs6103.aux_sym_254 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AuxNs6103.iff_of_scheme_lem_21 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AuxNs6103.iff_of_scheme_lem_21 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AuxNs6103.iff_of_scheme_lem_21 c f _ y).2 ?_⟩
    have : P.aux_decl_92 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end AuxNs4304
