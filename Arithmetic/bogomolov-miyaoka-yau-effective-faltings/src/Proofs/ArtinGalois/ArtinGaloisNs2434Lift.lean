import Proofs.CoreArithmetic.ArtinGaloisNs2434CoreArithmeticEq
import Proofs.PolynomialRings.ArtinGaloisNs2434PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2434Submodule242

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434

open Arithmetic2.CoreArithmeticNs3662

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

noncomputable def lift (hP : MatrixLinearStruct8) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem artin_galois_eq_lem_68 (hP : MatrixLinearStruct8) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    ConvexMeasureNs256 p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem matrix_linear_eq_lem_12458 (hP : MatrixLinearStruct8) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : ConvexMeasureNs256 d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (artin_galois_eq_lem_68 hP X (d, a X.x))

noncomputable def schemeSchemeDef_50 (hP : MatrixLinearStruct8) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (artin_galois_eq_lem_68 hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (artin_galois_eq_lem_68 hP X p).1 z, (artin_galois_eq_lem_68 hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (artin_galois_eq_lem_68 hP X p).2, (artin_galois_eq_lem_68 hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (artin_galois_eq_lem_68 hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (artin_galois_eq_lem_68 hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (artin_galois_eq_lem_68 hP X p).2]

def submoduleDef_138 (hL : LinearRecurrenceNs64) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : Place Ω F, Q.suppSumProdDef 0 (a Q.polynomial_rings_exists_lem_18)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.artinGaloisDef_482 Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.matrix_linear_le_lem_2294 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Q.artin_galois_eq_lem_1500 hL.val_fld_270 c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def absDef_100 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (X : Frame Ω F) :
    Submodule Ω (submoduleDef_242 Ω × F) :=
  (submoduleDef_138 hL).comap ((schemeSchemeDef_50 hP X).comp ((submoduleDef_242 Ω).subtype.prodMap LinearMap.id))

theorem witt_subspace_iff_lem_66 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (X : Frame Ω F) (p : submoduleDef_242 Ω × F) :
    p ∈ absDef_100 hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ submoduleDef_138 (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem artin_galois_mem_lem_620 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ submoduleDef_138 (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with h_step_hyp_55846
  have he : ConvexMeasureNs256 (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := matrix_linear_eq_lem_12458 hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.matrix_linear_exists_lem_1188 hL.val_fld_3306
  obtain ⟨-, hK⟩ := X.matrix_linear_ne_zero_lem_864 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 hL.val_fld_2682 Q hz
  have h_mem_hyp_2654 := (hL.val_fld_2362 Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at h_mem_hyp_2654
  have h2 := Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 h_mem_hyp_2654 (Or.inr le_rfl : Q.suppSumProdDef (Q.nat_deg_exists_lem (X.D Q.polynomial_rings_exists_lem_18)) (X.D Q.polynomial_rings_exists_lem_18))
  simpa [e] using h2

theorem finrank_le_lem_328 (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (X : Frame Ω F)
    [Module.Finite Ω (submoduleDef_242 Ω)] [Module.Finite Ω (absDef_100 hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, ConvexMeasureNs256 d a ∧ ∀ P : Place Ω F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (submoduleDef_242 Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (absDef_100 hL hP X) := by
  set fs : absDef_100 hL hP X →ₗ[Ω] submoduleDef_242 Ω :=
    (LinearMap.fst Ω (submoduleDef_242 Ω) F).comp (absDef_100 hL hP X).subtype with matrix_eq_lem_1888
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (submoduleDef_242 Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [witt_subspace_iff_lem_66, ← matrix_linear_eq_lem_12458 hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] absDef_100 hL hP X :=
    ((LinearMap.inr Ω (submoduleDef_242 Ω) F).comp (X.R (-1) 0).subtype).codRestrict (absDef_100 hL hP X)
      (fun f => artin_galois_mem_lem_620 hL hP X f.2) with hj
  have h_inj_hyp_82 : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : absDef_100 hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj h_inj_hyp_82] at h4
  omega

theorem finrank_le_of_coprime_lem (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (hD : IsDerivSumExistsPred4) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : Place Ω F} (hX : X.x = x)
    (matrix_linear_eq_lem_8968 : MatrixLinearNs1476 F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * genus Ω F ≤ m) (hgn : 2 * genus Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' IsPolynomialRingsLePred m n)) Ω) :
    Module.Finite Ω (absDef_100 hL hP X) ∧
      Module.finrank Ω (absDef_100 hL hP X) + 2 * genus Ω F ≤ m + n + 3 := by
  have hxm := matrix_linear_eq_lem_8968.pole.1
  have h_step_hyp_18182 := matrix_linear_eq_lem_8968.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.artin_galois_eq_zero_lem_4] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.artin_galois_eq_zero_lem_4] at h_step_hyp_18182; omega
  have log_height_abs_le_lem : ∀ (Q : Place Ω F) (k : ℕ), Q.suppSumProdDef 0 (k : F) := fun Q k => by
    simpa using Q.artin_galois_eq_lem_1500 hL.val_fld_270 (k : Ω)
  set L1 := matrixDef_200 Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with val_fld_5668
  set L2 := matrixDef_200 Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set ArtinGaloisNs1838 := matrixDef_200 Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with val_fld_4420
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ConvexMeasureNs256 d a → a ∈ submoduleDef_138 (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ ArtinGaloisNs1838 := by
    intro d a hl hreg
    refine ⟨(hL.val_fld_2362 Ω F _ _).mpr fun Q => ?_, (hL.val_fld_2362 Ω F _ _).mpr fun Q => ?_,
      (hL.val_fld_2362 Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.sum_mem_lem_1812 (by push_cast; omega) (polynomial_rings_eq_lem_3096 hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact core_arithmetic_prop_lem_2540 hL hl Q (hreg Q) (matrix_linear_eq_lem_8968.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.sum_mem_lem_1812 (by push_cast; omega) (polynomial_rings_eq_lem_3096 hL hl Q (hreg Q) hy0 h_step_hyp_18182)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact core_arithmetic_prop_lem_2540 hL hl Q (hreg Q) (matrix_linear_eq_lem_8968.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.sum_mem_lem_1812 (by push_cast; omega) (core_arithmetic_prop_lem_218 hL hl Q (hreg Q) hx0 hy0 hxm h_step_hyp_18182)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (matrix_linear_eq_lem_8968.reg Q hQ).1
      have h_step_hyp_55972 := (matrix_linear_eq_lem_8968.reg Q hQ).2
      have h1 := Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (log_height_abs_le_lem Q n) h_step_hyp_55972)
        (core_arithmetic_prop_lem_2540 hL hl Q (hreg Q) hxQ)
      have h2 := Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (log_height_abs_le_lem Q m) hxQ)
        (core_arithmetic_prop_lem_2540 hL hl Q (hreg Q) h_step_hyp_55972)
      simp only [add_zero] at h1 h2
      exact Q.matrix_linear_eq_lem_4472 hL.val_eq_lem_308 hL.artinGaloisDef_482 h1 h2
  let h_step_hyp_31672 : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let h_ne_zero_hyp_626 : absDef_100 hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (submoduleDef_242 Ω) F).comp (absDef_100 hL hP X).subtype)
      (h_step_hyp_31672.comp ((schemeSchemeDef_50 hP X).comp (((submoduleDef_242 Ω).subtype.prodMap LinearMap.id).comp
        (absDef_100 hL hP X).subtype)))
  have h_eq_hyp_3550 : ∀ p : absDef_100 hL hP X, h_ne_zero_hyp_626 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : absDef_100 hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (artin_galois_eq_lem_68 hP X _).2
  have core_arithmetic_prop_lem_2620 : ∀ p : absDef_100 hL hP X, h_ne_zero_hyp_626 p ∈ L1.prod L2 := by
    intro p
    rw [h_eq_hyp_3550, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (artin_galois_eq_lem_68 hP X _).1 ((witt_subspace_iff_lem_66 hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := h_ne_zero_hyp_626.codRestrict (L1.prod L2) core_arithmetic_prop_lem_2620
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : h_ne_zero_hyp_626 p = 0 := congrArg Subtype.val hp
    rw [h_eq_hyp_3550, Prod.mk_eq_zero] at hp'
    obtain ⟨core_arithmetic_eq_zero_lem_46, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans core_arithmetic_eq_zero_lem_46
    have hsum := sum_eq_zero_of_mvpoly_poly_lem_16 (artin_galois_eq_lem_68 hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 matrix_linear_eq_lem_8968.eq hax hay
    have hc := polynomial_rings_eq_zero_of_coprime_sum_lem hL P hx0 hy0 hmn hxm h_step_hyp_18182 _ hsum
    have core_arithmetic_exists_lem_828 := artin_galois_eq_zero_lem_2 hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext core_arithmetic_exists_lem_828) core_arithmetic_eq_zero_lem_46)
  have h_step_hyp_11482 : Module.Finite Ω L1 := hL.val_fld_3990 Ω F _
  have h_sum_hyp_234 : Module.Finite Ω L2 := hL.val_fld_3990 Ω F _
  have h_finite_hyp_140 : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have h_finite_hyp_10 : Module.Finite Ω (absDef_100 hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨h_finite_hyp_10, ?_⟩
  obtain ⟨u, hu, hu'⟩ := matrix_linear_exists_lem_1142 hL P (N := m) (by omega)
  have coeff_ne_zero_of_val_lem : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have h_submodule_mem_hyp_54 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := h_submodule_mem_hyp_54
    have hp' : h_ne_zero_hyp_626 p = (u, 0) := congrArg Subtype.val hp
    rw [h_eq_hyp_3550, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (artin_galois_eq_lem_68 hP X _).1 ((witt_subspace_iff_lem_66 hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have h_eq_hyp_4476 := (hL.val_fld_2362 Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at h_eq_hyp_4476
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have finrank_le_lem_38 : P.nat_deg_exists_lem u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : MatrixLinearNs232 Ω F).val_fld_5046
    have core_arithmetic_le_lem_1142 : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have mvpoly_poly_tot_deg_le_lem_206 : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [mvpoly_poly_tot_deg_le_lem_206] at h_eq_hyp_4476
    rcases h_eq_hyp_4476 with h | h
    · rw [← mvpoly_poly_tot_deg_le_lem_206] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr core_arithmetic_le_lem_1142] at h
    · rw [P.matrix_linear_eq_lem_1704 hL.val_eq_lem_308 hL.val_fld_270 core_arithmetic_le_lem_1142, hL.val_eq_lem_308 Ω F P y u hy0 hu0, h_step_hyp_18182] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt coeff_ne_zero_of_val_lem
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - genus Ω F :=
    finrank_eq_lem_72 hL P (by push_cast; omega)
  have norm_le_lem_480 : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - genus Ω F :=
    finrank_eq_lem_72 hL P (by push_cast; omega)
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434
