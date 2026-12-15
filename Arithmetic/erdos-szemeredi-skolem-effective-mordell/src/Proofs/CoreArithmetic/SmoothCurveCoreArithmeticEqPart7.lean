import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs3674

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def core_arithmetic_eq_lem_236 (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ ⟨t, ht, core_arithmetic_eq_lem_1284, core_arithmetic_eq_lem_3266⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, core_arithmetic_eq_lem_1284, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem polynomial_rings_eq_of_mvpoly_poly_lem_1140 core_arithmetic_eq_lem_3266
  add_mem' := by
    rintro f g ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ ⟨t, ht, core_arithmetic_eq_lem_1284, core_arithmetic_eq_lem_3266⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, core_arithmetic_eq_lem_1284, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht polynomial_rings_eq_of_mvpoly_poly_lem_1140) (R.mul_mem hs core_arithmetic_eq_lem_3266)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem val_iff_lem_444 {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ core_arithmetic_eq_lem_236 R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem val_exists_lem_96 {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem matrix_linear_le_lem_832 (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ core_arithmetic_eq_lem_236 R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem convex_measure_mem_lem_6 {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ core_arithmetic_eq_lem_236 R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (val_exists_lem_96 h)]; exact R.one_mem⟩

theorem log_height_finrank_log_le_lem {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ core_arithmetic_eq_lem_236 R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR polynomial_rings_eq_of_mvpoly_poly_lem_1140)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end CoreArithmeticNs3674

theorem CoreArithmeticNs3674 : IsCoreArithmeticEqPred1704 := by
  intro h_step_hyp_61058 h_step_hyp_26684 hComp h_step_hyp_44100 h_step_hyp_55806 h_step_hyp_41432 M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.combinatorics_graph_eq_lem_462
  have h_step_hyp_18454 : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, h_step_hyp_42952⟩ := M.atlas.cover W h_step_hyp_18454
  have h_mem_hyp_452 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (h_step_hyp_42952 hx)
  obtain ⟨⟨B, hB, h_step_hyp_57856⟩, u, hu, hu1, h_step_hyp_45222⟩ := h_step_hyp_41432 M Γ c hc h_mem_hyp_452
  set A := CoreArithmeticNs3674.core_arithmetic_eq_lem_236 c.1 W with hA
  have h_le_hyp_7178 : ∀ {f}, f ∈ A → f ∈ W := fun hf => CoreArithmeticNs3674.log_height_finrank_log_le_lem h_step_hyp_42952 hf
  have h_step_hyp_61688 : c.1 ≤ A := CoreArithmeticNs3674.matrix_linear_le_lem_832 c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f h_cont_hyp_40 ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩
    have hρ : Γ.ρ ⟨_, h_mem_hyp_452 polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ = 0 := by
      have e : (⟨_, h_mem_hyp_452 polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ : Γ.V) = ⟨s, h_mem_hyp_452 hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, h_cont_hyp_40⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := h_step_hyp_45222 ⟨_, h_mem_hyp_452 polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ polynomial_rings_eq_of_mvpoly_poly_lem_1140 hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have h_ne_zero_hyp_1776 : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ h_ne_zero_hyp_1776
        have matrix_linear_eq_zero_lem_1192 : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at matrix_linear_eq_zero_lem_1192 ⊢
        linear_combination matrix_linear_eq_zero_lem_1192
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f h_cont_hyp_40 h
      refine step f h_cont_hyp_40 (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) h_cont_hyp_40
  refine ⟨A, ⟨hQ, fun f hf => hWV (h_le_hyp_7178 hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (h_le_hyp_7178 hf)
    · intro hq
      have h_step_hyp_57196 : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (h_step_hyp_42952 hg)
      obtain ⟨-, -, hloc⟩ := h_step_hyp_61058 Γ.L B.toSubring h_step_hyp_57856.val_fld_3698 h_step_hyp_57856.fraction
      obtain ⟨s', hs', h_le_hyp_8820, h_step_hyp_25734⟩ := (hloc Q h_step_hyp_57196).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := h_step_hyp_25734
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 h_le_hyp_8820
      have hs0 : s.1 ≠ 0 := CoreArithmeticNs3674.val_exists_lem_96 hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (h_le_hyp_7178 hfA)⟩, hfA, ?_⟩
      have h_mvpoly_poly_ne_zero_hyp_22 : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_8820; exact zero_ne_one h_le_hyp_8820
      apply mul_left_cancel₀ h_mvpoly_poly_ne_zero_hyp_22
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have h_eq_hyp_7034 : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hf
    refine ⟨s * f.1, polynomial_rings_eq_of_mvpoly_poly_lem_1140, by rw [map_mul, hs1, h_eq_hyp_7034, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (CoreArithmeticNs3674.val_exists_lem_96 h_eq_hyp_7034), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (h_step_hyp_26684 M.O M.K c.1 c.2 (M.atlas.artin_galois_eq_lem_7100 c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion h_step_hyp_61688).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, CoreArithmeticNs3674.convex_measure_mem_lem_6 y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (CoreArithmeticNs3674.val_exists_lem_96 y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, log_height_finrank_log_le_lem_8⟩ := z.2
          refine ⟨(⟨_, log_height_finrank_log_le_lem_8⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f h_cont_hyp_40 a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f h_cont_hyp_40 ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨h_step_hyp_49488, -, hmem⟩ := h_step_hyp_44100 M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, h_le_hyp_8424⟩ ⟨b, hb, h_tendsto_hyp_68⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem h_le_hyp_8424 b) (A.smul_mem h_tendsto_hyp_68 a)
        mul_mem' := by
          rintro g h ⟨a, ha, h_le_hyp_8424⟩ ⟨b, hb, h_tendsto_hyp_68⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem h_le_hyp_8424 h_tendsto_hyp_68
        neg_mem' := by
          rintro g ⟨a, ha, h_le_hyp_8424⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem h_le_hyp_8424⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, h_le_hyp_8424⟩ := (hmem g).1 hg
      exact ⟨a, ha, h_step_hyp_61688 h_le_hyp_8424⟩
    obtain ⟨h_mem_hyp_1504, -, -⟩ :=
      h_step_hyp_61058 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring h_step_hyp_49488.val_fld_3698 h_step_hyp_49488.fraction
    have hfC : f ∈ C := by
      refine h_mem_hyp_1504 C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, h_step_hyp_61688, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := hf
    exact ⟨s, hs, CoreArithmeticNs3674.val_exists_lem_96 hs1, CoreArithmeticNs3674.convex_measure_mem_lem_6 hs hs1, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩

end Arithmetic2.SmoothCurve
