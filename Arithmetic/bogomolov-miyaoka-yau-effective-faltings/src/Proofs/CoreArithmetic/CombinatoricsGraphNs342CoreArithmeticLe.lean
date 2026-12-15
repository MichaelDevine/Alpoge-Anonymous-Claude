import Proofs.CoreArithmetic.CombinatoricsGraphNs342Approx
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_le_lem_2026 {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem core_arithmetic_eq_lem_15850 : IsArtinGaloisEqPred1908 := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg coeff_ne_zero_of_val_lem
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hBD L Ω F t hB X b S M hM β hβ h2 coeff_ne_zero_of_val_lem
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold ComplexAnalyticNs64.CoreArithmeticNs2844
  generalize S.log_eventually_lem_8 β = φ at *
  have combinatoricsGraphDef_40 : ∀ δ ∈ S.convexMeasureDef_14, M.IsPolynomialRingsExistsPred102 s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.core_arithmetic_le_lem_834, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.core_arithmetic_iff_lem_1046 this.le).mp this
  have n1 := S.artin_galois_ne_zero_lem_92.mpr hβ
  have polynomial_rings_not_lem_24 := S.artin_galois_ne_zero_lem_92.mpr f1
  have ne : S.matrix_linear_eq_lem_3368 φ ≠ S.matrix_linear_eq_lem_3368 β := fun h => f2 (S.inj_bij_eq_lem_2 h)
  obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.matrix_linear_eq_lem_3368 β).1 → u i = 0) ∧
      (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (u (S.matrix_linear_eq_lem_3368 β).1) = -1 ∧ (S.matrix_linear_eq_lem_3368 φ).2.nat_deg_exists_lem (u (S.matrix_linear_eq_lem_3368 φ).1) = 1 ∧
      ∀ δ ∉ S.convexMeasureDef_14, δ.1 = (S.matrix_linear_eq_lem_3368 β).1 → δ.2.nat_deg_exists_lem (u δ.1) = 0 := by
    clear polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 st linear_recurrence_eq_lem_836 h2
    generalize S.matrix_linear_eq_lem_3368 β = ψ at *
    generalize S.matrix_linear_eq_lem_3368 φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, matrix_linear_le_lem_2088, -⟩ := hC.val_fld_4380 L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using matrix_linear_le_lem_2088 R (fun h => hR (h ▸ polynomial_rings_not_lem_24)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.convexMeasureDef_14, δ.1 = (S.matrix_linear_eq_lem_3368 β).1 → u δ.1 * M.IsPolynomialRingsExistsPred102 s H δ ≠ 0 ∧ δ.2.nat_deg_exists_lem (u δ.1 * M.IsPolynomialRingsExistsPred102 s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.CoreArithmeticNs3758}, γ.2.nat_deg_exists_lem (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, Place.artin_galois_eq_zero_lem_4])
    rcases (linear_recurrence_eq_lem_836 δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (combinatoricsGraphDef_40 _ hδ), by rw [hC.val_eq_lem_308 _ _ _ _ _ (nz (by omega)) (combinatoricsGraphDef_40 _ hδ)]; omega⟩
  let c : S.CoreArithmeticNs3758 → L := fun δ => δ.2.val (u δ.1 * M.IsPolynomialRingsExistsPred102 s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.convexMeasureDef_14 (fun δ => algebraMap L _ (c (S.matrix_linear_eq_lem_3368 δ)) / M.IsPolynomialRingsExistsPred102 s H δ)
    fun δ => 1 - δ.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.matrix_linear_eq_lem_3368 β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.convexMeasureDef_14, δ.1 ≠ (S.matrix_linear_eq_lem_3368 β).1 →
      (δ.2.suppSumProdDef 0 (y δ.1 * M.IsPolynomialRingsExistsPred102 s H δ) ∧ δ.2.val (y δ.1 * M.IsPolynomialRingsExistsPred102 s H δ) = c (S.matrix_linear_eq_lem_3368 δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨core_arithmetic_eq_lem_22078 hC _ ?_, (core_arithmetic_eq_lem_22078 hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hy δ hδ) (.inr (le_refl (δ.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (combinatoricsGraphDef_40 δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.CoreArithmeticNs3758, δ.1 = (S.matrix_linear_eq_lem_3368 β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.CoreArithmeticNs1634 {(S.matrix_linear_eq_lem_3368 β).1} := fun γ hγ h1 h2 => S.other γ (S.inj_iff_lem_34.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.matrix_linear_eq_lem_3368 β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.convexMeasureDef_14.filter (·.1 = (S.matrix_linear_eq_lem_3368 β).1) = {S.matrix_linear_eq_lem_3368 φ, S.matrix_linear_eq_lem_3368 β} from ?_, Finset.sum_pair ne, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((linear_recurrence_eq_lem_836 γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨polynomial_rings_not_lem_24, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have prop_fld_1140 := S.artin_galois_ne_zero_lem_92.mpr hδ
      by_cases h1 : δ.1 = (S.matrix_linear_eq_lem_3368 β).1
      · rw [(off _ prop_fld_1140 (ap δ hδ h1)).1.2, S.prop_fld_1118, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.matrix_linear_eq_lem_3368 δ).1 = (S.matrix_linear_eq_lem_3368 β).1
      · rw [on _ h3]
      · rw [(off _ prop_fld_1140 h3).1.2, S.prop_fld_1118, (off _ prop_fld_1140 h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (wittMvpolyPolyDef_84 δ hδ h).ge)
  have coreArithmeticDef_324 : ∀ δ ∈ S.convexMeasureDef_14, (S.matrix_linear_eq_lem_3368 δ).1 = (S.matrix_linear_eq_lem_3368 β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.nat_deg_exists_lem (M.red δ.1 (s δ.1 • a)) = -δ.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.artin_galois_ne_zero_lem_92.mpr hδ) h
    have core_arithmetic_eq_lem_23628 := h3.trans_ne (((S.matrix_linear_eq_lem_3368 δ).2.core_arithmetic_iff_lem_16 hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.IsPolynomialRingsExistsPred102 s H δ ≠ 0 := fun e => core_arithmetic_eq_lem_23628 ((δ.2.matrix_linear_iff_lem_4 hC h1).mpr (.inl e))
    have h_dvd_hyp_98 := (δ.2.core_arithmetic_iff_lem_16 hC h7 h1).mp core_arithmetic_eq_lem_23628
    rw [hC.val_eq_lem_308 _ _ _ _ _ (left_ne_zero_of_mul h7) (combinatoricsGraphDef_40 δ hδ), ← (a1 _).2] at h_dvd_hyp_98
    exact ⟨(hV.core_arithmetic_iff_lem_1046 (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := coreArithmeticDef_324 β hβ rfl
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := coreArithmeticDef_324 φ f1 tt
  have z : witt_subspace_eq_zero_lem (M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1) a = 0 := (st a _ _ p1 witt_subspace_eq_lem_336).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x → 0 ≤ x.nat_deg_exists_lem a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.convexMeasureDef_14
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.convexMeasureDef_14, M.Over x δ → x.nat_deg_exists_lem (H δ) = 0 → 0 ≤ x.nat_deg_exists_lem a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.val_eq_lem_308 _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (linear_recurrence_eq_lem_836 γ hγ).mp h1 with rfl | rfl <;> rw [M.core_arithmetic_iff_lem_572] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x → x.nat_deg_exists_lem a = 0 := fun x hx => by
    by_contra h
    rw [sum_mem_lem_710 _ a (hC.val_fld_6160 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => core_arithmetic_le_lem_2026 (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, log_le_lem_40, s2, neg_neg], ?_⟩
  · refine x.core_arithmetic_ne_zero_lem_790 hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, witt_subspace_eq_lem_336, inv_one]
  · rw [hV.core_arithmetic_ne_zero_lem_542 witt_subspace_eq_lem_336, φ.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ((hV.core_arithmetic_iff_lem_1046 witt_subspace_eq_lem_336.le).mp witt_subspace_eq_lem_336)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
