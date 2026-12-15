import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem submodule_iff_lem_210 {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (matrix_linear_le_lem_250 : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (supp_deg_mem_lem : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => matrix_linear_le_lem_250 _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => supp_deg_mem_lem c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem abs_iff_lem_176 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (α : Place k F → F) :
    α ∈ submoduleDef_68 k F ↔ {P : Place k F | ¬ P.suppSumProdDef 0 (α P)}.Finite := by
  unfold submoduleDef_68
  refine submodule_iff_lem_210 _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.matrix_linear_le_lem_2294 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) h)

private theorem matrix_linear_prop_lem_1718 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (E : SchemesCurvesNs8 k F)
    (α : Place k F → F) : α ∈ submoduleDef_54 E ↔ ∀ P : Place k F, P.suppSumProdDef (-(E P)) (α P) := by
  unfold submoduleDef_54
  refine submodule_iff_lem_210 _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.matrix_linear_le_lem_2294 _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (ha P)

private theorem matrix_linear_mem_lem_438 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (D : SchemesCurvesNs8 k F)
    {α : Place k F → F} (h : ∀ P : Place k F, P.suppSumProdDef (-(D P)) (α P)) : α ∈ submoduleDef_68 k F := by
  rw [abs_iff_lem_176 hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem matrix_linear_mem_lem_1634 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (D : SchemesCurvesNs8 k F)
    {q : F} (hq : ∀ P : Place k F, P.suppSumProdDef (-(D P)) q) {α : Place k F → F} (hα : α ∈ submoduleDef_68 k F) :
    (fun P => q * α P) ∈ submoduleDef_68 k F := by
  rw [abs_iff_lem_176 hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.matrix_linear_le_lem_176 hM (hq P) h.1)

private theorem tensor_liouville_eq_zero_lem_2 (hC : ArtinGaloisStruct412) (P : Place k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.suppSumProdDef 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold Place.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.abs_eq_zero_lem_240 hC hc)).symm

private theorem matrix_linear_ne_zero_lem_552 (hK : ArtinGaloisStruct500) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (Φ : Frame k F)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have h_step_hyp_21172 : z ≠ 0 := by
    intro h
    rw [h, P.artin_galois_eq_zero_lem_4] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, h_abs_le_hyp_118⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.nat_deg_exists_lem Φ.x :=
    ⟨(2 - P.nat_deg_exists_lem Φ.x).toNat + 2, by omega, by omega⟩
  have core_arithmetic_exists_lem_718 : 2 ≤ P.nat_deg_exists_lem (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ h_step_hyp_21172) hx, P.artin_galois_eq_lem_18 hM h_step_hyp_21172, hz]
    omega
  have h_ne_zero_hyp_1752 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.artin_galois_eq_lem_102 hM] at hz
    omega
  have hzw : P.nat_deg_exists_lem (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.suppSumProdDef 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have h_eq_hyp_8490 := (P.matrix_linear_iff_lem_570 h_ne_zero_hyp_1752).mp h1
    by_contra coeff_ne_zero_of_val_lem
    have h2 : P.suppSumProdDef 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.matrix_linear_eq_lem_4472 hM hA (Or.inr (by omega)) (Or.inr core_arithmetic_exists_lem_718)
    rw [add_sub_cancel_right, P.matrix_linear_iff_lem_570 h_step_hyp_21172] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.artin_galois_eq_zero_lem_4] at e1
  rw [hD, P.artin_galois_eq_lem_18 hM h_step_hyp_21172, hz] at e2
  omega

private theorem matrix_linear_eq_lem_13492 (hI : ArtinGaloisStruct230) (h_step_hyp_57816 : ArtinGaloisStruct182) : Nonempty (Place k F) := by
  by_contra coeff_ne_zero_of_val_lem
  rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
  have htop : matrixDef_200 k (0 : SchemesCurvesNs8 k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact coeff_ne_zero_of_val_lem.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ h_step_hyp_57816 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem finrank_eq_lem_68 (h_step_hyp_36800 : ArtinGaloisNs52) (h_step_hyp_14040 : FinrankStruct12) (h_step_hyp_32752 : SumStruct98) (hI : ArtinGaloisStruct230)
    (h_step_hyp_57816 : ArtinGaloisStruct182) (hRS : ArtinGaloisStruct148) (hK : ArtinGaloisStruct500) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hP : ArtinGaloisStruct334) (Φ : Frame k F) (E : SchemesCurvesNs8 k F) :
    finrankDef_8 k E = Module.finrank k (matrixDef_200 k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := h_step_hyp_14040 k F
  have : FiniteDimensional k (mvpolyPolyDef_588 k E) := (hγ E).1
  have : FiniteDimensional k (matrixDef_200 k (Φ.K - E)) := h_step_hyp_57816 k F _
  obtain ⟨lam, val_fld_4140, hdiag⟩ := h_step_hyp_32752 k F Φ
  have hL : ∀ q : F, q ∈ matrixDef_200 k (Φ.K - E) → ∀ P : Place k F, P.suppSumProdDef (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have h_mem_hyp_370 : ∀ q : F, q ∈ matrixDef_200 k (Φ.K - E) → ∀ a : Place k F → F, ∀ P : Place k F,
      P.suppSumProdDef (-(E P)) (a P) → P.suppSumProdDef (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.matrix_linear_le_lem_176 hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : matrixDef_200 k (Φ.K - E) →ₗ[k] submoduleDef_68 k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : Place k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have h_step_hyp_52442 : ∀ q α, C q α = lam (fun P => (q : F) * (α : Place k F → F) P) := fun _ _ => rfl
  have det_exists_lem_30 : Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 E ⊔ prod_eq_lem_8 k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, h_step_hyp_52442, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, h_step_hyp_37684⟩ := hα
    have hsplit : (fun P => (q : F) * (α : Place k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at h_step_hyp_37684
      ext P
      rw [← h_step_hyp_37684]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (matrix_linear_prop_lem_1718 hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [val_fld_4140 _ (matrix_linear_mem_lem_438 hM hA hC Φ.K fun P => h_mem_hyp_370 q q.2 y P (hy' P)) ∅
        (fun P _ => h_mem_hyp_370 q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have h_step_hyp_48420 : LinearMap.ker C.flip ≤ Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 E ⊔ prod_eq_lem_8 k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : matrixDef_200 k (Φ.K - E), lam (fun P => (q : F) * (α : Place k F → F) P) = 0 :=
      fun q => by rw [← h_step_hyp_52442, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : Place k F → F := (α : Place k F → F) with h_step_hyp_7092
    have ha : a ∈ submoduleDef_68 k F := α.2
    have hT : {P : Place k F | ¬ P.suppSumProdDef (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((abs_iff_lem_176 hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.suppSumProdDef (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = matrixDef_200 k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, artin_galois_exists_lem_314, h_step_hyp_56594⟩ := (h_step_hyp_36800 k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := val_fld_4140 _ (matrix_linear_mem_lem_1634 hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => h_mem_hyp_370 q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (matrix_linear_prop_lem_1718 hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.matrix_linear_eq_lem_9004 hM (artin_galois_exists_lem_314 P hP)
      rwa [neg_sub] at h
    · exact P.matrix_linear_eq_lem_4472 hM hA (hout P hP) (h_step_hyp_56594 P hP)
  let Ψ := (Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 E ⊔ prod_eq_lem_8 k F)).liftQ C.flip det_exists_lem_30
  have h_step_hyp_43534 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ h_step_hyp_48420)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra polynomial_rings_eq_lem_1442
    have h_step_hyp_23164 : (q : F) ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (Subtype.ext h)
    obtain ⟨P⟩ := matrix_linear_eq_lem_13492 (k := k) (F := F) hI h_step_hyp_57816
    have hz := P.matrix_linear_exists_lem_1188 hP
    have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
    have hDz := matrix_linear_ne_zero_lem_552 hK hM hA Φ P hz
    let α₀ : Place k F → F := fun Q => if Q = P then Φ.D P.polynomial_rings_exists_lem_18 / (P.polynomial_rings_exists_lem_18 * q) else 0
    have hα₀ : α₀ ∈ submoduleDef_68 k F := by
      rw [abs_iff_lem_176 hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra coeff_ne_zero_of_val_lem
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp coeff_ne_zero_of_val_lem
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.matrix_linear_le_lem_2294 0)
    have zmodDef_48 := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, h_step_hyp_43534, h_step_hyp_52442, LinearMap.zero_apply] at zmodDef_48
    have hsum := val_fld_4140 _ (matrix_linear_mem_lem_1634 hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.matrix_linear_le_lem_2294 _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18 := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have IsSumExistsPred28 : P.suppSumProdDef (-(Φ.K P) - 1) (Φ.D P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18) := by
      right
      rw [P.sum_prod_ne_zero_lem_10 hM hDz h_step_hyp_21172, hz, hK k F Φ P _ hz]
      omega
    have matrix_linear_le_lem_796 : Φ.D P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18 * P.polynomial_rings_exists_lem_18 / Φ.D P.polynomial_rings_exists_lem_18 = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz IsSumExistsPred28, matrix_linear_le_lem_796, tensor_liouville_eq_zero_lem_2 hC P] at hsum
    exact one_ne_zero (hsum.symm.trans zmodDef_48)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (matrixDef_200 k (Φ.K - E) →ₗ[k] k) = Module.finrank k (matrixDef_200 k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (mvpolyPolyDef_588 k E →ₗ[k] k) = Module.finrank k (mvpolyPolyDef_588 k E) :=
    Subspace.dual_finrank_eq
  unfold finrankDef_8
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem matrix_linear_eq_lem_2296 : IsArtinGaloisEqPred236 := by
  intro h_step_hyp_36800 h_step_hyp_14040 h_step_hyp_32752 hI h_step_hyp_57816 h_step_hyp_18902 h_step_hyp_27016 hRS hK h_step_hyp_6430 hM hA hC h_step_hyp_55400 hP k F _ _ _ _ Φ E
  exact finrank_eq_lem_68 h_step_hyp_36800 h_step_hyp_14040 h_step_hyp_32752 hI h_step_hyp_57816 hRS hK hM hA hC hP Φ E

end Arithmetic2.CoreArithmeticNs3662
