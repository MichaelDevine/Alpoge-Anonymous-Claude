module
public import Proofs.WittSubspace.CoreArithmeticNs1322PolynomialRingsNs182
public import Proofs.WittSubspace.CoreArithmeticNs1322Prime100
public import Proofs.ArtinGalois.WittSubspaceNs344CoeffEqMvpoly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_le_lem_158 {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y := by
  intro Q hQ
  rw [supp_iff_lem_50] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem artin_galois_mem_of_submodule_lem_6 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {s t : ℝ} (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 t)
    (hx : x ∈ M * IsSubmoduleAbsLePred p dep K 1 s) : y * x ∈ M * IsSubmoduleAbsLePred p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * IsSubmoduleAbsLePred p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (witt_subspace_mem_lem_190 hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem submodule_le_lem_20 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (h₁ hu) (h₂ core_arithmetic_eq_lem_15176)

theorem artin_galois_le_lem_802 {n : ℕ} {κ : Type} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submodule_le_lem_158 (by exact_mod_cast h)))

variable [CharP K p]

theorem artin_galois_le_lem_54 {n : ℕ} {κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    IsConvexMeasureLePred100 p K n t b r ≤ IsConvexMeasureLePred100 p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (submodule_le_lem_158 (by exact_mod_cast h)))

theorem tot_deg_mem_of_mvpoly_poly_lem_18 {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K h ∈ IsSubmoduleAbsLePred p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.tot_deg_mem_of_mvpoly_poly_lem (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem mvpoly_poly_le_of_witt_lem {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      coeffDef_64 p K n (β := β) den = IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (MatrixLinearNs166 K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (MatrixLinearNs166 K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (MatrixLinearNs166 K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a))) =
        (IsPolynomialRingsExistsPred102 p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [wittMvpolyPolyDef_6, f, IsPolynomialRingsExistsPred102, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, IsPolynomialRingsExistsPred102, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem artin_galois_eq_lem_3344 {n : ℕ} {σ α β : Type} (e : σ → α) (Q : MatrixLinearNs166 K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [witt_subspace_lt_lem_122, witt_subspace_lt_lem_122, witt_subspace_lt_lem_122, rename_rename]
  rfl

end

theorem artin_galois_eq_lem_4924 : IsWittMvpolyPolyLePred50 := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT h_mem_hyp_3354 hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, h_step_hyp_56518, -⟩ := hT p K n
  obtain ⟨h_step_hyp_56336, h_step_hyp_59052, -, -, -⟩ := h_step_hyp_56518 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨h_step_hyp_31920, -, -, h_step_hyp_45950, -⟩ := h_step_hyp_56518 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', h_step_hyp_58804, hI'⟩ := h_step_hyp_59052 I
  obtain ⟨h₀, hh₀, hd₀⟩ := mvpoly_poly_le_of_witt_lem (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := coeffDef_64 p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ IsSubmoduleAbsLePred p _ K 1 k := by
    rw [hd₀]
    exact submodule_le_lem_158 (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (tot_deg_mem_of_mvpoly_poly_lem_18 hn _)
  have h_step_hyp_58130 : q ∈ IsSubmoduleAbsLePred p _ K 1 k := h_step_hyp_56336 1 k Q (supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 hQ b hb).le.trans hγ)
  have h_mem_hyp_222 : a' ∈ IsSubmoduleAbsLePred p _ K 1 k := h_step_hyp_31920 1 k A hA
  have h_le_hyp_7720 : pull p K n Sum.inl (IsPolynomialRingsExistsPred102 p _ K h₀) = d := by rw [h_step_hyp_45950, hd₀]
  have h_dvd_hyp_110 : pull p K n Sum.inl (pull p K n e Q) = q := (artin_galois_eq_lem_3344 e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨complexAnalyticDef_134, hbc⟩ : ∃ complexAnalyticDef_134, complexAnalyticDef_134 = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1066, artin_galois_eq_lem_7246⟩ : ∃ mvpoly_poly_eq_lem_1066, mvpoly_poly_eq_lem_1066 = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have h_eq_hyp_642 : θ ≤ m := by omega
  have h_le_hyp_12820 : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have h_le_hyp_4802 : θ ≤ b' := h_eq_hyp_642.trans h_le_hyp_12820
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have h_step_hyp_2370 : IsMvpolyPolyNeZeroPred8 p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have h_tot_deg_le_hyp_70 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ IsSubmoduleAbsLePred p _ K 1 b' := by
    refine Submodule.sub_mem _ (submodule_le_lem_158 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hdk _) (abs_mem_lem_232 h_step_hyp_58130 _)))
      (submodule_le_lem_158 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_222 _) (abs_mem_lem_232 hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (IsPolynomialRingsExistsPred102 p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, h_le_hyp_7720, h_dvd_hyp_110] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have h_step_hyp_10362 := hS.IsConvexMeasureLePred100 b' _ h_le_hyp_4802 h_tot_deg_le_hyp_70 h_step_hyp_2370
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ mvpoly_poly_eq_lem_1066 * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, artin_galois_eq_lem_7246, pow_add, pow_add]
    ring
  rw [hsplit] at h_step_hyp_10362
  have h_step_hyp_45570 : d ^ (n * (b' - θ)) * a' ^ m ∈ IsSubmoduleAbsLePred p _ K 1 complexAnalyticDef_134 := by
    refine submodule_le_lem_158 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hdk _) (abs_mem_lem_232 h_mem_hyp_222 _))
    have h1 : n * (b' - θ) * k + m * k ≤ complexAnalyticDef_134 := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have h_le_hyp_10488 : θ - 1 + 1 = θ := by omega
  have h_eq_hyp_6070 : IsConvexMeasureLePred100 p K n θ b' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b' + n * k * b' : ℕ) ≤
      IsConvexMeasureLePred100 p K n ((θ - 1 + 1 : ℕ) : ℝ) complexAnalyticDef_134 (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 complexAnalyticDef_134 := by
    rw [h_le_hyp_10488]
    refine submodule_le_lem_20 (artin_galois_le_lem_54 _ _ ?_) (submodule_le_lem_158 ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ complexAnalyticDef_134 := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := h_mem_hyp_3354 hT p K n α β den num k mvpoly_poly_eq_lem_1066 (θ - 1) complexAnalyticDef_134 (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    h_step_hyp_45570 (h_eq_hyp_6070 h_step_hyp_10362) (by rw [h_step_hyp_58804]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [h_le_hyp_10488, ← hd] at hout
  have h_le_hyp_1984 : mvpoly_poly_eq_lem_1066 * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : mvpoly_poly_eq_lem_1066 = n * b' + j * m := by
      rw [artin_galois_eq_lem_7246, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel h_le_hyp_4802]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, wittSubspaceDef_828, ← hm]
    simpa [hb'] using h3
  have h_step_hyp_20100 := artin_galois_mem_of_submodule_lem_6 (abs_mem_lem_232 hdk (E - mvpoly_poly_eq_lem_1066 * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_hyp_1984] at h_step_hyp_20100
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine submodule_le_lem_20 (sup_le_sup ?_ (artin_galois_le_lem_802 _ ?_)) (submodule_le_lem_158 ?_) h_step_hyp_20100
  · apply le_of_eq
    rw [IsWittMvpolyPolyExistsPred22, hcast, hY, hm]
  · have h1 : (k + 2) * complexAnalyticDef_134 = wittSubspaceDef_762 n k θ a := by rw [wittSubspaceDef_762, ← hm, hbc, hb']; ring
    calc complexAnalyticDef_134 ≤ (k + 2) * complexAnalyticDef_134 := Nat.le_mul_of_pos_left complexAnalyticDef_134 (by omega)
      _ = wittSubspaceDef_762 n k θ a := h1
      _ ≤ wittSubspaceDef_762 n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * complexAnalyticDef_134 = wittSubspaceDef_762 n k θ a := by rw [wittSubspaceDef_762, ← hm, hbc, hb']; ring
    have h_step_hyp_49368 : E = mvpoly_poly_eq_lem_1066 * θ + (E - mvpoly_poly_eq_lem_1066 * θ) := (Nat.add_sub_cancel' h_le_hyp_1984).symm
    have h2 : ((k + 2) * complexAnalyticDef_134 + k * mvpoly_poly_eq_lem_1066 * θ : ℕ) + (E - mvpoly_poly_eq_lem_1066 * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * complexAnalyticDef_134 + k * mvpoly_poly_eq_lem_1066 * θ + (E - mvpoly_poly_eq_lem_1066 * θ) * k = wittSubspaceDef_762 n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [h_step_hyp_49368]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
