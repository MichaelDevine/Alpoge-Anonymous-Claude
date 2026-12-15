import Proofs.WittSubspace.FixedDegreePolynomialRings672Part2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)
open WittSubspaceNs1142

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma witt_subspace_eq_lem_2636 (a b : CombinatoricsGraphNs4 fun _ : Fin 1 => m + 1) :
    deg_ne_lem p (1 : Fin 1 → ℝ) (a + b) = deg_ne_lem p (1 : Fin 1 → ℝ) a + deg_ne_lem p (1 : Fin 1 → ℝ) b := by
  unfold deg_ne_lem
  exact map_add _ _ _

private lemma coeff_mem_of_submodule_mono_lem {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : CoreArithmeticNs16 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma coeff_mem_lem_238 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : CoreArithmeticNs16 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, deg_ne_lem p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, deg_ne_lem p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J matrix_eq_zero_lem_168
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using matrix_eq_zero_lem_168)
    have h_eq_hyp_8490 : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h_eq_hyp_8490
  | succ c ih =>
    intro J matrix_eq_zero_lem_168
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have matrix_linear_le_lem_250 : deg_ne_lem p (1 : Fin 1 → ℝ) J = deg_ne_lem p 1 q.1 + deg_ne_lem p 1 q.2 := by
      rw [← hq]; exact witt_subspace_eq_lem_2636 _ _
    by_cases h_step_hyp_51816 : deg_ne_lem p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ h_step_hyp_51816)
        (coeff_mem_of_submodule_mono_lem N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : deg_ne_lem p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at matrix_eq_zero_lem_168 ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma witt_subspace_le_lem_1068 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (m d e : ℕ)
    (he : e ≤ artinGaloisDef_40 (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ artinGaloisDef_40 (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 (m + 2)
  obtain ⟨core_arithmetic_le_of_exp_norm_lem, -, hsum, -⟩ := hG _ hF
  unfold artinGaloisDef_40 at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := coreArithmeticDef_1626 (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := core_arithmetic_le_of_exp_norm_lem 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ coreArithmeticDef_1626 (m + 2) d
    unfold coreArithmeticDef_1626
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := core_arithmetic_le_of_exp_norm_lem _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := core_arithmetic_le_of_exp_norm_lem _ 81 d d (by norm_num) le_rfl
  have core_arithmetic_eq_lem_23628 : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := core_arithmetic_eq_lem_23628
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma witt_subspace_mem_of_submodule_lem_36 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma witt_subspace_mem_of_submodule_lem_16 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem witt_subspace_eq_lem_2692 : WittSubspaceNs1142 := by
  intro span witt_subspace_eq_of_mvpoly_poly_lem_350 elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := witt_subspace_le_lem_1068 witt_subspace_eq_of_mvpoly_poly_lem_350 m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ IsPolyCoeffNatDegLePred6 polynomial_rings_le_of_mvpoly_poly_lem_152
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (wittSubspaceDef_404 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, h_step_hyp_17980⟩ : ∃ α, α = wittSubspaceDef_126 l b₀ := ⟨_, rfl⟩
  have h_step_hyp_538 : Finsupp.weight (wittSubspaceDef_404 (p := p) l) α =
      Finsupp.weight (wittSubspaceDef_404 (p := p) l) b₀ := by
    have h := witt_subspace_eq_lem_1894 l b₀
    rw [← h_step_hyp_17980] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (wittSubspaceDef_404 (p := p) l)
        (Finsupp.mapDomain (polynomialRingsDef_672 l) (wittSubspaceDef_24 l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [wittSubspaceDef_404, polynomialRingsDef_672]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (wittSubspaceDef_404 (p := p) l) b ≤
      Finsupp.weight (wittSubspaceDef_404 (p := p) l) α := fun b hb => h_step_hyp_538 ▸ hmax b hb
  have h_step_hyp_15086 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    simp [h_step_hyp_17980, wittSubspaceDef_126, core_arithmetic_eq_lem_15176]
  obtain ⟨f, h_step_hyp_24744⟩ : ∃ f, f = wittSubspaceDef_680 l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [h_step_hyp_24744, h_step_hyp_17980]; exact witt_subspace_ne_zero_of_supp_lem_2 l Q hb₀
  have h_supp_le_hyp : ∀ a ∈ f.support, absDef_436 p a 0 ≤ d * p ^ m := h_step_hyp_24744 ▸ supp_le_lem_46 l α Q IsPolyCoeffNatDegLePred6
  have h_step_hyp_35008 : ∀ a ∈ f.support, deg_ne_lem p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [WittSubspaceHelpersNs.sum_eq_lem_1924, Fin.sum_univ_one, div_le_iff₀ matrix_linear_eq_lem_7668]
    exact_mod_cast h_supp_le_hyp a ha
  have h_step_hyp_40660 : ∀ n : ℕ, f ^ n ∈ IsSubmoduleAbsLePred p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine supp_iff_lem_50.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [deg_ne_lem]
    | succ n ih =>
      rw [pow_succ]
      have := witt_subspace_mem_lem_190 ih (supp_iff_lem_50.2 h_step_hyp_35008)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, infPlaceFinPlaceDiscrDef, h_step_hyp_48972, h_step_hyp_40868, h_mem_hyp_3576⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using h_step_hyp_40660 (4 * (m + 1)))
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y : ArtinGaloisNs1088 p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, h_step_hyp_5108⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨h_mono_hyp_24, h_le_hyp_11368, h_step_hyp_52478, h_step_hyp_28204, -, -, -, h_step_hyp_10386⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, h_step_hyp_23482, -, -, -, h_step_hyp_33628⟩ := span p K (m + 1) ι S x
  obtain ⟨submoduleDef_184, h_step_hyp_10564⟩ : ∃ submoduleDef_184 : Unit → WittVector p S,
      submoduleDef_184 = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_23620, val_fld_5822, h_step_hyp_62972, h_step_hyp_39166, -, -, -, -⟩ := span p K (m + 1) Unit S submoduleDef_184
  have hYX : ∀ k : ℝ, wittSubmoduleWittDef_2 p K (m + 1) y k ≤ wittSubmoduleWittDef_2 p K (m + 1) x k := by
    intro k
    have := h_step_hyp_33628 (Fin 1) y 1 k (fun _ => by simpa [h_step_hyp_12596] using h_step_hyp_23482 l)
    simpa using this
  have hTY : ∀ k : ℝ, wittSubmoduleWittDef_2 p K (m + 1) submoduleDef_184 k ≤ wittSubmoduleWittDef_2 p K (m + 1) y k := by
    intro k
    have := h_step_hyp_10386 Unit submoduleDef_184 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [h_step_hyp_10564, WittVector.teichmuller_coeff_zero]
        simpa [h_step_hyp_12596] using h_step_hyp_28204 0 0 (Nat.succ_pos m)
      · simp only [h_step_hyp_10564, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have h_eq_hyp_6356 : ∀ k : ℕ, z ^ k ∈ wittSubmoduleWittDef_2 p K (m + 1) submoduleDef_184 k := by
    intro k
    have h0 := h_step_hyp_39166 () 0 (Nat.succ_pos m)
    have e0 : (submoduleDef_184 ()).coeff 0 = (x l).coeff 0 := by rw [h_step_hyp_10564, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := witt_subspace_mem_of_submodule_lem_36 _ val_fld_5822 h_step_hyp_62972 h0 (p ^ m * k)
    rw [h_step_hyp_5108, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => h_step_hyp_50862 ▸ WittSubspaceHelpersNs.matrix_linear_eq_lem_4510 y f I
  have hPN : ∀ I, P.coeff I ∈ wittSubmoduleWittDef_2 p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, supp_iff_lem_50.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := supp_exists_lem_6 ha
    have h1 := h_supp_le_hyp b hb
    have h2 : absDef_436 p a 0 ≤ absDef_436 p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [WittSubspaceHelpersNs.sum_eq_lem_1924, Fin.sum_univ_one, div_le_iff₀ matrix_linear_eq_lem_7668]
    exact_mod_cast h2.trans h1
  have h_le_hyp_15198 : ∀ I, deg_ne_lem p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, h_step_hyp_12596, h_step_hyp_24744, witt_subspace_prop_of_supp_lem l x Q α hα h_step_hyp_15086 I, ← WittSubspaceHelpersNs.matrix_linear_eq_lem_4510]
    refine polynomial_rings_le_of_mvpoly_poly_lem_152 _ ?_
    have := witt_subspace_le_lem_290 (p := p) l I b₀ (IsPolyCoeffNatDegLePred6 b₀ hb₀)
    rw [← h_step_hyp_17980] at this
    push_cast at this ⊢
    linarith
  have deriv_coeff_nat_deg_le_lem_6 := coeff_mem_lem_238 _ h_mono_hyp_24 h_le_hyp_11368 h_step_hyp_52478 𝔅 d P hPN h_le_hyp_15198 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at deriv_coeff_nat_deg_le_lem_6
  have h_step_hyp_43936 : ev K (fun _ : Fin 1 => m + 1) y (IsPolynomialRingsExistsPred102 p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [IsPolynomialRingsExistsPred102]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, h_step_hyp_5108]
    congr 1
    have hu := WittSubspaceHelpersNs.coeff_eq_lem_622 (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, h_step_hyp_12596]
    exact aeval_X _ _
  have h_step_hyp_24646 : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← h_step_hyp_43936, h_step_hyp_40868, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ wittSubmoduleWittDef_2 p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (h_mem_hyp_3576 i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← WittSubspaceHelpersNs.matrix_linear_eq_lem_4510, h_step_hyp_50862, h_step_hyp_24744, shift, shift, map_pow]
    rw [hD]
    have matrix_eq_zero_lem_168 := (h_mem_hyp_3576 i).1
    have := witt_subspace_mem_of_submodule_lem_16 _ h_step_hyp_52478 𝔅 hA (deriv_coeff_nat_deg_le_lem_6 (J i) (by push_cast at matrix_eq_zero_lem_168 ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, artin_galois_exists_of_submodule_matrix_lem⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp infPlaceFinPlaceDiscrDef))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨coeff_ne_zero_of_val_lem, hs⟩ := Finset.mem_erase.mp hs
    have h1 := artin_galois_exists_of_submodule_matrix_lem s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      coeff_ne_zero_of_val_lem (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, mvpoly_poly_tot_deg_le_lem_206, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, mvpoly_poly_tot_deg_le_lem_206, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have h_mem_hyp_1716 : w₀ ∈ wittSubmoduleWittDef_2 p K (m + 1) submoduleDef_184 e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (h_step_hyp_23620 ?_ (h_eq_hyp_6356 _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have h_step_hyp_11202 : ∀ a b : ℝ, a ≤ b →
      𝔅 * wittSubmoduleWittDef_2 p K (m + 1) y a ≤ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (h_mono_hyp_24 hab hw)
  have h_step_hyp_3924 : ∀ n : ℕ, ∃ q ∈ wittSubmoduleWittDef_2 p K (m + 1) submoduleDef_184 (n * e : ℕ),
      ∃ β ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using val_fld_5822, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, h_step_hyp_57614⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have h_eq_hyp_3274 := hle s₀ hs₀
      have schemes_curves_mem_lem_272 : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have core_arithmetic_eq_lem_1694 : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine h_step_hyp_23620 ?_ (h_step_hyp_62972 _ _ _ _ h_mem_hyp_1716 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (h_step_hyp_11202 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have matrix_linear_eq_lem_8390 : z ^ k * q ∈ wittSubmoduleWittDef_2 p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            h_step_hyp_52478 _ _ _ _ (hTY _ (h_eq_hyp_6356 k)) (hTY _ hq)
          refine h_step_hyp_11202 _ _ ?_ (witt_subspace_mem_of_submodule_lem_16 _ h_step_hyp_52478 𝔅 matrix_linear_eq_lem_8390 h_step_hyp_24646)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [h_step_hyp_57614, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, h_step_hyp_57614⟩ := h_step_hyp_3924 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [h_step_hyp_5108, ← pow_mul, mul_comm]
  rw [hxz, hxz, h_step_hyp_57614]
  obtain ⟨G, h_step_hyp_26470⟩ : ∃ G, G = artinGaloisDef_40 (m + 2) 2 d := ⟨_, rfl⟩
  rw [← h_step_hyp_26470] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := h_step_hyp_23620 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [h_step_hyp_10564] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (h_mono_hyp_24 ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem submodule_abs_lt_lem_4 : SubmoduleStruct22 := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have h_step_hyp_36306 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left h_step_hyp_36306 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 IsConvexMeasureLePred100)

namespace MatrixLinearNs1548

private theorem matrix_linear_le_lem_1886 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    IsSubmoduleAbsLePred4 p dep K 1 t ≤ IsSubmoduleAbsLePred4 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem matrix_linear_le_lem_1172 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    IsSubmoduleAbsLePred p dep K 1 k ≤ IsSubmoduleAbsLePred p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem matrix_linear_le_of_prime_lem_46 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) :
    IsConvexMeasureLePred100 p K n t k r ≤ IsConvexMeasureLePred100 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (matrix_linear_le_lem_1886 ht) (matrix_linear_le_lem_1172 (by exact_mod_cast hk)))

end MatrixLinearNs1548

open MatrixLinearNs1548 in
theorem matrix_linear_eq_lem_3948 : MatrixLinearNs1548 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (matrix_linear_le_of_prime_lem_46 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (matrix_linear_le_lem_1172 (by exact_mod_cast hk)) hQ⟩

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66

theorem witt_matrix_sum_eq_lem : IsPrimeEqPred118 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * threeSiteGhzOrWittVar p
          (fun _ : ι => m + 1) S k) =
      ArtinGaloisNs1088.map (C : S →+* CoreArithmeticNs16 S fun _ : ι => m + 1) x + threeSiteGhzOrWittVar p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.RelativeForm

namespace CoreArithmeticNs3058

private noncomputable def coreArithmeticDef_2 (d : ℕ) : PolynomialRingsNs116 (Fin d) 0 :=
  PolynomialRingsNs116.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem core_arithmetic_mem_lem_834 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (coreArithmeticDef_2 d).e Finset.univ := by
  simp only [coreArithmeticDef_2, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem card_eq_zero_lem_44 (d : ℕ) : (coreArithmeticDef_2 d).PolynomialRingsNs10 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [coreArithmeticDef_2, Bounded2]

private theorem core_arithmetic_eq_lem_24044 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height_2 c = 1 := by
  simp [height_2]

private theorem core_arithmetic_prop_lem_3420 (k : Type) [Field k] (d : ℕ) (c : (coreArithmeticDef_2 d).γ → k)
    (a : Fin d → k) : IsMvpolyPolyPropPred234 (coreArithmeticDef_2 d) c a := by
  refine ⟨fun i hi => absurd (core_arithmetic_mem_lem_834 d i) hi, fun v core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (core_arithmetic_mem_lem_834 d l)⟩

end CoreArithmeticNs3058

open CoreArithmeticNs3058 in
theorem core_arithmetic_eq_lem_25198 : CoreArithmeticNs3058 := fun k _ _ d =>
  ⟨coreArithmeticDef_2 d, Empty.elim, rfl, card_eq_zero_lem_44 d, core_arithmetic_eq_lem_24044 k _, core_arithmetic_prop_lem_3420 k d _⟩

end Arithmetic2.FixedDegree
