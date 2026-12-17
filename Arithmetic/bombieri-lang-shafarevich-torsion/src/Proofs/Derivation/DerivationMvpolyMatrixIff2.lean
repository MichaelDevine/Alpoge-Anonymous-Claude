import Proofs.Derivation.DerivationMvpolyLinIndep
import Proofs.Derivation.DerivationMvpolySubmodule6
import Proofs.MvPolynomial.MvpolyIdealRingHomEq4

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem prod_iff_of_ring_hom_complex_lem {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.aux_sym_7565 b)}
    (ψ : subringDef_35 Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.aux_sym_7565 b₀ ≤ Y.aux_sym_7565 b)
    (hloc : kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l) :
    ringHomComplexDef_21 ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', ringHomComplexDef_21 ψ (mvpolyAevalDef_106 Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, h_step_28543, h_step_41663⟩ := hloc
  have h_step_10576 : (∏ i, z i ^ a i) / mvpolyAevalDef_106 Y₀ g d b₀ l ∈ Y.aux_sym_5398 b q := h_step_28543
  have h_step_22818 : ∀ l', mvpolyAevalDef_106 Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.aux_sym_5398 b q := h_step_41663
  have hmem : ∀ l', mvpolyAevalDef_106 Y₀ g d b₀ l' ∈ Y.aux_sym_5398 b q :=
    fun l' => aux_mem_lem_524 Y b q (mem_of_mvpoly_lem_109 hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.aux_sym_5398 b q :=
    prod_mem_of_finset_lem_30 _ fun i _ => aux_mem_lem_1472 (hz i).1 (a i)
  have aux_sym_5293 : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have h_step_12876 : mvpolyAevalDef_106 Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / mvpolyAevalDef_106 Y₀ g d b₀ l * mvpolyAevalDef_106 Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ h_step_12876).symm
    rw [he, aux_eq_lem_11965 ψ h_step_10576 (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : mvpolyAevalDef_106 Y₀ g d b₀ l' = mvpolyAevalDef_106 Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ aux_sym_5293).symm
    rw [he, aux_eq_lem_11965 ψ (h_step_22818 l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem matrix_lin_indep_iff_of_mvpoly_lem [Algebra k ℂ] [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀)
    (D : AuxNs484 Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := mvpoly_alg_hom_eq_lem_64 Y hy hb
  have aux_sym_5181 : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.aux_sym_7565 b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, h_step_36687, h_step_29674⟩ := Ideal.exists_le_maximal _ aux_sym_5181
  let q : PrimeSpectrum (Y.aux_sym_7565 b) := ⟨I, h_step_36687.isPrime⟩
  obtain ⟨ψ, hψ⟩ := ring_hom_complex_eq_of_alg_hom_lem_4 Y φ q h_step_29674
  obtain ⟨z, a, l₀, hloc⟩ := hS.aux_sym_4632 b q h_step_36687
  obtain ⟨aux_sym_9049, v, hDz, aux_sym_9857, aux_sym_6589, -, ht, hreg⟩ :=
    derivation_eq_lem_36 hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.aux_sym_7565 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b := ht
  have h_step_30317 : ∀ w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.aux_sym_5398 b q := hreg
  have hz : ∀ i, z i ∈ Y.aux_sym_5398 b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.aux_sym_7565 b, t ∉ q.asIdeal → ringHomComplexDef_21 ψ t ≠ 0 := by
    intro t aux_sym_8012 h
    rw [eq_of_alg_hom_complex_lem_6 ψ hψ] at h
    exact aux_sym_8012 (h_step_29674 (RingHom.mem_ker.mpr h))
  have aux_sym_2202 : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * ringHomComplexDef_21 ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [aeval_eq_of_mvpoly_alg_hom_lem_18 Y hb hφ hF ⟨_, aeval_mem_of_mvpoly_lem_27 Y b hF⟩ rfl,
      ← eq_of_alg_hom_complex_lem_6 ψ hψ]
  have h_step_28292 : ∀ l, ringHomComplexDef_21 ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := eq_of_alg_hom_complex_lem_6 ψ hψ ⟨_, aux_mem_lem_2352 Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := aux_mem_lem_871 D b h_step_30317
  have hQ := aux_mem_lem_302 D b ht'
  have hG := aux_mem_lem_2671 b ht'
  choose h_step_53533 h_step_14728 aux_sym_3178 h_step_54832 using sum_eq_lem_247 D b ht'
  obtain ⟨aux_sym_7674, h_step_41314, hR⟩ := sum_eq_lem_621 D b h_step_30317
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => ringHomComplexDef_21 ψ (v.repr (auxDef_3043 D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => ringHomComplexDef_21 ψ (auxDef_9527 D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => ringHomComplexDef_21 ψ (auxDef_1229 (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => ringHomComplexDef_21 ψ (aux_sym_3178 m i) / ringHomComplexDef_21 ψ (h_step_53533 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => ringHomComplexDef_21 ψ (rR m c) / ringHomComplexDef_21 ψ aux_sym_7674
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (ringHomComplexDef_21 ψ) (h_step_54832 m m')
    rw [sum_eq_of_finset_lem_135 ψ _ fun i _ =>
      aux_mem_lem_2430 (aux_mem_lem_524 Y b q (aux_sym_3178 m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, ringHomComplexDef_21 ψ ((aux_sym_3178 m i : K) * v.repr (auxDef_3043 D b i) m')) /
        ringHomComplexDef_21 ψ (h_step_53533 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aux_eq_lem_11965 ψ (aux_mem_lem_524 Y b q (aux_sym_3178 m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (h_step_14728 m))
    · rw [aux_eq_zero_lem_1777, zero_div]
  · ext m' m
    have h1 := congrArg (ringHomComplexDef_21 ψ) (hrR m m')
    rw [sum_eq_of_finset_lem_135 ψ _ fun c _ =>
      aux_mem_lem_2430 (aux_mem_lem_524 Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, ringHomComplexDef_21 ψ ((rR m c : K) * auxDef_9527 D b c (v m'))) /
        ringHomComplexDef_21 ψ aux_sym_7674 := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [aux_eq_lem_11965 ψ (aux_mem_lem_524 Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ h_step_41314)
    · rw [aux_eq_zero_lem_1777, zero_div]
  · intro i l
    rw [aux_sym_2202 _ _ (D.fld_163 i l), aeval_sum_lem_2 D b i l (v := v),
      sum_eq_of_finset_lem_135 ψ _ fun m _ => aux_mem_lem_2430 (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => aux_eq_lem_11965 ψ (hP i m) (hG m l)
  · intro i c
    rw [aux_sym_2202 _ _ (D.fld_2613 i c), aeval_sum_lem D b i c (v := v),
      sum_eq_of_finset_lem_135 ψ _ fun m _ => aux_mem_lem_2430 (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => aux_eq_lem_11965 ψ (hP i m) (hQ c m)
  · intro c
    rw [aux_sym_2202 _ _ (D.fld_96 c), aeval_eq_lem_10 D b aux_sym_6589 c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [aux_eq_lem_12308 b aux_sym_6589 l, h_step_28292]
  · have hζ : ∀ j, aux_sym_1565 z a j ∈ Y.aux_sym_5398 b q := by
      intro j
      unfold aux_sym_1565
      split_ifs
      · exact hz j
      · exact aux_mem_lem_103
    have aux_sym_10077 : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => ringHomComplexDef_21 ψ (aux_sym_1565 z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => ringHomComplexDef_21 ψ (aux_sym_9049 j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [aux_eq_lem_12308 b aux_sym_6589 l, h_step_28292]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [aux_eq_lem_5659 b aux_sym_6589 j l, aux_eq_lem_11965 ψ (hζ j)
          (aux_sym_9857 j _ (aux_mem_lem_524 Y b q (aux_mem_lem_2352 Y b l)))]
    have h_step_7201 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => ringHomComplexDef_21 ψ (aux_sym_9049 j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      lin_indep_complex_lem b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, aux_eq_zero_lem_1777])
        (lin_indep_complex_lem_8 ψ hunit hDz aux_sym_9857 hz)
    rw [aux_sym_10077, lin_indep_complex_iff_lem_4 h_step_7201, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := prod_iff_lem_3 ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have aux_sym_7917 := prod_iff_of_ring_hom_complex_lem ψ hS.homogeneous (hS.aux_sym_2419 b) hloc
    simp only [ne_eq] at aux_sym_7917
    rw [aux_sym_7917]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * ringHomComplexDef_21 ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => aux_sym_2202 _ _ (D.fld_2616 L)
    have h_step_55675 : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.aeval_fld_5, smul_eq_mul, div_eq_inv_mul]
    have h_step_26873 : mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b = Submodule.span (Y.aux_sym_7565 b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.fld_1895 b, h_step_55675]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : mvpolyAevalDef_106 Y₀ g d (b₀ b) l' ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [h_step_26873] at hmem
      refine eq_zero_of_submodule_lem_12 ψ (fun L => aeval_mem_of_mvpoly_lem_27 Y b (D.fld_2616 L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b := by
        rw [h_step_26873]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, eq_zero_of_submodule_lem_12 ψ
        (fun l' => mem_of_mvpoly_lem_109 hS.homogeneous (hS.aux_sym_2419 b) l') hcon hmem, mul_zero]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
