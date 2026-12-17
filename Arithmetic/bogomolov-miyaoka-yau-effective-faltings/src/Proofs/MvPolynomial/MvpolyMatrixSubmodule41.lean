import Proofs.Galois.GaloisIntermediateFieldNumberField20
import Proofs.NumberField.NumberFieldMvpolyMatrix74

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : aux_sym_280 g q C ⊥} {ψ : Fin m →
    auxDef_5114 (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def complexDef_617 (F G : auxDef_5114 (Fin g) → ℂ) (x : auxDef_5114 (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem eq_of_complex_lem_523 (F G : auxDef_5114 (Fin g) → ℂ) (w : auxDef_5114 (Fin g)) :
    aux_decl_655 1 ((2 : ℝ) • w) (complexDef_617 F G) = complexDef_617 (aux_decl_655 1 w F)
      (aux_decl_655 1 w G) := by
  funext x
  have e : complexExpDef_7 ((1 : ℝ) * auxDef_850 ((2 : ℝ) • w) x) = complexExpDef_7 ((1 : ℝ) * auxDef_850 w
    ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul, aux_eq_lem_8181, aux_eq_lem_14144]
    congr 1
    push_cast
    ring
  simp only [aux_decl_655, complexDef_617, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem eq_of_complex_lem_386 (a b : ℂ) (F G : auxDef_5114 (Fin g) → ℂ) :
    complexDef_617 (a • F) (b • G) = (a * b ^ 3) • complexDef_617 F G := by
  funext x
  simp only [complexDef_617, Pi.smul_apply, smul_eq_mul]
  ring

private theorem of_complex_lem_596 {F : auxDef_5114 (Fin g) → ℂ} (hF : AuxNs4011 Ω 1 F) :
    AuxNs4011 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complex_eq_lem_749, complex_eq_lem_556, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem aux_sym_8660 {k k' : ℝ} {F G : auxDef_5114 (Fin g) → ℂ} (hF : AuxNs4011 Ω k F)
    (hG : AuxNs4011 Ω k' G) :
    AuxNs4011 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
  ring

private theorem aux_ne_zero_lem_838 (h : AuxNs628 Ω) (p u : auxDef_5114 (Fin g)) :
    AuxNs4011 Ω 1 (complexDef_617 (aux_decl_655 1 p (matrixComplexDef_110 Ω))
    (aux_decl_655 1 u (matrixComplexDef_110 Ω))) ∧
    complexDef_617 (aux_decl_655 1 p (matrixComplexDef_110 Ω)) (aux_decl_655 1 u (matrixComplexDef_110 Ω)) ≠ 0 := by
  have aux_sym_5811 (t) := of_complex_lem_596 (h.aux_lem_17611.aux_decl_655 h t)
  have ne (t) : (fun x => aux_decl_655 1 t (matrixComplexDef_110 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 :=
    fun z => h.aux_ne_zero_lem_116 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, aux_decl_655, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (ne_zero_of_complex_lem_14 _))
  have h₂ := aux_sym_8660 (aux_sym_5811 u) (aux_sym_5811 u)
  have h₃ := aux_sym_8660 h₂ (aux_sym_5811 u)
  have e : complexDef_617 (aux_decl_655 1 p (matrixComplexDef_110 Ω)) (aux_decl_655 1 u (matrixComplexDef_110 Ω)) = _ *
    (_ * _ * _) := funext fun x =>
    congrArg (aux_decl_655 1 p (matrixComplexDef_110 Ω) ((2 : ℝ)⁻¹ • x) * ·)
      (pow_three' (aux_decl_655 1 u (matrixComplexDef_110 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by
    simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num]
      using aux_sym_8660 (aux_sym_5811 p) h₃,
    (aux_sym_5811 p).aux_ne_zero_lem_26 h h₃ (ne p) (h₂.aux_ne_zero_lem_26 h (aux_sym_5811 u) ((aux_sym_5811 u).aux_ne_zero_lem_26 h (aux_sym_5811 u) (ne u)
      (ne u)) (ne u))⟩

private theorem aux_lem_29690 (h : AuxNs628 Ω) (l)
    (p : auxDef_5114 (Fin g)) :
    aux_decl_655 1 (aux_sym_1429 l) (aux_decl_655 1 p (matrixComplexDef_110 Ω)) =
    (complexExpDef_7 (2 * auxDef_850 p (aux_sym_1429 l)) * complexExpDef_7 (l.1 ⬝ᵥ l.2 : ℤ)) • aux_decl_655 1 p
      (matrixComplexDef_110 Ω) := by
  have e := eq_of_complex_lem_118 1 p (aux_sym_1429 l) (matrixComplexDef_110 Ω)
  rw [h.complex_eq_lem_72, eq_of_complex_lem_14,
    ← aux_eq_lem_11303] at e
  rw [mul_smul, e, eq_of_complex_lem_118, add_comm p, smul_smul, ← eq_of_complex_lem_1045,
    aux_eq_lem_15463 (aux_sym_1429 l)]
  congr 2
  push_cast
  ring

private theorem submodule_complex_mem_lem_12 (h : AuxNs628 Ω) (t : auxDef_5114 (Fin g)) :
    aux_decl_655 1 t (matrixComplexDef_110 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    complexDef_617 (aux_decl_655 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • aux_sym_1429 l) (matrixComplexDef_110 Ω))
      (aux_decl_655 1 ((4 : ℝ)⁻¹ • aux_sym_1429 l) (matrixComplexDef_110 Ω))) := by
  obtain ⟨aux_sym_5811, ne⟩ := aux_ne_zero_lem_838 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using complex_eq_lem_600 (m := 2) h even_two aux_sym_5811 fun l => by
    rw [Nat.cast_ofNat, eq_of_complex_lem_523, aux_lem_29690 h,
      aux_lem_29690 h, eq_of_complex_lem_386, pow_three',
      aux_eq_lem_8181,
      aux_eq_lem_8181]
    simp only [← eq_of_complex_lem_1045]
    rw [eq_of_complex_lem_233 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), aux_eq_lem_15405, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_17 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (aux_decl_655 1 (t - auxDef_9866 b)) (hc b)
  rw [eq_of_complex_lem_14, eq_of_complex_lem_118, sub_add_cancel, smul_smul,
    ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (ne_zero_of_complex_lem_14 _)), aux_sym_4475, sum_eq_of_complex_finset_lem_13] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - auxDef_9866 b + aux_sym_1429 (auxDef_12637 d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t +
    (4 : ℝ)⁻¹ • aux_sym_1429 ((2 : ℤ) • auxDef_12637 d + (-1 : ℤ) • auxDef_12637 b)) := by
    rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980,
      aux_eq_lem_14743]
    push_cast
    module
  rw [complexDef_20, eq_of_complex_lem_14, eq_of_complex_lem_14,
    eq_of_complex_lem_118, w, eq_of_complex_lem_523, eq_of_complex_lem_118,
    eq_of_complex_lem_118, eq_of_complex_lem_386]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • auxDef_12637 d + (-1 : ℤ) • auxDef_12637 b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aeval_of_complex_lem_2 (Q : MvPolynomial (Fin m) ℂ) (x : auxDef_5114 (Fin g)) :
    aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem aux_sym_280.AuxNs3886.complex_aeval_mem_lem_2 (s : X.AuxNs3886 ψ) (j : ℕ)
    {t : auxDef_5114 (Fin g)}
    (ht : AuxNs1177 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) :
      (fun x => aux_decl_655 1 t (matrixComplexDef_110 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.complex_eq_lem_562 ht
    have : (fun x => aux_decl_655 1 t (matrixComplexDef_110 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i,
      isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x =>
      (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_
        (submodule_complex_mem_lem_12 X.aux_sym_5808 t)
    rintro _ ⟨l, rfl⟩
    have dual : AuxNs1177 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • aux_sym_1429 l) :=
      fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [aux_eq_lem_8181, aux_eq_lem_8181, aux_eq_lem_8181,
        aux_eq_lem_11825]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • aux_sym_1429 l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [complexDef_617, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem aux_sym_280.AuxNs3886.mvpoly_complex_eq_lem_22 (s : X.AuxNs3886 ψ) (j : ℕ) {F : auxDef_5114 (Fin g) →
    ℂ} (aux_sym_5811 : AuxNs4011 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → aux_decl_655 1 ((16 * 2 ^ j) • l) F = F) :
      ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : auxDef_5114 (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_step_54887, -, hY⟩ := X.aux_lem_22708 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := aux_lem_12097 _ _ _ _ Y F ⟨h_step_54887 ▸ aux_sym_5811, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ :=
    (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold aux_sym_280.aux_decl_183
      split_ifs with d
      · rw [h_step_54887]
        refine s.complex_aeval_mem_lem_2 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, aux_eq_lem_8181, aux_eq_lem_14144]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aeval_of_complex_lem_2]; exact (congrFun e x).symm⟩

theorem aux_sym_280.AuxNs3886.aux_eq_lem_7950 (s : X.AuxNs3886 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.mvpoly_complex_eq_lem_22 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : AuxNs852 g q m C Γ} {Y' : AuxNs852 g q m' C' Γ}

private theorem eq_of_matrix_complex_lem_158 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs628 Ω)
    (β : auxDef_246 (Fin g) 2) (l) :
    aux_decl_655 1 (16 • aux_sym_1429 l) (aux_decl_655 1 (auxDef_9866 β)
      (matrixComplexDef_110 Ω)) = aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := aux_eq_lem_3381 β
  have e : 16 • aux_sym_1429 l = aux_sym_1429 ((16 : ℤ) • l) := by
    rw [aux_eq_lem_14980, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [aux_decl_655, e, complex_eq_lem_66 h_step_54887, ← aux_eq_lem_11303,
    ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← mul_assoc, ← eq_of_complex_lem_1045, ← aux_eq_lem_8181,
    show (2 : ℝ) • auxDef_9866 β = aux_sym_1429 w from hw,
      aux_eq_lem_11825]
  refine (congrArg (· * _)
    ((eq_of_complex_lem_233 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans
    aux_eq_lem_15405)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem AuxNs852.AuxNs6401.exists_of_matrix_linear_map_lem {U W : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)}
    (h : Y.AuxNs6401 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs628 Ω) (linear : ∀ a,
      matrixComplexDef_131 Ω (W a) = T *ᵥ matrixComplexDef_131 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = aux_sym_1429 l) {j : ℕ}
    (form : ∀ a b, auxDef_850 (U a) (U b) + auxDef_850 (W a) (W b) = 4 ^ j * auxDef_850
      a b) :
    ∃ G, Y.auxDef_8468 Y' (4 ^ j) (Y.aux_sym_38 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h_step_54887 even_two two_ne_zero 0)
  rw [aux_eq_lem_15779 h_step_54887] at hβ
  replace hβ : aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have aux_sym_7140 (a b) :
    auxDef_850 (r • U a) (r • U b) + auxDef_850 (r • W a)
    (r • W b) = auxDef_850 a b := by
    simp only [aux_eq_lem_8181, aux_eq_lem_14144, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : auxDef_5114 (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω)
        (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.aux_sym_2293.mvpoly_complex_eq_lem_22 j (F := fun x =>
      Y'.ψ i (r • U x) * aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω)
        (r • W x)) ?_ fun l hl => ?_
    · have aux_sym_5811 := AuxNs4011.aux_decl_100 (k := 1) Y.cover.aux_sym_5808 (W := ![Y'.cover.Ω,
        Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω)])
          (Fin.forall_fin_two.2 ⟨Y'.cover.aux_sym_5808, h_step_54887⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.aux_sym_2293.isTheta i).1,
          h_step_54887.aux_lem_17611.aux_decl_655 h_step_54887 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [complex_eq_lem_556, linear', smul_mulVec],
          fun a => by simp [complex_eq_lem_556, linear, smul_mulVec]⟩)
        fun a b => by simpa using aux_sym_7140 a b
      simpa using aux_sym_5811
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.aux_sym_2293.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (eq_of_matrix_complex_lem_158 h_step_54887 β l') (r • W x)
      rw [← p, ← p', aux_decl_655, AuxNs5210.aux_decl_655.eq_1 1 (16 • U l),
        AuxNs5210.aux_decl_655.eq_1 1 (16 • aux_sym_1429 l'), ← aux_sym_7140, map_add, map_add,
        smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, eq_of_complex_lem_1045]
      ring
  choose Q hQ value using key
  have value' (a i) :
    eval (Y.aux_sym_9165 a) (Q i) = aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω)
    (W (16 • a)) * Y'.aux_sym_9165 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U,
      mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.aux_ne_zero_lem_1044 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := complex_iff_lem_5.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := complex_iff_lem_5.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 Ω) (W (16 • b)) * c'),
      fun i => ?_⟩
    rw [show Y.aux_sym_9165 a = fun i => c * Y.aux_sym_9165 b i from funext hc,
      eval_of_mvpoly_lem_5 (hQ i),
      value', hc']
    ring

end AuxNs4304

end
