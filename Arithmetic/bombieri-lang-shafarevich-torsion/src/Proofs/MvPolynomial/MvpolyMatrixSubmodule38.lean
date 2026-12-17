import Proofs.MvPolynomial.MvpolyMatrixRingHom11
import Proofs.Submodule.SubmoduleSubgroupComplexEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq6

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : aux_sym_280 g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def complexDef_617 (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem eq_of_complex_lem_762 (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    aux_sym_79 1 ((2 : ℝ) • w) (complexDef_617 F G) = complexDef_617 (aux_sym_79 1 w F) (aux_sym_79 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, aux_eq_lem_6377, aux_eq_lem_9227]
    congr 1
    push_cast
    ring
  simp only [aux_sym_79, complexDef_617, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem eq_of_complex_lem_386 (a b : ℂ) (F G : V (Fin g) → ℂ) :
    complexDef_617 (a • F) (b • G) = (a * b ^ 3) • complexDef_617 F G := by
  funext x
  simp only [complexDef_617, Pi.smul_apply, smul_eq_mul]
  ring

private theorem of_complex_lem_596 {F : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω 1 F) :
    aux_sym_8435 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem aux_sym_8660 {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω k F) (hG : aux_sym_8435 Ω k' G) :
    aux_sym_8435 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, aux_lem_32162]
  ring

private theorem aux_ne_zero_lem_838 (h : aux_sym_4990 Ω) (p u : V (Fin g)) : aux_sym_8435 Ω 1 (complexDef_617 (aux_sym_79 1 p (aux_sym_4578 Ω)) (aux_sym_79 1 u (aux_sym_4578 Ω))) ∧
    complexDef_617 (aux_sym_79 1 p (aux_sym_4578 Ω)) (aux_sym_79 1 u (aux_sym_4578 Ω)) ≠ 0 := by
  have aux_sym_5811 (t) := of_complex_lem_596 (h.aux_sym_5811.aux_sym_79 h t)
  have ne (t) : (fun x => aux_sym_79 1 t (aux_sym_4578 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.aux_ne_zero_lem_255 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, aux_sym_79, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (aux_ne_zero_lem_866 _))
  have h₂ := aux_sym_8660 (aux_sym_5811 u) (aux_sym_5811 u)
  have h₃ := aux_sym_8660 h₂ (aux_sym_5811 u)
  have e : complexDef_617 (aux_sym_79 1 p (aux_sym_4578 Ω)) (aux_sym_79 1 u (aux_sym_4578 Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (aux_sym_79 1 p (aux_sym_4578 Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (aux_sym_79 1 u (aux_sym_4578 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using aux_sym_8660 (aux_sym_5811 p) h₃,
    (aux_sym_5811 p).aux_ne_zero_lem_26 h h₃ (ne p) (h₂.aux_ne_zero_lem_26 h (aux_sym_5811 u) ((aux_sym_5811 u).aux_ne_zero_lem_26 h (aux_sym_5811 u) (ne u) (ne u)) (ne u))⟩

private theorem aux_lem_15609 (h : aux_sym_4990 Ω) (l) (p : V (Fin g)) : aux_sym_79 1 (aux_sym_5846 l) (aux_sym_79 1 p (aux_sym_4578 Ω)) =
    (ex (2 * sym p (aux_sym_5846 l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • aux_sym_79 1 p (aux_sym_4578 Ω) := by
  have e := eq_of_complex_lem_1000 1 p (aux_sym_5846 l) (aux_sym_4578 Ω)
  rw [h.complex_eq_lem_402, aux_eq_lem_401, ← aux_lem_5761] at e
  rw [mul_smul, e, eq_of_complex_lem_1000, add_comm p, smul_smul, ← aux_lem_32162, aux_eq_lem_2536 (aux_sym_5846 l)]
  congr 2
  push_cast
  ring

private theorem submodule_complex_mem_lem_14 (h : aux_sym_4990 Ω) (t : V (Fin g)) : aux_sym_79 1 t (aux_sym_4578 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    complexDef_617 (aux_sym_79 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • aux_sym_5846 l) (aux_sym_4578 Ω)) (aux_sym_79 1 ((4 : ℝ)⁻¹ • aux_sym_5846 l) (aux_sym_4578 Ω))) := by
  obtain ⟨aux_sym_5811, ne⟩ := aux_ne_zero_lem_838 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using aux_sym_5281 (m := 2) h even_two aux_sym_5811 fun l => by
    rw [Nat.cast_ofNat, eq_of_complex_lem_762, aux_lem_15609 h, aux_lem_15609 h, eq_of_complex_lem_386, pow_three', aux_eq_lem_6377,
      aux_eq_lem_6377]
    simp only [← aux_lem_32162]
    rw [eq_of_complex_lem_13 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), aux_eq_lem_5043, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_9 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (aux_sym_79 1 (t - aux_sym_283 b)) (hc b)
  rw [aux_eq_lem_401, eq_of_complex_lem_1000, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (aux_ne_zero_lem_866 _)), P, aux_lem_25693] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - aux_sym_283 b + aux_sym_5846 (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • aux_sym_5846 ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [aux_lem_8507, aux_eq_lem_10001, aux_eq_lem_10001, aux_sym_10726]
    push_cast
    module
  rw [S, aux_eq_lem_401, aux_eq_lem_401, eq_of_complex_lem_1000, w, eq_of_complex_lem_762, eq_of_complex_lem_1000, eq_of_complex_lem_1000, eq_of_complex_lem_386]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aeval_of_complex_lem_2 (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem aux_sym_280.AuxNs3886.aux_mem_lem_2491 (s : X.AuxNs3886 ψ) (j : ℕ) {t : V (Fin g)}
    (ht : AuxNs1177 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => aux_sym_79 1 t (aux_sym_4578 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.complex_eq_lem_380 ht
    have : (fun x => aux_sym_79 1 t (aux_sym_4578 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (submodule_complex_mem_lem_14 X.aux_sym_5808 t)
    rintro _ ⟨l, rfl⟩
    have dual : AuxNs1177 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • aux_sym_5846 l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [aux_eq_lem_6377, aux_eq_lem_6377, aux_eq_lem_6377, aux_eq_lem_5543]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • aux_sym_5846 l) (by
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

theorem aux_sym_280.AuxNs3886.mvpoly_complex_eq_lem_22 (s : X.AuxNs3886 ψ) (j : ℕ) {F : V (Fin g) → ℂ} (aux_sym_5811 : aux_sym_8435 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → aux_sym_79 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_step_54887, -, hY⟩ := X.aux_lem_22708 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := aux_lem_12097 _ _ _ _ Y F ⟨h_step_54887 ▸ aux_sym_5811, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold aux_sym_280.aux_decl_183
      split_ifs with d
      · rw [h_step_54887]
        refine s.aux_mem_lem_2491 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, aux_eq_lem_6377, aux_eq_lem_9227]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aeval_of_complex_lem_2]; exact (congrFun e x).symm⟩

theorem aux_sym_280.AuxNs3886.aux_eq_lem_7950 (s : X.AuxNs3886 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.mvpoly_complex_eq_lem_22 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end AuxNs4304
