import Proofs.Matrix.MatrixFinrankSubmoduleExists2
import Proofs.Matrix.MatrixRingHomFinsetEq2
import Proofs.NumberField.NumberFieldMvpolyMatrixLe23

open aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset Matrix aux_sym_5167.aux_sym_6953 MvPolynomial AuxNs2315

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : auxDef_246 (Fin g) M → R}

theorem iff_of_ring_hom_lem_14 {φ : R →+* S} (h : Function.Injective φ) :
    AuxNs2564 (φ ζ) (φ ∘ y) ↔ AuxNs2564 ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by
    simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← eq_of_ring_hom_lem_197 h (auxDef_1722 ζ), ← eq_of_ring_hom_lem_197 h fun o : Option _ => o.elim _ (auxDef_1722 ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [eq_of_ring_hom_lem_342])
  cases o <;> simp [eq_of_ring_hom_lem_342]

theorem AuxNs2564.aux_lem_19334 (h : AuxNs2564 ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem aux_iff_lem_1581 (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : auxDef_246 (Fin g) M)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_decl_141 (M / 2) (auxDef_12637 b) ((M / 4) • l) ↔
      AuxNs56 2 (auxDef_9866 b) (aux_decl_185 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [aux_decl_141, AuxNs56, aux_decl_185, auxDef_9866, aux_sym_1429, auxDef_12637,
    Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key,
      forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem aux_iff_lem_1348 (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : auxDef_246 (Fin g) M → Prop) :
    (∀ a : auxDef_246 (Fin g) 4, ∃ b, aux_decl_141 (M / 2) (auxDef_12637 b) ((M / 4) • auxDef_12637 a) ∧
      p b) ↔ ∃ χ, AuxNs1392 χ ∧ ∀ c, p (χ c) := by
  simp only [aux_iff_lem_1581 hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (aux_iff_lem_286.2 ⟨_, rfl⟩)).elim fun c hc =>
    ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : auxDef_246 (Fin g) 2 => h (fun i => (c.1 i).castLE (by
    norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (AuxNs56.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) :
    ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ *
    (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem aeval_eq_zero_of_mvpoly_complex_lem_2 (hM : M ≠ 0) {G : MvPolynomial (aux_sym_10374 g M) ℂ}
    (h : ∀ q ∈ complexDef_553 g M, eval q G = 0) : aeval (finsetSumDef_41 M (complexExpDef_7 (2 / M ^ 2))) G = 0 := by
  have one : AuxNs628 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := eq_of_matrix_complex_lem_190 hM one.1
  refine AuxNs6518.aux_eq_zero_lem_13 (H := {ξ | AuxNs628 (aux_decl_145 M ξ)}) (fun η hη =>
    ?_) complex_lem_76
    ⟨ξ, show AuxNs628 (aux_decl_145 M ξ) from hξ.symm ▸ one⟩ fun η hη t => of_complex_lem_55 hη (by
      simp)
  convert AuxNs6518.aeval (aux_lem_13748 hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem aux_eq_lem_4191 (b : auxDef_246 (Fin g) M) :
    complexDef_561 b = complexExpDef_7 (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [complexDef_561, complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [complexDef_592, auxDef_9866]
  push_cast
  ring

private theorem aux_lem_25065 (hM : M ≠ 0) :
    IsPrimitiveRoot (complexExpDef_7 (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [complexExpDef_7]
  push_cast
  ring_nf

private theorem eval_sum_iff_of_complex_lem (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D →
    auxDef_246 (Fin g) M) → ℂ) :
    (∀ q ∈ complexDef_553 g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ auxDef_1722 (t := auxDef_11517 g M ^ 3 * D) (complexExpDef_7 (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have sq : complexExpDef_7 (1 / M ^ 2) ^ 2 = complexExpDef_7 (2 / M ^ 2) := by
    rw [sq, ← eq_of_complex_lem_1045, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ auxDef_1722 (t := auxDef_11517 g M ^ 3 * D) (complexExpDef_7 (1 / M ^ 2)) d = MvPowerSeries.coeff
        n
        (aeval (finsetSumDef_41 M (complexExpDef_7 (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j,
          X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X,
      MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul,
        coeff_prod_eq_lem_10 _ hM (aux_lem_25065 hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (aux_lem_25951 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j =>
        congrArg _ (hd i j)⟩))
        fun _ _ => rfl, aeval_eq_zero_of_mvpoly_complex_lem_2 hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, aux_eq_zero_lem_1749 _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n
      fun _ _ => rfl, h]

theorem complex_iff_of_ring_hom_lem_4 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = complexExpDef_7 (1 / M ^ 2)) : AuxNs2564 ζ y ↔ ∃ Ω, AuxNs628 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      aux_sym_1156 M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have prim := aux_lem_25065 hM
  have ne (b : auxDef_246 (Fin g) M) : complexDef_561 b ≠ 0 := ne_zero_of_complex_lem_14 _
  have cone : (∃ Ω, AuxNs628 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ aux_sym_1156 M Ω = κ • (e ∘ y)) ↔
      (fun b => complexDef_561 b * e (y b)) ∈ complexDef_553 g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, aux_sym_6518, k⟩ => ⟨κ⁻¹, inv_ne_zero aux_sym_6518,
      funext fun b => ?_⟩,
      fun ⟨κ, aux_sym_6518, k⟩ => ⟨κ⁻¹, inv_ne_zero aux_sym_6518, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, aux_eq_lem_6215 h.1,
        show matrixComplexDef_110 Ω (auxDef_9866 b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ aux_sym_6518]
    · rw [aux_sym_1156, ← aux_eq_lem_6215 h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ aux_sym_6518]
  rw [cone, aux_lem_25178 g M hL h₄, ← iff_of_ring_hom_lem_14 he, hζ, AuxNs2564, aux_iff_lem_1348 hM h₄,
    submodule_option_iff_lem,
    submodule_iff_lem_9, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := AuxNs401.complex_sum_lem_15 _ G hG
    simpa [dotProduct, aux_eq_lem_4191] using h c ((eval_sum_iff_of_complex_lem hL h₄ c).1 rel)
  · simpa [dotProduct, aux_eq_lem_4191] using h _ (IsHomogeneous.sum _ _ _ fun μ _ =>
      IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((eval_sum_iff_of_complex_lem hL h₄ c).2 hc)

end AuxNs4304.AuxNs2639
