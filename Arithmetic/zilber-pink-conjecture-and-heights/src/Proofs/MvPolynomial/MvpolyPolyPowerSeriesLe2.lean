import Proofs.MvPolynomial.MvpolyMatrixFinrank22
import Proofs.NumberField.NumberFieldDerivationMvpoly65
import Proofs.General.AuxLeLemmas202
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix Finset aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 aux_sym_6671.aux_sym_5162.aux_sym_5200

theorem aux_lem_33133 {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (aux_sym_9569 h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem aux_sym_363 {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using aux_lem_33133 h (a := m) (b := 0) e
theorem Q.aux_sym_249 {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : aux_sym_7169 (X ^ c) z :=
  aux_lem_27985 u (by have := aux_lem_33133 h e; push_cast at this; linarith)
theorem Q.aux_decl_157 {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : aux_sym_7169 (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  aux_lem_27985 u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem aux_lem_24355 {R : ℕ} {z : ℂ} (h : aux_sym_1701 R z) : aux_sym_7169 (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine of_poly_complex_lem_25 ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem aux_sym_4 {R : ℕ} (b : aux_sym_6058 R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(aux_le_lem_562 b).1, (aux_le_lem_562 b).2.1, (aux_le_lem_562 b).2.2.trans (aux_sym_4729.N.aux_sym_7269 R)⟩
theorem aux_le_lem_3125 (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((aux_sym_3228 _).trans (aux_sym_4729.N.aux_sym_7269 _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem aux_mono_lem_137 (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (aux_le_lem_3125 k R)
theorem aux_sym_816 : aux_sym_3376 := fun σ τ _ _ R x z X b c h hx aux_sym_638 i => by
  obtain ⟨P, aux_sym_6886, e, t, n⟩ := aux_sym_638 (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_sym_4 b
  have := aux_sym_1134 b
  have F := aux_lem_33139 (aux_sym_363 h (le_refl (2 ^ R ^ 3)))
  have U := aux_lem_26690 (σ := Unit) (k := R + 1) F (aux_sym_1410 b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = aux_sym_4729.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) aux_sym_6886.1 (aux_sym_1410 b le_rfl (by
    simpa [AuxNs165.ι] using c)) (fun μ => aux_lem_17567 F 0 (.aux_decl_157 h (aux_lem_27985 (aux_lem_24355 (aux_sym_6886.2 μ)) (aux_sym_363 h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (aux_lem_17567 F 0 (.aux_decl_157 (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (aux_lem_17567 F _ F.aux_sym_62)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := aux_sym_373 b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine aux_lem_27985 (aux_sym_196 (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P aux_sym_6886.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (aux_sym_7169 _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).aux_sym_249 h le_rfl))
    ((ev _).trans e)) (aux_lem_33133 h ?_)
  omega
theorem aux_sym_5827 (aux_sym_8060 : auxDef_2992) : ringHomComplexCoeffDef := fun D C s K N g R fd b c aux_sym_10448 d J ⟨n, υ, _, aux_sym_874, _, _, aux_sym_2110, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_sym_4 b
  have := aux_sym_1134 b
  have n1 := aux_sym_373 b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨aux_mono_lem_137 R (by omega), aux_mono_lem_137 R (by omega), (aux_le_lem_3125 5 R).trans (aux_mono_lem_137 R (by omega))⟩
  refine (aux_sym_1839 (J := J) (aux_lem_33139 (aux_sym_363 h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => aux_lem_33209) ⟨by have := aux_sym_10448.1; omega, fun i a b =>
    s.hH.2.1 ▸ (aux_sym_10448.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (aux_sym_1410 b (aux_sym_10448.1.trans R.le_succ) (aux_sym_10448.1.trans R.le_succ)))
    (aux_sym_1410 b (by omega) (by omega)) (aux_sym_1410 b le_rfl (by have := aux_sym_874.1; rw [Fintype.card_fin] at this; omega)) aux_sym_10448.1 (by omega) (fun _ => id) pr f
    (fun i => .aux_decl_157 h (aux_sym_816 _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (aux_sym_7169 X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (aux_sym_8060 D C s K N g R fd b c aux_sym_10448 n υ aux_sym_874 aux_sym_2110 x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .aux_decl_157 (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).aux_sym_249 h (by omega)
theorem aux_lem_30738 (s : AuxStruct242) (d R : ℕ) (b : aux_sym_6058 R) (aux_sym_10448 : aux_sym_270 s.s.L R) (X : ℝ) (W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → aux_sym_7169 X ((W i).coeff ν)) : (∀ i j, aux_sym_7169 (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, aux_sym_7169 (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_sym_4 b
  have := aux_sym_1134 b
  have n1 := aux_sym_373 (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (aux_lem_33139 (aux_sym_363 h (le_refl R))) (fun _ _ => aux_lem_33209) ⟨aux_sym_10448.1, s.hH.2.1 ▸ aux_sym_10448.2⟩ (by omega) fun i ν l =>
    .aux_decl_157 (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).aux_sym_249 h (by omega)) fun k i j => (k i j).aux_sym_249 h (by omega)

end aux_sym_4729.AuxNs5718
