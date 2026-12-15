import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.N

def mvpoly_poly_tot_deg_ne_zero_lem (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem matrix_linear_eq_lem_192 (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class ArtinGaloisNs2390 (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem mono_le_lem_72 (k R : ℕ) : mvpoly_poly_tot_deg_ne_zero_lem F (k + 1) R = F (mvpoly_poly_tot_deg_ne_zero_lem F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem inj_eq_lem_186 (j i R : ℕ) : mvpoly_poly_tot_deg_ne_zero_lem F (i + j) R = mvpoly_poly_tot_deg_ne_zero_lem F j (mvpoly_poly_tot_deg_ne_zero_lem F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem mono_eq_lem_126 (k : ℕ) (h : R ≤ R') : mvpoly_poly_tot_deg_ne_zero_lem F k R ≤ mvpoly_poly_tot_deg_ne_zero_lem F k R' := γ.mono.iterate k h
theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ mvpoly_poly_tot_deg_ne_zero_lem F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class MatrixLinearNs1858 (α : Type) where coreArithmeticDef_2634 : α → ℝ
instance : MatrixLinearNs1858 ℕ := ⟨(↑)⟩
instance : MatrixLinearNs1858 ℝ := ⟨abs⟩
instance : MatrixLinearNs1858 ℤ := ⟨fun z => z.natAbs⟩
instance : MatrixLinearNs1858 ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [MatrixLinearNs1858 α] {c : α} {P Q : α → Prop}
class MatrixLinearNs1586 (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : MatrixLinearNs1858.coreArithmeticDef_2634 c ≤ G R
class MatrixLinearNs2678 (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : MatrixLinearNs1858.coreArithmeticDef_2634 c ≤ mvpoly_poly_tot_deg_ne_zero_lem F k R
class MatrixLinearNs1520 (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class ArtinGaloisNs636 (b : Bool) : Prop where eq : b = true
instance : ArtinGaloisNs636 (no_index true) := ⟨rfl⟩
class ArtinGaloisNs846 (R c : ℕ) : Prop where le : c ≤ R
inductive CombinatoricsGraphNs264 (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : MatrixLinearNs1586 G R c] (h : P c) : CombinatoricsGraphNs264 G R P
instance : MatrixLinearNs1520 j (no_index (i + j)) i := ⟨rfl⟩
instance [h : ArtinGaloisNs846 b a] : ArtinGaloisNs846 (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : ArtinGaloisNs846 b a] : ArtinGaloisNs846 (b + R) a := ⟨h.le.trans le_self_add⟩
instance : ArtinGaloisNs846 a a := ⟨le_rfl⟩
theorem MatrixLinearNs2678.polynomial_rings_eq_of_mvpoly_poly_lem_4 (h : MatrixLinearNs2678 F k R a) : a ≤ mvpoly_poly_tot_deg_ne_zero_lem F k R := Nat.cast_le.1 h.le
theorem MatrixLinearNs2678.convexMeasureDef_16 (h : a ≤ mvpoly_poly_tot_deg_ne_zero_lem F k R) : MatrixLinearNs2678 F k R a := ⟨Nat.cast_le.2 h⟩
theorem MatrixLinearNs2678.up (h : MatrixLinearNs1858.coreArithmeticDef_2634 c ≤ ((mvpoly_poly_tot_deg_ne_zero_lem F k R : ℝ) + 3) ^ (mvpoly_poly_tot_deg_ne_zero_lem F k R + 3)) : MatrixLinearNs2678 F (k + 1) R c := ⟨h.trans (by
  rw [mono_le_lem_72]; exact_mod_cast (matrix_linear_eq_lem_192 _).trans (γ.le _))⟩
theorem MatrixLinearNs2678.val_sum_le_lem_4 (h : MatrixLinearNs1858.coreArithmeticDef_2634 c ≤ ((mvpoly_poly_tot_deg_ne_zero_lem F k R : ℝ) + 3) ^ 2) : MatrixLinearNs2678 F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(mvpoly_poly_tot_deg_ne_zero_lem F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [ArtinGaloisNs636 (Nat.ble k k)] [h : MatrixLinearNs2678 F k R c] : MatrixLinearNs1586 (mvpoly_poly_tot_deg_ne_zero_lem F k) R c := ⟨h.le⟩
instance (priority := 9) MatrixLinearNs2678.polyPrimeDef_4 [h : MatrixLinearNs1586 id R' c] [h' : MatrixLinearNs2678 F k R R'] : MatrixLinearNs2678 F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) MatrixLinearNs2678.coreArithmeticDef_56 [h : MatrixLinearNs1586 (mvpoly_poly_tot_deg_ne_zero_lem F j) R' c] [e : MatrixLinearNs1520 j k i] [h' : MatrixLinearNs2678 F i R R'] : MatrixLinearNs2678 F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, inj_eq_lem_186]; exact mono_eq_lem_126 j h'.polynomial_rings_eq_of_mvpoly_poly_lem_4))⟩
instance (priority := 11) MatrixLinearNs2678.polynomial_rings_eq_lem_6110 [h : MatrixLinearNs1586 F R' c] [h' : MatrixLinearNs2678 F k R R'] : MatrixLinearNs2678 F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [mono_le_lem_72]; exact γ.mono h'.polynomial_rings_eq_of_mvpoly_poly_lem_4))⟩
instance (priority := 20) [h : ArtinGaloisNs846 R a] : MatrixLinearNs2678 F k R a := .convexMeasureDef_16 (h.le.trans (matrix_linear_le_lem_576 k R))
instance (priority := high) [e : ArtinGaloisNs636 (Nat.ble a 4000000000)] : MatrixLinearNs2678 F (k + 1) R a := .convexMeasureDef_16 (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (mvpoly_poly_tot_deg_ne_zero_lem F k R + 5) := by gcongr; omega
  rw [mono_le_lem_72]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : MatrixLinearNs2678 F k R x] [h' : MatrixLinearNs2678 F k R y] [u : MatrixLinearNs2678 F k R a] [v : MatrixLinearNs2678 F k R b]
instance MatrixLinearNs2678.add : MatrixLinearNs2678 F (k + 1) R (x + y) := .val_sum_le_lem_4 ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(mvpoly_poly_tot_deg_ne_zero_lem F k R).cast_nonneg (α := ℝ)]))
instance MatrixLinearNs2678.mul : MatrixLinearNs2678 F (k + 1) R (x * y) := .val_sum_le_lem_4 ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance MatrixLinearNs2678.pow : MatrixLinearNs2678 F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(mvpoly_poly_tot_deg_ne_zero_lem F k R).cast_nonneg (α := ℝ)]) (u.polynomial_rings_eq_of_mvpoly_poly_lem_4.trans le_self_add))))
instance MatrixLinearNs2678.matrix_det_eq_lem_2 : MatrixLinearNs2678 F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem MatrixLinearNs2678.prodDef_68 (u : MatrixLinearNs2678 F k R (a : ℝ)) : MatrixLinearNs2678 F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : MatrixLinearNs2678 F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : MatrixLinearNs2678 F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : MatrixLinearNs2678 F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : MatrixLinearNs2678 F k R (max x y) := max_rec' (MatrixLinearNs2678 F k R) h h'
instance : MatrixLinearNs2678 F k R ⌈x⌉₊ := .convexMeasureDef_16 (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : MatrixLinearNs2678 F k R ⌊x⌋₊ := .convexMeasureDef_16 ((Nat.floor_le_ceil x).trans (MatrixLinearNs2678.polynomial_rings_eq_of_mvpoly_poly_lem_4 inferInstance))
instance : MatrixLinearNs2678 F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(mvpoly_poly_tot_deg_ne_zero_lem F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : MatrixLinearNs2678 F (k + 1) R (a + b) := .prodDef_68 (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : MatrixLinearNs2678 F (k + 1) R (a * b) := .prodDef_68 (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : MatrixLinearNs2678 F (k + 1) R (a ^ b) := .prodDef_68 (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : MatrixLinearNs2678 F (k + 1) R a.succ := .val_sum_le_lem_4 ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(mvpoly_poly_tot_deg_ne_zero_lem F k R).cast_nonneg (α := ℝ)]))
instance : MatrixLinearNs2678 F (k + 1) R a.factorial := .convexMeasureDef_16 (a.factorial_le_pow.trans (MatrixLinearNs2678.polynomial_rings_eq_of_mvpoly_poly_lem_4 inferInstance))
instance : MatrixLinearNs2678 F (k + 1) R (a.choose b) := .convexMeasureDef_16 ((Nat.choose_le_pow a b).trans (MatrixLinearNs2678.polynomial_rings_eq_of_mvpoly_poly_lem_4 inferInstance))
instance : MatrixLinearNs2678 F k R (max a b) := max_rec' (MatrixLinearNs2678 F k R) u v
omit v
instance : MatrixLinearNs2678 F k R (a - b) := .convexMeasureDef_16 ((Nat.sub_le a b).trans u.polynomial_rings_eq_of_mvpoly_poly_lem_4)
instance : MatrixLinearNs2678 F k R (a / b) := .convexMeasureDef_16 ((Nat.div_le_self a b).trans u.polynomial_rings_eq_of_mvpoly_poly_lem_4)
end
instance [a.AtLeastTwo] [u : MatrixLinearNs2678 F k R (OfNat.ofNat a : ℕ)] : MatrixLinearNs2678 F k R (no_index (OfNat.ofNat a : ℝ)) := MatrixLinearNs2678.matrix_det_eq_lem_2 (u := u)
instance : MatrixLinearNs2678 F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : MatrixLinearNs2678 F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : MatrixLinearNs2678 F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : MatrixLinearNs2678 F (k + 1) R 4).polynomial_rings_eq_of_mvpoly_poly_lem_4))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : MatrixLinearNs2678 F k R x] [MatrixLinearNs2678 F k R y⁻¹] : MatrixLinearNs2678 F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : MatrixLinearNs2678 F k R x] : MatrixLinearNs2678 F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [MatrixLinearNs2678 F k R x⁻¹] [MatrixLinearNs2678 F k R y⁻¹] : MatrixLinearNs2678 F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [MatrixLinearNs2678 F k R x⁻¹] [MatrixLinearNs2678 F k R y] : MatrixLinearNs2678 F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [MatrixLinearNs2678 F k R x⁻¹] [MatrixLinearNs2678 F k R a] : MatrixLinearNs2678 F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : MatrixLinearNs2678 F k R x⁻¹] [h' : MatrixLinearNs2678 F k R y⁻¹] : MatrixLinearNs2678 F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => MatrixLinearNs2678 F k R x⁻¹) h h'
instance [h : MatrixLinearNs2678 F k R x] [h' : MatrixLinearNs2678 F k R y] : MatrixLinearNs2678 F k R (min x y) := min_rec' (MatrixLinearNs2678 F k R) h h'
instance [MatrixLinearNs2678 F k R x] : MatrixLinearNs2678 F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem MatrixLinearNs2678.norm_abs_le_of_card_lem [h : MatrixLinearNs2678 F k R y] (l : |x| ≤ y) : MatrixLinearNs2678 F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem MatrixLinearNs2678.combinatorics_graph_le_lem_8 [h : MatrixLinearNs2678 F k R b] (l : a ≤ b) : MatrixLinearNs2678 F k R a := .convexMeasureDef_16 (l.trans h.polynomial_rings_eq_of_mvpoly_poly_lem_4)
theorem MatrixLinearNs2678.core_arithmetic_eq_lem_90 (l : 1 ≤ x) : MatrixLinearNs2678 F (k + 1) R x⁻¹ := .norm_abs_le_of_card_lem (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance MatrixLinearNs2678.val_fld_2792 : MatrixLinearNs2678 F (k + 1) R (a : ℝ)⁻¹ := .norm_abs_le_of_card_lem (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : MatrixLinearNs2678 F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := MatrixLinearNs2678.val_fld_2792
instance : MatrixLinearNs2678 F (k + 1) R (1 : ℝ)⁻¹ := .core_arithmetic_eq_lem_90 le_rfl
instance : MatrixLinearNs2678 F (k + 1) R Real.pi⁻¹ := .core_arithmetic_eq_lem_90 (one_le_two.trans Real.two_le_pi)
instance [MatrixLinearNs2678 F k R x] : MatrixLinearNs2678 F (k + 1) R √x := .norm_abs_le_of_card_lem (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [MatrixLinearNs2678 F k R a] : MatrixLinearNs2678 F k R (Real.log a) := .norm_abs_le_of_card_lem (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : MatrixLinearNs2678 F k R z] : MatrixLinearNs2678 F k R z.natAbs := ⟨h.le⟩
instance [h : MatrixLinearNs2678 F k R z] : MatrixLinearNs2678 F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : MatrixLinearNs2678 F k R a] : MatrixLinearNs2678 F k R (a : ℤ) := ⟨h.le⟩
instance [h : MatrixLinearNs2678 F k R q] : MatrixLinearNs2678 F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : MatrixLinearNs2678 F k R q] : MatrixLinearNs2678 F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [MatrixLinearNs2678 F (k + 1) R q] : MatrixLinearNs2678 F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [MatrixLinearNs2678 F k R a] (t : Fin a) : MatrixLinearNs2678 F k R t.1 := .combinatorics_graph_le_lem_8 t.2.le
instance [h : MatrixLinearNs2678 F k R a] : MatrixLinearNs2678 F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : ArtinGaloisNs2390 F] [h : MatrixLinearNs2678 F k R a] [e : ArtinGaloisNs636 (Nat.ble b 6)] : MatrixLinearNs2678 F (k + 1) R (ack b a) := .convexMeasureDef_16 (by
  rw [mono_le_lem_72]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.polynomial_rings_eq_of_mvpoly_poly_lem_4).trans (s.le _))
instance (priority := 15) [h : MatrixLinearNs2678 F k R a] : MatrixLinearNs2678 F (k + 1) R (no_index (F a)) := .convexMeasureDef_16 (by rw [mono_le_lem_72]; exact γ.mono h.polynomial_rings_eq_of_mvpoly_poly_lem_4)
theorem MatrixLinearNs2678.abs_eq_lem_14 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, MatrixLinearNs2678 F k R (f t)) : MatrixLinearNs2678 F k R (s.sup f) :=
  .convexMeasureDef_16 (Finset.sup_le fun t m => (h t m).polynomial_rings_eq_of_mvpoly_poly_lem_4)
theorem MatrixLinearNs2678.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [MatrixLinearNs2678 F k R s.card] (h : ∀ t ∈ s, MatrixLinearNs2678 F k R (f t)) : MatrixLinearNs2678 F (k + 1) R (∑ t ∈ s, f t) :=
  have := MatrixLinearNs2678.abs_eq_lem_14 s h; .combinatorics_graph_le_lem_8 (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem MatrixLinearNs2678.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) {f : ι → ℕ} [MatrixLinearNs2678 F k R s.card] (h : ∀ t ∈ s, MatrixLinearNs2678 F k R (f t)) : MatrixLinearNs2678 F (k + 1) R (∏ t ∈ s, f t) :=
  have := MatrixLinearNs2678.abs_eq_lem_14 s h; .combinatorics_graph_le_lem_8 (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem MatrixLinearNs2678.val_iff_lem_8 (h : MatrixLinearNs2678 F k R c) : MatrixLinearNs1586 (mvpoly_poly_tot_deg_ne_zero_lem F k) R c := ⟨h.le⟩
theorem polynomial_rings_le_lem_384 (a : ℕ) [h : MatrixLinearNs2678 F k R a] : a ≤ F^[k] R := h.polynomial_rings_eq_of_mvpoly_poly_lem_4
theorem abs_le_lem_526 (x : ℝ) [h : MatrixLinearNs2678 F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, matrix_linear_mem_of_mvpoly_poly_lem_134⟩
instance : ArtinGaloisNs2390 (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (mvpoly_poly_tot_deg_ne_zero_lem F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (matrix_linear_le_lem_576 k _)⟩
end
omit γ
theorem witt_subspace_le_of_fin_place_lem_78 (h : a ≤ G R) : MatrixLinearNs1586 G R a := ⟨Nat.cast_le.2 h⟩
theorem combinatorics_graph_eq_lem_156 (h : a ≤ R) : MatrixLinearNs1586 id R a := witt_subspace_le_of_fin_place_lem_78 h
theorem CombinatoricsGraphNs264.elim {q : Prop} (h : CombinatoricsGraphNs264 G R P) (f : ∀ c, P c → ∀ [MatrixLinearNs1586 G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem CombinatoricsGraphNs264.iff {P : ℕ → Prop} : CombinatoricsGraphNs264 G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (MatrixLinearNs1586.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := witt_subspace_le_of_fin_place_lem_78 l; ⟨c, h⟩⟩
theorem CombinatoricsGraphNs264.ex (h : CombinatoricsGraphNs264 G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def PolynomialRingsNs402 (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : MatrixLinearNs1586 G R (PolynomialRingsNs402 G R) := ⟨le_rfl⟩
theorem CombinatoricsGraphNs264.core_arithmetic_eq_lem_240 {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [MatrixLinearNs1586 G' R' c], Q c) (h : CombinatoricsGraphNs264 G' R' P) [u : MatrixLinearNs1586 G R (PolynomialRingsNs402 G' R')] : CombinatoricsGraphNs264 G R Q :=
  h.elim fun c h => have q := f c h; have : MatrixLinearNs1586 G R c := ⟨(MatrixLinearNs1586.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive AbsVariant10 (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : MatrixLinearNs1586 G R c⁻¹] (h : P c) : AbsVariant10 G R P
theorem CombinatoricsGraphNs264.complex_analytic_eq_lem_4 {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, CombinatoricsGraphNs264 G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, MatrixLinearNs1586 G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, MatrixLinearNs1586 G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def PolynomialRingsNs1928 (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, mvpoly_poly_tot_deg_ne_zero_lem F k R ≤ c → P c
theorem PolynomialRingsNs1928.core_arithmetic_eq_lem_264 {P Q : ℕ → Prop} (h : PolynomialRingsNs1928 F k R P) (h' : PolynomialRingsNs1928 F k R Q) : PolynomialRingsNs1928 F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem PolynomialRingsNs1928.mono {P Q : ℕ → Prop} (h : PolynomialRingsNs1928 F k R P) (f : ∀ c, P c → Q c) : PolynomialRingsNs1928 F k R Q := fun c l => f c (h c l)
theorem PolynomialRingsNs1928.exists {P : ℕ → Prop} (h : PolynomialRingsNs1928 F k R P) : CombinatoricsGraphNs264 (mvpoly_poly_tot_deg_ne_zero_lem F k) R P := CombinatoricsGraphNs264.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem polynomial_rings_eventually_lem_32 (a : ℕ) [u : MatrixLinearNs2678 F k R a] : PolynomialRingsNs1928 F k R (a ≤ ·) := fun _ => u.polynomial_rings_eq_of_mvpoly_poly_lem_4.trans
theorem deriv_norm_eventually_lem {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [MatrixLinearNs1586 id n e], PolynomialRingsNs1928 F k R (P e)) : CombinatoricsGraphNs264 (mvpoly_poly_tot_deg_ne_zero_lem F k) R fun c => ∀ e ≤ n, P e c :=
  CombinatoricsGraphNs264.iff.2 ⟨_, le_rfl, fun e l => have := combinatorics_graph_eq_lem_156 l; h e _ le_rfl⟩
def CoreArithmeticNs226 (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := PolynomialRingsNs1928 F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem CoreArithmeticNs226.convexMeasureDef_16 (c : ℕ) [u : MatrixLinearNs2678 F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : CoreArithmeticNs226 F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.polynomial_rings_eq_of_mvpoly_poly_lem_4.trans l))
instance : MatrixLinearNs2678 F k R (mvpoly_poly_tot_deg_ne_zero_lem F k R) := .convexMeasureDef_16 le_rfl
theorem CoreArithmeticNs226.polynomial_rings_eq_lem_6 : CoreArithmeticNs226 F (k + 1) R fun x => x := .convexMeasureDef_16 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem CoreArithmeticNs226.const (a : ℝ) [MatrixLinearNs2678 F k R a] : CoreArithmeticNs226 F k R fun _ => a := .convexMeasureDef_16 ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem CoreArithmeticNs226.add (hf : CoreArithmeticNs226 F k R f) (hg : CoreArithmeticNs226 F k R g) : CoreArithmeticNs226 F (k + 1) R fun x => f x + g x := .convexMeasureDef_16 (mvpoly_poly_tot_deg_ne_zero_lem F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem CoreArithmeticNs226.mul (hf : CoreArithmeticNs226 F k R f) (hg : CoreArithmeticNs226 F k R g) : CoreArithmeticNs226 F (k + 1) R fun x => f x * g x := .convexMeasureDef_16 (mvpoly_poly_tot_deg_ne_zero_lem F k R + mvpoly_poly_tot_deg_ne_zero_lem F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem CoreArithmeticNs226.pow {n : ℕ} [MatrixLinearNs2678 F k R n] (hf : CoreArithmeticNs226 F k R f) : CoreArithmeticNs226 F (k + 1) R fun x => f x ^ n := .convexMeasureDef_16 (mvpoly_poly_tot_deg_ne_zero_lem F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def PolynomialRingsNs1260 (t : ℕ) (f : ℕ → ℕ) : Prop := CombinatoricsGraphNs264 id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem PolynomialRingsNs1260.convexMeasureDef_16 (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : PolynomialRingsNs1260 t f := CombinatoricsGraphNs264.iff.2 ⟨t, le_rfl, h⟩
theorem PolynomialRingsNs1260.le (h : PolynomialRingsNs1260 t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := CombinatoricsGraphNs264.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem PolynomialRingsNs1260.const (n : ℕ) : PolynomialRingsNs1260 n fun _ => n := .convexMeasureDef_16 fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem PolynomialRingsNs1260.polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 1 fun X => X := .convexMeasureDef_16 fun _ _ => (pow_one _).ge
theorem PolynomialRingsNs1260.mul (h : PolynomialRingsNs1260 s f) (h' : PolynomialRingsNs1260 t g) : PolynomialRingsNs1260 (s + t) fun X => f X * g X :=
  .convexMeasureDef_16 fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem PolynomialRingsNs1260.add (h : PolynomialRingsNs1260 s f) (h' : PolynomialRingsNs1260 t g) : PolynomialRingsNs1260 (s + t + 1) fun X => f X + g X := .convexMeasureDef_16 fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem PolynomialRingsNs1260.pow (h : PolynomialRingsNs1260 s f) (n : ℕ) : PolynomialRingsNs1260 (s * n) fun X => f X ^ n := .convexMeasureDef_16 fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem PolynomialRingsNs1260.mono (h : PolynomialRingsNs1260 s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : PolynomialRingsNs1260 s g := .convexMeasureDef_16 fun X l => (u X l).trans (h.le X l)
end

end PureShimuraBounds.N
