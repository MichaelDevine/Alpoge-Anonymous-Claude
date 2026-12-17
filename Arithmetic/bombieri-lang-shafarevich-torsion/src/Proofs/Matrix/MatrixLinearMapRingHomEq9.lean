import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq3
import Proofs.IntermediateField.IntermediateFieldPolyMatrix2
import Proofs.NumberField.NumberFieldMatrixLinearMapEq6

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs3812
open Matrix aux_sym_1701 AuxNs2092.K aux_sym_9917
open aux_sym_9078 (aux_sym_6975 AuxNs1714 aux_sym_5808)
open AuxNs1944 (aux_sym_4014)
variable {h : ℕ}

def co : (aux_sym_6975 h → ℚ) ≃ₗ[ℚ] aux_sym_9092 (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem aux_eq_lem_15948 (y : aux_sym_6975 h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem aux_iff_lem_1416 {y : aux_sym_6975 h → ℚ} : co y ∈ AuxStruct291 (Fin h) ↔ ∃ m : aux_sym_6975 h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [AuxStruct291, AddSubgroup.mem_prod, aux_eq_lem_15948, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem aux_eq_lem_10864 (x y : aux_sym_6975 h → ℚ) : aux_sym_4960 (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [aux_sym_4960, aux_eq_lem_15948, J, dotProduct, mulVec, one_apply]
theorem complex_eq_lem_102 (W : aux_sym_9078.aux_sym_3628 h) (y : aux_sym_6975 h → ℚ) : aux_sym_5201 W (aux_sym_152 (co y)) = aux_sym_9078.aux_sym_9036 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [aux_sym_5201, aux_sym_152, aux_eq_lem_15948, aux_sym_9078.aux_sym_9036, AuxNs2092.K.aux_sym_822, mulVec, dotProduct, one_apply, add_comm]
theorem eq_of_complex_lem_502 (z : ℂ) : aux_sym_9078.ex z = AuxNs2092.K.ex (2 * z) := by rw [aux_sym_9078.ex, AuxNs2092.K.ex]; congr 1; ring
theorem aux_eq_lem_14747 {W : aux_sym_9078.aux_sym_3628 h} (s : W.IsSymm) (y : aux_sym_6975 h → ℚ) : aux_sym_9078.aux_sym_5344 W y = aux_sym_4578 W (aux_sym_152 (co y)) := by
  rw [aux_sym_9078.aux_sym_5344, aux_sym_4578, aux_sym_153, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : AuxNs2092.K.aux_sym_822 (aux_sym_152 (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [AuxNs2092.K.aux_sym_822, aux_sym_152, aux_eq_lem_15948]
  have e₂ : AuxNs2092.K.aux_sym_822 (aux_sym_152 (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [AuxNs2092.K.aux_sym_822, aux_sym_152, aux_eq_lem_15948]
  rw [aux_sym_5201, e₁, e₂, AuxNs2092.K.ex, AuxNs2092.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change aux_sym_9078.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [aux_sym_9078.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem aux_eq_lem_14745 {W : aux_sym_9078.aux_sym_3628 h} (s : W ∈ aux_sym_5808 h) :
    aux_sym_9078.aux_sym_9036 W * (-aux_sym_9078.aux_sym_822 W).map Complex.ofReal = Complex.I • aux_sym_9078.aux_sym_9036 W := by
  obtain ⟨-, a, -, -, b⟩ := (aux_sym_9078.aux_lem_18853 h).1 W s
  have c : (aux_sym_9078.aux_sym_822 W).map Complex.ofReal * fromRows W (1 : aux_sym_9078.aux_sym_3628 h) = _ := (b _).2 rfl
  have e : aux_sym_9078.aux_sym_9036 W = (fromRows W (1 : aux_sym_9078.aux_sym_3628 h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [aux_sym_9078.aux_sym_9036, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-aux_sym_9078.aux_sym_822 W).map Complex.ofReal = ((aux_sym_9078.aux_sym_822 W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem eq_of_matrix_lem_169 {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem aux_eq_lem_8321 (x y : aux_sym_6975 h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← eq_of_matrix_lem_169, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem aux_sym_6874 {N : ℕ} (a : 0 < N) {k : ℤ} {u : aux_sym_9078.AuxNs196 h ℤ} {i l : aux_sym_6975 h}
    (q : aux_sym_9078.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      aux_sym_9078.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := aux_sym_9078.AuxNs6879.aux_eq_lem_10596 q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem aux_sym_8482 {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem aux_mem_lem_1631 {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : aux_sym_6975 h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ AuxStruct291 (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, aux_iff_lem_1416]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem aux_sym_6215 {e : aux_sym_4014 →+* ℂ} {ε θ c} {W : aux_sym_9078.aux_sym_3628 h} (aux_sym_5355 : aux_sym_6412 e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : aux_sym_4014 → aux_sym_4014}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h)) (act : ∀ N ≠ 0, aux_sym_2950.aux_decl_536 ε θ γ N (U N))
    (aux_sym_6375 : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ AuxStruct291 _ → U N a - U N' a ∈ AuxStruct291 _) :
    ∃ u, AuxNs1714 σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : aux_sym_9078.AuxNs196 h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : aux_sym_6975 h => aux_iff_lem_1416.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (aux_iff_lem_1416.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (aux_ne_zero_lem_413 aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨aux_sym_5355.sg, aux_sym_5355.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := aux_sym_6375 N N' a.ne' b _ (aux_mem_lem_1631 dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← eq_of_matrix_lem_169, ← eq_of_matrix_lem_169, aux_iff_lem_1416] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := aux_sym_9078.aux_sym_7320.aux_lem_30912 (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (aux_sym_9078.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (aux_sym_9078.ex (1 / N)) = aux_sym_9078.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← aux_sym_9078.AuxNs6879.eq_of_complex_lem_256, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (aux_mem_lem_1631 dvd_rfl a.ne' (Pi.single i 1))).2 _
      (aux_mem_lem_1631 (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : aux_sym_6975 h → ℤ, e (ε (aux_sym_4960 (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        aux_sym_9078.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [aux_sym_5355.ex, eq_of_complex_lem_502, aux_eq_lem_10864, aux_eq_lem_8321]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : aux_sym_6975 h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← eq_of_matrix_lem_169, ← eq_of_matrix_lem_169, s2, mulVec_smul, v, v, aux_sym_9078.AuxNs6879.eq_of_complex_lem_256, map_zpow₀, hk',
      ← aux_sym_9078.AuxNs6879.eq_of_complex_lem_256] at q
    exact aux_sym_6874 a q
  · rw [aux_eq_lem_14747 aux_sym_5355.sg.1, aux_eq_lem_14747 aux_sym_5355.sg.1, eq_of_matrix_lem_169, hu N' a.ne', aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, map_mul, ← hσ,
      ((act N' a.ne').2 _ (aux_mem_lem_1631 (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end aux_sym_9716.P.AuxNs3812
