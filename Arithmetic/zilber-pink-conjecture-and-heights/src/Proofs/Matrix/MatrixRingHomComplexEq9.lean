import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs15
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix AuxStruct54
open L (aux_eq_lem_4990 aux_eq_lem_10532 aux_eq_lem_9070)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395)
variable {D : AuxStruct54} {d d' M n : ℕ} {α β : aux_sym_5046 D.n ℚ}
theorem aux_eq_lem_7136 (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_lem_12298 (α β : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D' := D) (α * β) y = aux_sym_79 (D := D) α (aux_sym_79 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_lem_7875 (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem aux_lem_21038 : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (aux_lem_7875 y)).mpr hy⟩
theorem aux_lem_4254 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (aux_lem_12298 α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem aux_sym_10118 {α : aux_sym_5046 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, aux_sym_3395 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem aux_iff_lem_2089 : aux_sym_10430 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, aux_sym_3395 A = (d : ℚ) • α) ∧
    ∃ A, aux_sym_3395 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨aux_sym_10118.2 h4 i j, aux_sym_10118.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, aux_sym_10118.1 fun i j => (h4 i j).1, aux_sym_10118.1 fun i j => (h4 j i).2⟩
theorem aux_eq_lem_8832 (h : aux_sym_10430 D D d α) : α * α⁻¹ = 1 := (aux_iff_lem_2089.1 h).2.1
theorem aux_eq_lem_14076 (h : aux_sym_10430 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (aux_eq_lem_8832 h)
theorem aux_lem_33225 (h : aux_sym_10430 D D d α) : aux_sym_10430 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := aux_iff_lem_2089.1 h
  exact ⟨h0, h3, _, h2, h1, aux_eq_lem_14076 h, fun i j => ⟨aux_sym_10118.2 h5 i j, aux_sym_10118.2 h4 j i⟩⟩
theorem aux_lem_5129 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) : aux_sym_10430 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := aux_iff_lem_2089.1 h
  obtain ⟨aux_sym_6713, g1, g2, aux_sym_8244, ⟨A', aux_sym_10718⟩, B', aux_sym_1654⟩ := aux_iff_lem_2089.1 h'
  rw [aux_iff_lem_2089, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 aux_sym_6713, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], aux_lem_4254 h2 g2, aux_lem_4254 aux_sym_8244 h3,
    ⟨A * A', by rw [aux_eq_lem_7136, h4, aux_sym_10718, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [aux_eq_lem_7136, h5, aux_sym_1654, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem aux_lem_3587 (h : 0 < d) : aux_sym_10430 D D d 1 := ⟨h, aux_lem_21038, 1, aux_lem_21038, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem aux_iff_lem_611 {γ : aux_sym_5527 D.n} : γ ∈ D.aux_sym_5807 M ↔ auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1 := (L.aux_lem_8125 D M).1 γ
theorem aux_lem_23664 (γ δ : aux_sym_5527 n) : aux_sym_3395 (γ * δ).1 = aux_sym_3395 γ.1 * aux_sym_3395 δ.1 := aux_eq_lem_4990 γ δ
theorem aux_lem_692 (γ : aux_sym_5527 n) : (aux_sym_3395 γ.1)⁻¹ = aux_sym_3395 γ⁻¹.1 := inv_eq_right_inv (aux_eq_lem_10532 γ).1
theorem aux_eq_lem_2869 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (aux_sym_3395 γ.1) y = aux_sym_47 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complex_eq_lem_569 (γ : aux_sym_5527 n) : aux_decl_38 (aux_sym_3395 γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_12289 (α β : aux_sym_5046 n ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem aux_lem_11085 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_3395 γ.1) := by
  have k : ∀ γ ∈ D.aux_sym_5807 M, D.Hom D (aux_sym_3395 γ.1) := fun γ h => ((L.aux_lem_8125 D M).2 γ (aux_iff_lem_611.1 h).1).2.2
  rw [aux_iff_lem_2089, aux_lem_692, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (aux_eq_lem_10532 γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem aux_sym_10111 {M' : ℕ} (h : M ∣ M') : D.aux_sym_5807 M' ≤ D.aux_sym_5807 M := fun _ u =>
  aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((aux_iff_lem_611.1 u).2 i j)⟩
theorem aux_lem_3805 : Function.Injective (aux_sym_3395 : aux_sym_5046 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem aux_sym_1308 : aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem aux_lem_11536 (h : aux_sym_10430 D D d α) {A B : aux_sym_5046 D.n ℤ} (e : aux_sym_3395 A = α) (e' : aux_sym_3395 B = α⁻¹) : ∃ γ, auxDef_4889 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 h
  have i : A * B = 1 := aux_lem_3805 (by rw [aux_eq_lem_7136, e, e', h1, aux_sym_1308])
  let γ : aux_sym_5527 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, aux_sym_47 γ y = aux_sym_79 α y := fun y => e ▸ (aux_eq_lem_2869 γ y).symm
  have z : ∀ x, aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) := fun x => by
    ext i j; simp [aux_sym_3395, ad, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => aux_lem_3805 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((aux_lem_12298 _ _ y).symm.trans (by rw [h1, aux_lem_7875]))⟩⟩, rfl⟩
  rw [aux_eq_lem_7136, aux_eq_lem_7136, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem aux_eq_lem_16580 (h : aux_sym_10430 D D d α) {δ : aux_sym_5527 D.n} (u : δ ∈ D.aux_sym_5807 (M * d ^ 2)) : ∃ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ.1 = α⁻¹ * aux_sym_3395 δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := aux_iff_lem_2089.1 h
  have k : ∀ δ ∈ D.aux_sym_5807 (M * d ^ 2), ∃ Z : aux_sym_5046 D.n ℤ, aux_sym_3395 (1 + (M : ℤ) • Z) = α⁻¹ * aux_sym_3395 δ.1 * α := fun δ u => by
    choose Z aux_sym_5944 using (aux_iff_lem_611.1 u).2
    have e : aux_sym_3395 δ.1 = 1 + ((M : ℚ) * d ^ 2) • aux_sym_3395 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
      rw [← aux_sym_1308]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, aux_sym_3395, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, aux_eq_lem_14076 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (aux_sym_3395 B * aux_sym_3395 (of Z) * aux_sym_3395 A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := aux_lem_11536 (aux_lem_5129 (aux_lem_5129 (aux_lem_33225 h) (aux_lem_11085 u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, aux_lem_692, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, aux_iff_lem_611.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg aux_sym_3395 g2).trans e⟩

theorem aux_lem_5485 : aux_sym_10430 D D 1 1 := aux_lem_3587 one_pos
theorem aux_mem_lem_1993 (h : aux_sym_10430 D D d α) {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) : aux_sym_79 α y ∈ D.X := h.2.1.2 y m
theorem aux_sym_9938 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := aux_eq_lem_2869 γ y ▸ aux_mem_lem_1993 (aux_lem_11085 h) m
theorem aux_sym_10662 (γ δ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (γ * δ) y = aux_sym_47 γ (aux_sym_47 δ y) := by rw [← aux_eq_lem_2869, ← aux_eq_lem_2869, ← aux_eq_lem_2869, aux_lem_23664, aux_lem_12298]
theorem aux_sym_324 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 1 y = y := by rw [← aux_eq_lem_2869, Units.val_one, aux_sym_1308, aux_lem_7875]
theorem aux_eq_lem_3146 (h : aux_sym_10430 D D d α) {δ : aux_sym_5527 D.n} (u : δ ∈ D.aux_sym_5807 (M * d ^ 2)) : ∃ γ ∈ D.aux_sym_5807 M, α * aux_sym_3395 δ.1 = aux_sym_3395 γ.1 * α := by
  obtain ⟨γ, m, e⟩ := aux_eq_lem_16580 (aux_lem_33225 h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (aux_eq_lem_8832 h), mul_assoc, aux_eq_lem_14076 h, mul_one]⟩
section
variable {A B E : aux_sym_5046 n ℤ}
theorem aux_sym_6933 : aux_sym_2711 M A A := fun _ _ => by simp
theorem aux_lem_4726 (h : aux_sym_2711 M A B) : aux_sym_2711 M B A := fun i j => by simpa using (h i j).neg_right
theorem aux_lem_30736 (h : aux_sym_2711 M A B) (h' : aux_sym_2711 M B E) : aux_sym_2711 M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem aux_sym_9260 {M' : ℕ} (l : M' ∣ M) (h : aux_sym_2711 M A B) : aux_sym_2711 M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem aux_lem_7282 {A' B' : aux_sym_5046 n ℤ} (h : aux_sym_2711 M A B) (h' : aux_sym_2711 M A' B') : aux_sym_2711 M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.AuxNs171} {σ : ℂ ≃+* ℂ} {y y' : aux_sym_3583 D.n ℝ} {u : ℕ → aux_sym_5046 D.n ℤ}
theorem complex_lem_128 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) : C.AuxNs1714 (.refl ℂ) y (aux_sym_47 γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => aux_sym_6933⟩
theorem aux_lem_331 (h : C.AuxNs1714 σ y y' u) {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 3) : C.AuxNs1714 σ y (aux_sym_47 γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (complex_lem_128 m (C.wf _ _ _ _ h).2.1)
theorem aux_lem_27808 {γ : aux_sym_5527 D.n} (h : C.AuxNs1714 σ (aux_sym_47 γ y) y' u) (m : γ ∈ D.aux_sym_5807 3) (k : y ∈ D.X) : C.AuxNs1714 σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (complex_lem_128 m k) h
theorem aux_lt_lem_509 {y'' u'} (h : C.AuxNs1714 σ y y' u) (h' : C.AuxNs1714 σ y y'' u') :
    ∃ γ ∈ D.aux_sym_5807 3, y'' = aux_sym_47 γ y' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => aux_lem_30736 (by simpa only [mul_one, mul_assoc] using aux_lem_7282 (aux_sym_6933 (A := u' N)) (aux_lem_4726 (b N n)))
    (aux_lem_7282 (c N n) aux_sym_6933)⟩
theorem aux_exists_lem_121 (h : C.AuxNs1714 σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : aux_sym_3583 D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.AuxNs1714 σ x x' w ∧ aux_sym_2711 M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem aux_lem_22748 (h : C.AuxNs1714 σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : aux_sym_2711 M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end aux_sym_6671.aux_sym_2206
