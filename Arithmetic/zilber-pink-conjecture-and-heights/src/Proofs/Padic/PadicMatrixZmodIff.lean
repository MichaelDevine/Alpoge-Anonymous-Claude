import Proofs.MvPolynomial.MvpolyPolyMatrix244
import Proofs.Polynomial.PolyMatrixDetEq62
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.K
open Matrix AuxStruct54 Filter
open L (aux_eq_lem_4990 aux_eq_lem_10532 aux_eq_lem_9070)
open aux_sym_7836 (AuxNs34 Eqv aux_sym_3395 aux_sym_10647)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {p d d' M n : ℕ} {α β : aux_sym_5046 D.n ℚ} {a b k : aux_sym_5046 D.n (aux_sym_1633 p)} {q : auxDef_9580 p}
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
theorem aux_lem_23664 (γ δ : aux_sym_5527 n) : aux_sym_5088 (γ * δ) = aux_sym_5088 γ * aux_sym_5088 δ := aux_eq_lem_4990 γ δ
theorem aux_lem_692 (γ : aux_sym_5527 n) : (aux_sym_5088 γ)⁻¹ = aux_sym_5088 γ⁻¹ := inv_eq_right_inv (aux_eq_lem_10532 γ).1
theorem aux_eq_lem_2869 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (aux_sym_5088 γ) y = aux_sym_47 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complex_eq_lem_569 (γ : aux_sym_5527 n) : aux_decl_38 (aux_sym_5088 γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_12289 (α β : aux_sym_5046 n ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem aux_lem_11085 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_10430 D D 1 (aux_sym_5088 γ) := by
  have k : ∀ γ ∈ D.aux_sym_5807 M, D.Hom D (aux_sym_5088 γ) := fun γ h => ((L.aux_lem_8125 D M).2 γ (aux_iff_lem_611.1 h).1).2.2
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
theorem aux_eq_lem_16580 (h : aux_sym_10430 D D d α) {δ : aux_sym_5527 D.n} (u : δ ∈ D.aux_sym_5807 (M * d ^ 2)) : ∃ γ ∈ D.aux_sym_5807 M, aux_sym_5088 γ = α⁻¹ * aux_sym_5088 δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := aux_iff_lem_2089.1 h
  have k : ∀ δ ∈ D.aux_sym_5807 (M * d ^ 2), ∃ Z : aux_sym_5046 D.n ℤ, aux_sym_3395 (1 + (M : ℤ) • Z) = α⁻¹ * aux_sym_5088 δ * α := fun δ u => by
    choose Z aux_sym_5944 using (aux_iff_lem_611.1 u).2
    have e : aux_sym_5088 δ = 1 + ((M : ℚ) * d ^ 2) • aux_sym_3395 (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
      rw [← aux_sym_1308]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, aux_sym_5088, aux_sym_3395, map_apply, of_apply, smul_eq_mul] at this ⊢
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
theorem aux_eq_lem_12394 (h : aux_sym_10430 D D d α) : aux_sym_4055 p α * aux_sym_4055 p α⁻¹ = 1 := by rw [← aux_eq_lem_7517, aux_eq_lem_8832 h, aux_eq_lem_7028]
theorem aux_eq_lem_12667 (h : aux_sym_10430 D D d α) : aux_sym_4055 p α⁻¹ * aux_sym_4055 p α = 1 := mul_eq_one_comm.1 (aux_eq_lem_12394 h)
theorem aux_eq_lem_13502 (h : aux_sym_10430 D D d α) : (aux_sym_4055 p α)⁻¹ = aux_sym_4055 p α⁻¹ := inv_eq_right_inv (aux_eq_lem_12394 h)
theorem aux_sym_3122 (q : auxDef_9580 p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem norm_lem_6 (h : aux_sym_10430 D D d α) : aux_sym_2031 q ‖(d : ℚ_[q.1.1])‖⁻¹ (aux_sym_4055 p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := aux_iff_lem_2089.1 h
  have := aux_lem_23385 (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (aux_sym_3122 q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem aux_iff_lem_890 : normDef_41 1 a 0 ↔ ∀ q, aux_sym_2031 q 1 a := by simp only [aux_sym_2605, sub_zero, Nat.cast_one, norm_one]
theorem aux_lem_10189 {a' b' : aux_sym_5046 D.n (aux_sym_1633 p)} {r : ℝ} (h : aux_sym_2031 q r (a - b)) (aux_sym_6612 : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : aux_sym_2031 q 1 a') (i' : aux_sym_2031 q 1 b') : aux_sym_2031 q r (a' - b') := by
  have := (i.mul h.symm one_pos.le aux_sym_6612).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem of_prime_lem_170 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) (hp : p.Prime) : normDef_41 M (aux_sym_4055 p (aux_sym_5088 γ)) 1 := by
  choose Z aux_sym_5944 using (aux_iff_lem_611.1 h).2
  rw [← aux_eq_lem_7028, ← aux_sym_1308]
  exact of_prime_lem_86 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, aux_sym_5088, aux_sym_3395, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem aux_sym_1175 (hp : p.Prime) (q : auxDef_9580 p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem aux_decl_25 (hp : p.Prime) (u : ℕ → aux_sym_5046 n (aux_sym_1633 p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → normDef_41 M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → normDef_41 M (u M) a := by
  have k : ∀ i j (q : auxDef_9580 p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (aux_sym_1175 hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (aux_sym_3122 q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (aux_sym_1175 hp q m)
    exact (aux_sym_2605.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((aux_sym_2605.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem aux_decl_365 (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : auxDef_9580 p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, aux_sym_10535 hp, one_pow, one_mul]⟩

variable (D p) in
def aux_sym_995 : Set (aux_sym_5046 D.n (aux_sym_1633 p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.aux_sym_5807 3, normDef_41 M (aux_sym_4055 p (aux_sym_5088 γ)) k}
theorem aux_lem_24390 (γ : aux_sym_5527 n) : aux_sym_2031 q 1 (aux_sym_4055 p (aux_sym_5088 γ)) := aux_lem_23385 γ.1
theorem aux_lem_29077 (h : k ∈ aux_sym_995 D p) : aux_sym_2031 q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (aux_sym_2605.1 e q).symm.aux_lem_16179 (aux_sym_10707 q 1) (aux_lem_24390 γ)
theorem aux_mem_lem_2415 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) : aux_sym_4055 p (aux_sym_5088 γ) ∈ aux_sym_995 D p := fun _ _ _ =>
  ⟨γ, h, aux_sym_2605.2 fun _ => aux_lem_8454 (norm_nonneg _)⟩
theorem aux_lem_10156 : 1 ∈ aux_sym_995 D p := by simpa only [show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from aux_eq_lem_9070, aux_eq_lem_7028] using aux_mem_lem_2415 (p := p) (D.aux_sym_5807 3).one_mem
theorem aux_lem_9173 (h : a ∈ aux_sym_995 D p) (h' : b ∈ aux_sym_995 D p) : a * b ∈ aux_sym_995 D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, aux_sym_2605.2 fun q => by
    rw [aux_lem_23664, aux_eq_lem_7517]; exact (aux_sym_2605.1 e q).aux_sym_828 (aux_sym_2605.1 e' q) (norm_nonneg _) (aux_lem_24390 γ) (aux_lem_29077 h')⟩
theorem aux_mem_lem_1902 (h : k ∈ aux_sym_995 D p) : k ∈ aux_sym_2902 D p := ⟨1, 1, k, aux_lem_5485, by rw [aux_eq_lem_7028, one_mul], h⟩
theorem aux_mem_lem_2260 (h : aux_sym_10430 D D d α) : aux_sym_4055 p α ∈ aux_sym_2902 D p := ⟨d, α, 1, h, (mul_one _).symm, aux_lem_10156⟩
variable [Fact p.Prime]
theorem aux_decl_168 : p.Prime := Fact.out
theorem aux_eq_lem_11557 (h : aux_sym_10430 D D d α) (u : k ∈ aux_sym_995 D p) : ∃ γ ∈ D.aux_sym_5807 3, ∃ k' ∈ aux_sym_995 D p, k * aux_sym_4055 p α = aux_sym_4055 p (aux_sym_5088 γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.aux_sym_5807 3, f γ.1 = r ∧ normDef_41 M (aux_sym_4055 p (aux_sym_5088 γ)) k := by
    by_contra! z
    choose m m0 aux_sym_9701 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => aux_sym_9701 r)
    exact z _ γ v rfl (aux_sym_2605.2 fun q => (aux_sym_2605.1 e q).mono (aux_sym_7175 q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, aux_sym_7769, -, aux_sym_9054⟩ := aux_decl_365 (p := p) aux_decl_168 h.1
  refine ⟨γ, v, aux_sym_4055 p α⁻¹ * (aux_sym_4055 p (aux_sym_5088 γ⁻¹) * k) * aux_sym_4055 p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← aux_eq_lem_7517, ← aux_eq_lem_7517, mul_assoc _ α, aux_eq_lem_8832 h, mul_one, ← aux_lem_692, aux_eq_lem_8832 (aux_lem_11085 v), aux_eq_lem_7028,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (aux_sym_7769.pow_left 2))
  obtain ⟨γ', v', g⟩ := aux_eq_lem_16580 h (M := 3) (δ := γ⁻¹ * δ) (aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', aux_sym_2605.2 fun q => ?_⟩
  rw [g, aux_eq_lem_7517, aux_eq_lem_7517, aux_lem_23664, aux_eq_lem_7517, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (aux_sym_3122 q h.1).ne'
  exact (((norm_lem_6 (aux_lem_33225 h)).mul ((aux_lem_24390 γ⁻¹).mul (aux_sym_2605.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (norm_lem_6 h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, aux_sym_9054]; field_simp))
theorem aux_mem_lem_2510 (h : a ∈ aux_sym_2902 D p) (h' : b ∈ aux_sym_2902 D p) : a * b ∈ aux_sym_2902 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := aux_eq_lem_11557 g1 h2
  exact ⟨_, _, _, aux_lem_5129 h1 (aux_lem_5129 (aux_lem_11085 v) g1), by rw [mul_assoc, ← mul_assoc k, e, aux_eq_lem_7517 α, mul_assoc, mul_assoc], aux_lem_9173 w g2⟩
theorem aux_lem_12701 (h : k ∈ aux_sym_8795 D p M) : aux_sym_2031 q 1 k := (aux_sym_2605.1 h.2.1 q).aux_lem_16179 (aux_sym_10707 q M) aux_lem_23791
theorem aux_mem_lem_2615 : 1 ∈ aux_sym_8795 D p M := ⟨aux_mem_lem_1902 aux_lem_10156, aux_sym_2605.2 fun _ => aux_lem_8454 (norm_nonneg _), aux_iff_lem_890.2 fun _ => by
  rw [_root_.inv_one]; exact aux_lem_23791⟩
theorem aux_lem_15787 (h : a ∈ aux_sym_8795 D p M) (h' : b ∈ aux_sym_8795 D p M) : a * b ∈ aux_sym_8795 D p M :=
  ⟨aux_mem_lem_2510 h.1 h'.1, aux_sym_2605.2 fun q => by
    simpa only [mul_one] using (aux_sym_2605.1 h.2.1 q).aux_sym_828 (aux_sym_2605.1 h'.2.1 q) (norm_nonneg _) (aux_lem_12701 h) aux_lem_23791,
    aux_iff_lem_890.2 fun q => by rw [Matrix.mul_inv_rev]; exact (aux_iff_lem_890.1 h'.2.2 q).aux_lem_3202 (aux_iff_lem_890.1 h.2.2 q)⟩
theorem aux_mem_lem_856 {j : ℕ} (h : aux_sym_10430 D D (p ^ j) β) (e : AuxNs6498.Eqv p 3 β 1) : aux_sym_4055 p β ∈ aux_sym_8795 D p 3 :=
  ⟨aux_mem_lem_2260 h, by rw [← aux_eq_lem_7028]; exact of_prime_lem_86 aux_decl_168 e, aux_iff_lem_890.2 fun q => by
    rw [aux_eq_lem_13502 h]; exact (norm_lem_6 (aux_lem_33225 h)).mono (by rw [Nat.cast_pow, norm_pow, aux_sym_10535 aux_decl_168, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem aux_sym_10146 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three aux_decl_168).2 h3.ne
theorem aux_lem_21327 (h : k ∈ aux_sym_995 D p) : ∃ k' ∈ aux_sym_995 D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : aux_sym_5527 D.n, aux_sym_4055 p (aux_sym_5088 γ) * aux_sym_4055 p (aux_sym_5088 γ⁻¹) = 1 := fun γ => by
    rw [← aux_eq_lem_7517, show aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1, aux_eq_lem_7028]
  obtain ⟨k', e'⟩ := aux_decl_25 aux_decl_168 (fun M => aux_sym_4055 p (aux_sym_5088 (γ M)⁻¹)) fun M M' m c l => aux_sym_2605.2 fun q =>
    aux_lem_10189 ((aux_sym_2605.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((aux_sym_2605.1 (e M' m c) q).symm.mono
      (aux_sym_7175 q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (aux_lem_24390 _) (aux_lem_24390 _)
  have w : k' ∈ aux_sym_995 D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (eq_of_prime_lem_114 aux_decl_168 h3 fun M l => aux_sym_2605.2 fun q => i (γ M) ▸ (aux_sym_2605.1 (e M l.1 l.2.2) q).aux_sym_828
    (aux_sym_2605.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (aux_lem_24390 _) (aux_lem_29077 w)).symm⟩
theorem aux_mem_lem_1566 (h : k ∈ aux_sym_995 D p) : k ∈ aux_sym_8795 D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (aux_sym_10146 h3); let ⟨_, w, i⟩ := aux_lem_21327 h3 h
  ⟨aux_mem_lem_1902 h, aux_sym_2605.2 fun q => (aux_sym_2605.1 e q).symm.trans (aux_sym_2605.1 (of_prime_lem_170 u aux_decl_168) q), aux_iff_lem_890.2 fun _ => inv_eq_right_inv i ▸ aux_lem_29077 w⟩
theorem aux_eq_lem_11680 (h : a ∈ aux_sym_2902 D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ aux_sym_2902 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := aux_lem_21327 h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, aux_eq_lem_13502 h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, aux_eq_lem_12394 h1], aux_mem_lem_2510 (aux_mem_lem_1902 w) (aux_mem_lem_2260 (aux_lem_33225 h1))⟩
theorem aux_eq_lem_4967 (h : a ∈ aux_sym_2902 D p) : a * a⁻¹ = 1 := (aux_eq_lem_11680 h3 h).1
theorem aux_eq_lem_16587 (h : a ∈ aux_sym_2902 D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (aux_eq_lem_4967 h3 h)
theorem aux_lem_17792 (h : k ∈ aux_sym_8795 D p M) : k⁻¹ ∈ aux_sym_8795 D p M :=
  ⟨(aux_eq_lem_11680 h3 h.1).2, aux_sym_2605.2 fun q => aux_lem_10189 (aux_sym_2605.1 h.2.1 q) (norm_nonneg _) (aux_eq_lem_16587 h3 h.1) (mul_one 1) (aux_iff_lem_890.1 h.2.2 q) aux_lem_23791,
    aux_iff_lem_890.2 fun _ => (inv_eq_left_inv (aux_eq_lem_4967 h3 h.1)).symm ▸ aux_lem_12701 h⟩
theorem aux_sym_1319 (v : coprimeDef_7 D p) (h : a ∈ aux_sym_2902 D p) : ∃ d α, Nat.Coprime d p ∧ aux_sym_10430 D D d α ∧ aux_sym_4055 p α * a ∈ aux_sym_8795 D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, aux_sym_8244, rfl⟩ := v d α h1
  exact ⟨d', _, c, aux_lem_33225 g1, by
    rw [aux_eq_lem_7517, ← mul_assoc, ← mul_assoc, aux_eq_lem_12667 g1, one_mul]; exact aux_lem_15787 (aux_mem_lem_856 g2 aux_sym_8244) (aux_mem_lem_1566 h3 h2)⟩
omit h3 in
theorem aux_lem_24660 (h : aux_sym_10430 D D d α) (c : d.Coprime p) (m : 0 < M) (aux_sym_9701 : M.Coprime p) (u : aux_sym_4055 p α ∈ aux_sym_8795 D p M) :
    ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_5088 γ := by
  have k : ∀ α : aux_sym_5046 D.n ℚ, (∃ A, aux_sym_3395 A = (d : ℚ) • α) → (∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) → ∃ A, aux_sym_3395 A = α := fun α e i => by
    have := aux_sym_10118 (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact of_norm_lem_18 (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := aux_iff_lem_2089.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => aux_lem_12701 u
  obtain ⟨B, e'⟩ := k _ h5 fun q => aux_eq_lem_13502 (p := p) h ▸ aux_iff_lem_890.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := aux_lem_11536 h e e'
  exact ⟨γ, aux_iff_lem_611.2 ⟨g, aux_lem_5527 m aux_sym_9701 (by rw [e, aux_sym_1308, aux_eq_lem_7028]; exact u.2.1)⟩, e.symm⟩

end aux_sym_6671.aux_sym_4504.K
