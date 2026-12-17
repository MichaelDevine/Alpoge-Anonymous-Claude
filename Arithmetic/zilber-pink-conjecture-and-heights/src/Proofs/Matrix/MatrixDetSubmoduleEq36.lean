import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Submodule.SubmoduleLinearMapExpLe
import Proofs.General.AuxLemmas1553
import Proofs.Matrix.MatrixDetTrace40
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
scoped notation:max "𝐐[" D ", " y "]" => N.A.aux_sym_6353 (N.aux_sym_10325.aux_sym_4428 D) (N.aux_sym_10325.aux_decl_176 D y)
variable {n : ℕ} {D : AuxStruct54} {x y u v h : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ} {P : aux_sym_5527 D.n} {T : ℝ}

theorem aux_eq_lem_9594 (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D y v = 𝐐[D, y] v v := (aux_sym_1750 y v v).symm
theorem aux_lem_18148 (D : AuxStruct54) : aux_sym_3334 D := N.aux_sym_10325.aux_sym_3558 aux_lem_7866 aux_lem_18016 aux_lem_24183 N.MatrixComplexNs6.aux_lem_21744
  (N.MatrixSubmoduleNs11.aux_sym_9393 aux_lem_6194 aux_lem_11768 (N.MatrixDetNs35.aux_sym_1032 aux_lem_6194 aux_lem_11768) N.MatrixComplexNs6.aux_lem_21744)
theorem aux_sym_1771 (h : y ∈ D.X) : AuxStruct67 (aux_sym_4428 D) (aux_decl_176 D y) := aux_decl_511 (aux_sym_10142 h)

theorem aux_sym_10707 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem aux_le_lem_5953 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [aux_sym_10707 l t]
theorem aux_sym_5684 (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem aux_lem_18243 (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem aux_lem_2302 (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem det_le_lem_14 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : aux_sym_5046 m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (aux_lem_2302 t ?_ (aux_sym_5684 t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (aux_le_lem_5953 l t) m).trans ((pow_mul T n m).ge.trans (aux_sym_5684 t (by gcongr))))
theorem aux_sym_10582 {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem aux_eq_lem_11203 (v : aux_sym_3583 n ℤ) (i : Fin n) : aux_sym_3459 v i = v i := Rat.cast_intCast _
theorem aux_eq_lem_7753 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : aux_sym_3583 n ℤ) : aux_sym_3459 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ aux_sym_3459 v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem aux_injective_lem_97 : Function.Injective (aux_sym_3459 (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem aux_eq_lem_13760 : aux_sym_9261 D.L ℝ = (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem aux_eq_lem_2287 (a b : aux_sym_3583 D.n ℤ) : ⁅aux_sym_3459 a, aux_sym_3459 b⁆ = aux_sym_3459 (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ aux_sym_3459 b) (N.aux_sym_10325.aux_lem_24962 a)).trans (aux_eq_lem_7753 _ b).symm
theorem aux_eq_lem_11333 (a b : aux_sym_3583 D.n ℤ) : aux_sym_4428 D (aux_sym_3459 a) (aux_sym_3459 b) = (a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ b : ℤ) := by
  show aux_sym_3459 a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 b = _
  rw [aux_eq_lem_13760, ← aux_eq_lem_7753]
  simp [dotProduct]
def aux_sym_1027 (n : ℕ) : aux_sym_3583 n ℤ →+ aux_sym_3583 n ℝ := .mk' aux_sym_3459 fun _ _ => funext fun _ => by simp
def aux_sym_1056 (n : ℕ) : AddSubgroup (aux_sym_3583 n ℝ) := (aux_sym_1027 n).range
theorem aux_mem_lem_517 (a : aux_sym_3583 n ℤ) : aux_sym_3459 a ∈ aux_sym_1056 n := ⟨a, rfl⟩
theorem aux_mem_lem_810 : u ∈ aux_sym_1056 D.n → v ∈ aux_sym_1056 D.n → ⁅u, v⁆ ∈ aux_sym_1056 D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (aux_eq_lem_2287 a b).symm⟩
theorem aux_eq_lem_14256 : u ∈ aux_sym_1056 D.n → v ∈ aux_sym_1056 D.n → ∃ m : ℤ, aux_sym_4428 D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, aux_eq_lem_11333 a b⟩
theorem aux_mem_lem_712 (A : aux_sym_5046 n ℤ) {u : aux_sym_3583 n ℝ} : u ∈ aux_sym_1056 n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ aux_sym_1056 n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, aux_eq_lem_7753 A a⟩
theorem aux_mem_lem_1897 {c : ℝ} (k : ∃ m : ℤ, c = m) {u : aux_sym_3583 n ℝ} (a : u ∈ aux_sym_1056 n) : c • u ∈ aux_sym_1056 n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem aux_lem_15790 {t : aux_sym_5046 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : aux_sym_5046 n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • aux_sym_1372 t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem aux_mem_lem_1768 {t : aux_sym_5046 n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : aux_sym_3583 n ℝ} (a : u ∈ aux_sym_1056 n) : (q : ℝ) • aux_sym_1372 t *ᵥ u ∈ aux_sym_1056 n := by
  obtain ⟨A, e⟩ := aux_lem_15790 k
  rw [← smul_mulVec, ← e]
  exact aux_mem_lem_712 A a

def aux_sym_490 (P : aux_sym_5527 D.n) : Module.Basis (Fin D.n) ℝ (aux_sym_3583 D.n ℝ) := .ofEquivFun (toLin'OfInv (aux_eq_lem_10532 P).1 (aux_eq_lem_10532 P).2)
theorem aux_eq_lem_498 (x : aux_sym_3583 D.n ℝ) (i : Fin D.n) : (aux_sym_490 P).repr x i = (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i := rfl
theorem aux_lem_5812 (i : Fin D.n) : aux_sym_490 P i = aux_sym_7426 ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem aux_eq_lem_478 (i : Fin D.n) : aux_sym_490 P i = aux_sym_3459 (P.1ᵀ i) := (aux_lem_5812 i).trans (funext fun j => by simp)
theorem aux_mem_lem_1109 (i : Fin D.n) : aux_sym_490 P i ∈ aux_sym_1056 D.n := ⟨_, (aux_eq_lem_478 i).symm⟩
theorem aux_eq_lem_3465 (a : u ∈ aux_sym_1056 D.n) (i : Fin D.n) : ∃ m : ℤ, (aux_sym_490 P).repr u i = m :=
  let ⟨b, e⟩ := aux_mem_lem_712 P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (aux_eq_lem_11203 b i)⟩
theorem aux_lem_13602 (γ : aux_sym_5527 D.n) (i : Fin D.n) : aux_sym_490 (γ * P) i = aux_sym_7426 ℝ γ *ᵥ aux_sym_490 P i := by rw [aux_lem_5812, aux_lem_5812, mulVec_mulVec, aux_eq_lem_4990]
theorem sum_lem_37 (c : aux_sym_3583 D.n ℝ) : aux_sym_7426 ℝ P *ᵥ c = ∑ i, c i • aux_sym_490 P i := by
  rw [← (aux_sym_490 P).sum_repr (aux_sym_7426 ℝ P *ᵥ c)]
  simp only [aux_eq_lem_498, mulVec_mulVec, (aux_eq_lem_10532 P).2, one_mulVec]
def aux_sym_9322 (P : aux_sym_5527 D.n) (i : Fin D.n) : aux_sym_3583 D.n ℝ := aux_sym_3459 ((aux_sym_9261 D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def aux_decl_102 (D : AuxStruct54) : ℝ := ((aux_sym_9261 D.L ℤ).det : ℤ)
theorem aux_lem_13434 : aux_decl_102 D = (aux_sym_9261 D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem aux_ne_zero_lem_904 : aux_decl_102 D ≠ 0 := aux_lem_13434.trans_ne (det_ne_zero_lem_7 D.mem)
theorem aux_eq_lem_7559 (x : aux_sym_3583 D.n ℝ) (i : Fin D.n) : aux_sym_4428 D x (aux_sym_9322 P i) = aux_decl_102 D * (aux_sym_490 P).repr x i := by
  rw [aux_eq_lem_498]
  show x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_3459 _ = _
  rw [aux_eq_lem_13760, ← aux_eq_lem_7753, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, aux_decl_102, Finset.mul_sum, aux_eq_lem_11203, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem aux_eq_lem_10829 (a : N.AuxNs120 D g) (u v : aux_sym_3583 D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := aux_sym_10576.aux_sym_1028 a.2 u v
theorem aux_eq_lem_11831 (a : N.AuxNs120 D g) (u v : aux_sym_3583 D.n ℝ) : aux_sym_4428 D (g *ᵥ u) (g *ᵥ v) = aux_sym_4428 D u v := by
  show (g *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, aux_sym_10576.aux_sym_9261 a.2 (mul_nonsing_inv _ a.1)]
theorem aux_eq_lem_13346 (a : N.AuxNs120 D g) (y v : aux_sym_3583 D.n ℝ) : aux_decl_176 D (g *ᵥ y) (g *ᵥ v) = g *ᵥ aux_decl_176 D y v := by
  rw [(aux_lem_18148 D).aux_sym_5344, (aux_lem_18148 D).aux_sym_5344, mulVec_add, mulVec_smul, aux_eq_lem_10829 a, aux_eq_lem_10829 a]
theorem aux_eq_lem_3448 (a : N.AuxNs120 D g) (y u v : aux_sym_3583 D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [AuxStruct67.aux_sym_1750, AuxStruct67.aux_sym_1750, aux_eq_lem_13346 a, aux_eq_lem_11831 a]
theorem aux_eq_lem_11121 (a : N.AuxNs120 D g) (v : aux_sym_3583 D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem aux_lem_29334 {l : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D l) : aux_sym_10665.aux_sym_4497 D (aux_sym_1372 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (matrix_subset_lem a).1.1), aux_eq_lem_6556 a.2.2⟩, a.2.2.2⟩
theorem aux_lem_11007 {M : ℕ} {γ : aux_sym_5527 D.n} (a : γ ∈ D.aux_sym_5807 M) : aux_sym_10665.aux_sym_4497 D (aux_sym_7426 ℝ γ) :=
  have b := ((aux_lem_8125 D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 b.1⟩, fun _ => aux_sym_122.aux_sym_7798 b.1⟩

theorem aux_le_lem_5906 (h : y ∈ aux_sym_8060 D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.trace_card_le_of_matrix_lem (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [AuxStruct67.aux_sym_1750, show aux_decl_176 D y y = y from aux_eq_lem_13542, show aux_sym_4428 D y y = _ from trace_eq_lem_82 y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem aux_sym_158 {θ : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ} (C : AuxStruct67 (aux_sym_4428 D) θ) (x v : aux_sym_3583 D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * aux_sym_6353 (aux_sym_4428 D) θ x x) * aux_sym_6353 (aux_sym_4428 D) θ v v := by
  have k : ∀ u, |aux_sym_4428 D u u| ≤ aux_sym_6353 (aux_sym_4428 D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.aux_sym_5119 u u).trans_eq (pow_two _).symm) (C.aux_sym_4426 u) |> abs_le.2
  have e := C.aux_decl_130 x v ⁅x, v⁆
  rw [AuxStruct67.aux_sym_1750, (aux_lem_18148 D).aux_sym_5344, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.aux_decl_381 x v]

variable (D) in
def aux_sym_7659 (x : aux_sym_3583 D.n ℝ) (P : aux_sym_5527 D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (aux_sym_490 P i) (aux_sym_490 P i) ≤ T
theorem aux_sym_7659.aux_sym_8070 (s : aux_sym_7659 D x P T) {Z : ℕ} (l : T ≤ Z) : AuxNs5263 D Z x := ⟨s.1, fun a a0 => by
  have C := aux_sym_1771 s.1
  obtain ⟨i, k⟩ : ∃ i, aux_sym_4428 D (aux_sym_490 P i) (aux_sym_3459 a) ≠ 0 := not_forall.1 fun z => a0 (aux_injective_lem_97 ((C.aux_sym_115 fun u =>
    LinearMap.congr_fun ((aux_sym_490 P).ext (f₁ := (aux_sym_4428 D).flip (aux_sym_3459 a)) (f₂ := 0) z) u).trans (map_zero (aux_sym_1027 _)).symm))
  exact (aux_sym_10582 (aux_eq_lem_14256 (aux_mem_lem_1109 i) (aux_mem_lem_517 a)) k).trans ((C.aux_sym_5119 _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.aux_sym_4426 _)).trans_eq (congrArg _ (aux_sym_1750 _ _ _))))⟩
theorem aux_sym_2458 {Z : ℕ} (s : AuxNs5263 D Z x) (a : u ∈ aux_sym_1056 D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (aux_sym_1750 _ _ _).symm)
theorem aux_sym_7659.mono (s : aux_sym_7659 D x P T) {T' : ℝ} (l : T ≤ T') : aux_sym_7659 D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem aux_sym_2672 (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (aux_sym_490 P).repr v i ^ 2 * 𝐐[D, x] (aux_sym_490 P i) (aux_sym_490 P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (aux_sym_1771 h).card_sum_le_of_finset_lem_15 (s := Finset.univ) fun i _ => (aux_eq_lem_14344 _ _).trans_le (k i)
  rwa [(aux_sym_490 P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def aux_sym_2758 (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem aux_sym_7659.aux_decl_343 (s : aux_sym_7659 D x P T) (l : D.n ≤ n) : aux_decl_102 D ^ 2 ≤ T ^ aux_sym_2758 n ∧ ∀ i, 𝐐[D, x] (aux_sym_9322 P i) (aux_sym_9322 P i) ≤ T ^ aux_sym_2758 n := by
  have C := aux_sym_1771 s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (aux_sym_7426 ℝ P)ᵀ * aux_sym_9261 D.L ℝ * aux_sym_7426 ℝ P := ⟨_, rfl⟩
  have aux_sym_5270 : ∀ c j, (K *ᵥ c) j = aux_sym_4428 D (aux_sym_490 P j) (aux_sym_7426 ℝ P *ᵥ c) := fun c j => by
    show _ = aux_sym_490 P j ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ _
    rw [aux_lem_5812, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have aux_sym_5336 : ∀ i j, |K i j| ≤ T := fun i j => by
    have := aux_sym_5270 (Pi.single j 1) i
    rw [← aux_lem_5812, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.aux_sym_5119 _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.aux_sym_4426 _) (by linarith)).trans_eq (pow_two _).symm
  have aux_sym_5555 : K.det = aux_decl_102 D := by
    have : (aux_sym_7426 ℝ P).det * (aux_sym_7426 ℝ P).det = 1 := by
      rw [show (aux_sym_7426 ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, aux_lem_13434, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact aux_lem_2302 t a a (abs_nonneg _)
  refine ⟨(sq _ (aux_sym_5555 ▸ det_le_lem_14 l t aux_sym_5336)).trans (aux_sym_5684 t (by rw [aux_sym_2758]; omega)), fun i => ?_⟩
  have aux_sym_3657 : K *ᵥ aux_sym_7426 ℝ P⁻¹ *ᵥ aux_sym_9322 P i = aux_decl_102 D • Pi.single i 1 := funext fun j => by
    rw [aux_sym_5270, mulVec_mulVec, (aux_eq_lem_10532 P).1, one_mulVec, aux_eq_lem_7559, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace aux_sym_3657 := congrArg (K.adjugate *ᵥ ·) aux_sym_3657
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, aux_sym_5555, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at aux_sym_3657
  replace aux_sym_3657 := smul_right_injective _ aux_ne_zero_lem_904 aux_sym_3657
  refine (aux_sym_2672 s.1 (P := P) fun j => aux_lem_2302 t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.aux_sym_4426 _)).trans
    ((aux_lem_2302 t ((pow_two _).trans_le (aux_lem_2302 t (aux_le_lem_5953 l t) (aux_le_lem_5953 l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (aux_sym_5684 t (by rw [aux_sym_2758]; omega)))
  rw [aux_eq_lem_498, aux_sym_3657, col_apply, adjugate_apply]
  refine det_le_lem_14 l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, aux_sym_5336 a b]
theorem aux_sym_1184 (h : x ∈ D.X) (v : aux_sym_3583 D.n ℝ) (i : Fin D.n) : (aux_sym_490 P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (aux_sym_9322 P i) (aux_sym_9322 P i) := by
  refine le_trans ?_ ((aux_sym_1771 h).aux_sym_5119 _ _)
  rw [aux_eq_lem_7559, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (aux_sym_10582 ⟨_, rfl⟩ aux_ne_zero_lem_904)

def aux_sym_10762 (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem eq_of_option_lem_73 (a : Option (Fin D.n) → ℤ) (b : ℤ) : aux_sym_4713 (aux_sym_7879 P (a ∘ some) b) = aux_sym_1473 (aux_sym_490 P) a b :=
  le_antisymm (aux_lem_31391.2 ((Submodule.span_le (p := N.aux_sym_10325.aux_sym_6682 (aux_sym_1473 (aux_sym_490 P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (aux_eq_lem_478 (P := P) i ▸ aux_lem_4307 l (aux_mem_lem_2727 i) : aux_sym_3459 (P.1ᵀ i) ∈ aux_sym_1473 (aux_sym_490 P) a b))))
    (le_of_submodule_lem_3 fun i l => (aux_eq_lem_478 (P := P) i).symm ▸ aux_sym_7515 (Submodule.subset_span ⟨i, l, rfl⟩))
theorem eq_of_linear_map_lem_46 (φ : ℝ →ₗ[ℚ] ℚ) (x : aux_sym_3583 D.n ℝ) (z : aux_sym_3583 D.n ℚ) : (φ ∘ x) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z = φ (aux_sym_4428 D (aux_sym_8218 z) x) := by
  have : aux_sym_9261 D.L ℝ = aux_sym_4062 (aux_sym_9261 D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (aux_sym_8218 z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x)
  rw [aux_eq_lem_3627, ← eq_of_matrix_linear_map_lem_13, this]
  simp only [dotProduct, map_sum, aux_sym_8218, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem aux_iff_lem_355 {W : ℤ → aux_sym_5898 D.n} {V : ℤ → Submodule ℝ (aux_sym_3583 D.n ℝ)} (e : ∀ b, aux_sym_4713 (W b) = V b) :
    N.aux_sym_6440 D W ↔ aux_sym_6424 V ∧ Dual (aux_sym_4428 D) V := by
  obtain rfl := funext e
  have z : aux_sym_4713 (⊥ : aux_sym_5898 D.n) = ⊥ := le_bot_iff.1 (aux_lem_31391.2 fun x (k : x = 0) => funext fun i => by simp [k, aux_sym_8218])
  have k : ∀ (S : aux_sym_5898 D.n) x, (∀ u ∈ aux_sym_4713 S, aux_sym_4428 D u x = 0) ↔ ∀ u ∈ S, aux_sym_4428 D (aux_sym_8218 u) x = 0 := fun S x =>
    aux_lem_31391 (W := LinearMap.ker ((aux_sym_4428 D).flip x))
  have k' : ∀ u x, aux_sym_4428 D (aux_sym_8218 u) (aux_sym_8218 x) = 0 ↔ x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show aux_sym_4428 D (aux_sym_8218 u) (aux_sym_8218 x) = _ from aux_sym_122.aux_eq_lem_5730 u x, Rat.cast_eq_zero, aux_eq_lem_3627]
  refine ⟨fun F => ⟨⟨fun _ _ l => aux_sym_2070.2 (F.anti l), F.aux_sym_1207.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => aux_lem_29828⟩, fun b c => mem_of_submodule_lem_51 fun x m x' m' => aux_sym_7515 (F.aux_sym_1028 b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => aux_lem_31391 (W := LinearMap.ker (aux_sym_4428 D (aux_sym_8218 u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => aux_lem_33201.2 fun φ => (F.dual b _).2 fun u m => by
        rw [eq_of_linear_map_lem_46, a _ (aux_sym_7515 m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => aux_sym_2070.1 (F.anti l), F.aux_sym_1207.imp fun b a =>
    ⟨le_bot_iff.1 (aux_sym_2070.1 (a.1.le.trans bot_le)), top_le_iff.1 (aux_sym_2070.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => aux_iff_lem_1369.1 ((congrArg (· ∈ aux_sym_4713 (W (b + c))) (aux_eq_lem_7051 x x')).mp (F.aux_sym_1028 b c _ (aux_sym_7515 m) _ (aux_sym_7515 m'))), fun b x =>
      aux_iff_lem_1369.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem log_eq_lem_75 {T C : ℕ} (s : aux_sym_4990 D T C y x h) : ∃ P a ψ, aux_sym_1601 (aux_sym_4428 D) (aux_decl_176 D x) (aux_sym_490 P) a ψ h (C * Real.log T) ∧ aux_sym_7659 D x P T ∧
    y = aux_sym_8863 D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, aux_sym_4713 (aux_sym_7879 P a b) = aux_sym_1473 (aux_sym_490 P) (aux_sym_10762 a) b := eq_of_option_lem_73 (aux_sym_10762 a)
  have r : ∀ i, aux_sym_10762 a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨aux_sym_5369, aux_sym_4354⟩ := (aux_iff_lem_355 w).1 F
  simp only [w, ← aux_eq_lem_478, aux_eq_lem_9594] at k
  exact ⟨P, aux_sym_10762 a, ψ, ⟨aux_sym_1771 m.1, aux_sym_5369, aux_sym_4354, (aux_iff_lem_1958 (aux_sym_10142 m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem aux_eq_lem_2665 (p : aux_decl_176 D x h = -h) (e : ⁅u, h⁆ = 0) : aux_decl_176 D (aux_sym_8863 D u x) h = -h := by
  have k := (aux_lem_18148 D).aux_sym_7358 u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (aux_lem_18148 D).aux_eq_lem_2422 u x h
variable (S : aux_sym_1601 (aux_sym_4428 D) (aux_decl_176 D x) (aux_sym_490 P) a ψ h γ)
include S
theorem aux_sym_192 (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : aux_sym_1601 (aux_sym_4428 D) (aux_decl_176 D (aux_sym_8863 D u x)) (aux_sym_490 P) a ψ h γ :=
  ⟨aux_sym_1771 ((aux_lem_18148 D).mem _ _ m), S.F, S.D, aux_eq_lem_2665 S.p e, S.aux_sym_9805, S.z, S.aux_sym_10411⟩
theorem aux_sym_9054 {b : ℤ} (m : v ∈ aux_sym_1473 (aux_sym_490 P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, aux_sym_8863 D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (aux_lem_18148 D).aux_lem_10059 h x (aux_sym_8863 D (-h) v) (aux_sym_8863 D (-h) v)
  rw [(aux_lem_18148 D).inv] at e
  refine e.trans_le (N.A.aux_sym_2719 S.C S.F S.D (N.A.aux_decl_429 S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (aux_lem_18148 D).aux_sym_7358 _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem aux_sym_5037 (i : Option (Fin D.n)) (m : v ∈ aux_sym_1473 (aux_sym_490 P) a (a i)) :
    𝐐[D, aux_sym_8863 D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := aux_sym_9054 S m fun _ => S.mono
theorem aux_sym_2263 (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : aux_sym_3583 D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, aux_sym_8863 D h x] v v := by
  have S' := aux_sym_192 S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.aux_sym_1207
  refine ((aux_lem_18148 D).aux_lem_10059 h x v v).ge.trans (N.A.aux_sym_2719 S'.C S.F S.D (N.A.aux_decl_429 S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (aux_lem_18148 D).aux_sym_7358 _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem aux_mem_lem_497 (i : Fin D.n) : aux_sym_9322 P i ∈ aux_sym_1473 (aux_sym_490 P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [aux_eq_lem_7559, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (aux_iff_lem_1007.1 m i z) (by omega))

end aux_sym_6671.aux_sym_10278.U
