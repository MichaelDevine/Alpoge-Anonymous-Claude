import Proofs.Matrix.MatrixDetSubgroupIff
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.Matrix.MatrixEq10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.V
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096
open W (aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_sym_995 auxDef_11092 AuxNs5355)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560 aux_sym_4497)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l : aux_sym_5046 D.n ℚ} {x y z : aux_sym_3583 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : aux_sym_3583 D.n ℝ → ℂ}
def AuxNs4554 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 40)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (aux_sym_3583 D.n ℝ)), (∀ y ∈ s, AuxNs5263 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  aux_sym_4509 D (D.aux_sym_5807 3) 1 k u ∧ (∀ x ∈ D.X, aux_sym_2804 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * aux_sym_2804 D k u y
theorem AuxNs4554.aux_sym_6542 : AuxNs4554  → auxDef_927  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs4554.coe : Coe (AuxNs4554 ) (auxDef_927 ) := ⟨AuxNs4554.aux_sym_6542⟩
theorem aux_lem_1724 (aux_sym_8905 : AuxNs2434) : AuxNs4554 := fun n => by
  obtain ⟨c, hc⟩ := aux_sym_8905 n
  obtain ⟨a, ha⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => 4 * (W * (W * c) + 1) := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have aux_sym_5555 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, aux_sym_4509 D (D.aux_sym_5807 3) 1 k u ∧ (∀ x ∈ D.X, aux_sym_2804 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ aux_sym_2804 D k u y := fun y => by
    obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, aux_iff_lem_1079.2 u1, aux_sym_8753, ?_⟩
    have p := aux_sym_10939 y (aux_lem_22194 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) y ^ k / (√(aux_decl_156 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) y‖ = aux_decl_156 D y from rfl, Real.div_sqrt] at q
    unfold aux_sym_2804
    linarith
  choose u u1 aux_sym_8753 aux_sym_10939 using this
  obtain ⟨b, hb⟩ := aux_sym_357 (fun q p : S => u q p * (√(aux_decl_156 D p ^ k) : ℝ)) fun p => (aux_sym_10939 p).trans_eq (aux_sym_4301 _).symm
  have e : ∀ x, aux_sym_2804 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(aux_decl_156 D x ^ k) : ℝ))‖ := fun x => by
    rw [← aux_sym_4301, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, of_complex_lem_169 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (aux_sym_4509 D (D.aux_sym_5807 3) 1 k) (fun _ _ => of_subgroup_complex_lem_10)
    complex_of_subgroup_lem (s := Finset.univ) fun q _ => of_complex_lem_169 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [complex_eq_lem_448 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, aux_sym_4301, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (aux_sym_8753 q x m) (le_of_complex_lem_89 _ _ _ _) (Nat.cast_nonneg _)
  · rw [complex_eq_lem_448 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def AuxNs1582 : Prop := detDef_8 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 48)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X => ∀ Γ Y k v, AuxNs5727 D Γ Y → aux_sym_6166 D Γ k v → ∃ y, AuxNs5263 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  aux_sym_995 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → aux_sym_995 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem AuxNs1582.aux_sym_6542 : AuxNs1582  → auxDef_13481  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs1582.coe : Coe (AuxNs1582 ) (auxDef_13481 ) := ⟨AuxNs1582.aux_sym_6542⟩
theorem aux_lem_27834 (cn : auxDef_10560) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs3008) (aux_sym_4473 : AuxNs2640) (aux_sym_4293 : AuxNs3929) (dec : AuxNs5200) (aux_sym_10973 : AuxNs5355) (aux_sym_8905 : AuxNs2434) : AuxNs1582 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := aux_sym_4473 n, aux_lem_1724 aux_sym_8905 n, dec n, aux_sym_10973 n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (aux_lem_16406 D) aux_lem_7788 (aux_iff_lem_845.2 aux_sym_4150)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have aux_sym_5270 : 0 < k₀ := by rw [e]; positivity
  have aux_sym_8380 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := aux_sym_2926 cn aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec s L (aux_lem_16406 D) aux_lem_7788 v1 aux_sym_5270 u1 aux_sym_8753
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (aux_iff_lem_845.2 m)).image (aux_sym_2804 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (aux_sym_4779 aux_sym_10256 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, aux_iff_lem_845.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => aux_sym_4572 (aux_sym_10939 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, aux_sym_7014, aux_sym_619⟩ := complex_le_lem hC C0
  have g := of_complex_lem_169 (aux_lem_12812 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have aux_sym_5344 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (aux_lem_16406 D) (mul_one 1) aux_lem_7788 (by omega) g g1 z aux_sym_7014
    n).trans aux_sym_8482).not_gt aux_sym_619
  refine ⟨z, aux_lem_18024 aux_sym_5344 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (aux_sym_5026 (aux_lem_16406 D)) (aux_eq_lem_11270 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (aux_iff_lem_845.2 (And.left a)) y (aux_iff_lem_845.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : aux_sym_2804 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [aux_sym_2804, o]
  linarith [(w x z a aux_sym_7014.1).1, (w x' x b a.1).1]
theorem aux_lem_19402 (aux_sym_5862 : AuxNs1582) (aux_sym_3546 : AuxNs1788) : AuxNs1541 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := aux_sym_5862 n, aux_sym_3546 n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', aux_sym_1323, aux_sym_1492, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨aux_lem_16406 D,
    aux_lem_9774 aux_lem_7788 (Nat.one_le_pow _ _ (by omega)), (aux_iff_lem_845.2 t.1).2⟩) t
  exact p x x' (aux_lem_22194 t.1) aux_sym_1492 (z _ (aux_lem_29261 aux_sym_1323 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def AuxNs5941 : Prop := auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 48)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → AuxNs5263 D T y → ∃ α, AuxNs2478 D ((X + T + 2) ^ c) α ∧ aux_sym_995 D (1 / T) (aux_sym_816 α y₀) y
theorem AuxNs5941.aux_sym_6542 : AuxNs5941  → auxDef_6945  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine aux_sym_4729.aux_sym_10314.aux_sym_2678.aux_sym_4208 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AuxNs5941.coe : Coe (AuxNs5941 ) (auxDef_6945 ) := ⟨AuxNs5941.aux_sym_6542⟩
theorem aux_lem_28286 (gp : auxDef_144) (nm : AuxNs3008) (aux_sym_6342 : AuxNs5179) : AuxNs5941 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := aux_sym_6342 D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + c₂ * W ^ 2) ^ c₁ := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y aux_sym_8380 aux_sym_5344 => ?_⟩
  have m := b.2.2.2.1 _ C.aux_sym_10990.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y aux_sym_5344.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ aux_lem_18024 aux_sym_5344 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem aux_lem_6138 (aux_sym_5862 : AuxNs1582) (aux_sym_10648 : AuxNs5941) : AuxNs3148 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := aux_sym_5862 n, aux_sym_10648 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, aux_sym_5344, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) aux_sym_5344
  exact ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (aux_lem_22194 aux_sym_5344.1) q⟩
theorem aux_lem_8553 (aux_sym_5862 : AuxNs1582) (aux_sym_10648 : AuxNs5941) (aux_sym_3546 : AuxNs1788) (aux_sym_3217 : AuxNs5313) : AuxNs3214 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_step_17870, h5⟩ := aux_sym_5862 n, aux_sym_10648 D₀ y₀ t₀ C n, aux_sym_3546 n, aux_sym_3217 D₀ y₀ t₀ C n, aux_lem_1117 n
  obtain ⟨c, hc⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_step_17870)) ^ c₃ := .aux_decl_157 <| show aux_sym_5800 _ from by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, aux_sym_5344, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) aux_sym_5344
  obtain ⟨-, aux_sym_5270, -, aux_sym_5336⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, aux_sym_5336, -, aux_sym_5555⟩ := aux_sym_5336 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have aux_sym_5471 : X + 2 ≤ X + Y + k + 2 := by omega
  have aux_sym_8380 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := aux_lem_9774 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (aux_decl_695 a.1), mul_one]
  obtain ⟨aux_sym_7635, -, aux_sym_4725⟩ := aux_sym_5555 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_step_17870
  obtain ⟨x', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_step_17870) (fun _ => α * t 0 * α⁻¹)
    (aux_sym_816 α (aux_sym_816 ι y₀)) (by omega) (fun _ => ⟨aux_sym_7635, aux_lem_9774 aux_sym_4725 (by omega), by rw [← aux_eq_lem_8987 _ α, e, aux_eq_lem_8987, aux_sym_5336]⟩)
    (aux_lem_18024 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (aux_lem_18024 aux_sym_5270 (Nat.pow_le_pow_left aux_sym_5471 _))) (by omega))
  exact p _ x' q (aux_lem_29683 aux_sym_1492 aux_sym_8380 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a' (by omega)⟩, e⟩ (aux_sym_4257 0)
    (aux_lem_29261 aux_sym_1323 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : auxDef_10560) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs3008) (aux_sym_4473 : AuxNs2640) (aux_sym_4293 : AuxNs3929) (dec : AuxNs5200) (aux_sym_10973 : AuxNs5355) (aux_sym_8905 : AuxNs2434)
include cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905
theorem aux_lem_8309 (gp : auxDef_144) (aux_sym_6342 : AuxNs5179) : AuxNs3148 := aux_lem_6138 (aux_lem_27834 cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905) (aux_lem_28286 gp nm aux_sym_6342)
theorem aux_lem_24836 (gp : auxDef_144) (aux_sym_6342 : AuxNs5179) (aux_sym_3546 : AuxNs1788) (aux_sym_3217 : AuxNs5313) : AuxNs3214 := aux_lem_8553 (aux_lem_27834 cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905) (aux_lem_28286 gp nm aux_sym_6342) aux_sym_3546 aux_sym_3217
end
end aux_sym_6671.aux_sym_6529.V
