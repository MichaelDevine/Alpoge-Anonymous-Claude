import Proofs.Measure.MeasurableMeasureMatrix21
import Proofs.Matrix.MatrixSubmoduleLinearMapMem6
import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.MvPolynomial.MvpolyPolyIdeal51

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262 MeasureTheory RealInnerProductSpace
open W (aux_sym_11009 aux_sym_1372 aux_sym_816 aux_sym_995 AuxNs5263)
open aux_sym_9078.aux_sym_3096.aux_sym_787 (aux_sym_5800)
open H.AuxNs991 (aux_lem_27992)

theorem norm_le_of_prime_finset_lem {D : AuxStruct54} {r : ℕ} [hr : Fact r.Prime] [gp : Fact auxDef_144] (tau : primeCoprimeDef_5) (aux_sym_3463 : auxDef_191) (aux_sym_1539 : auxDef_6171) (sp : W.auxDef_194 D) (aux_sym_3166 : 16 ≤ r) {Z}
    (T : aux_sym_6445 D Z) {ν : aux_sym_5046 D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (aux_sym_6544 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (aux_sym_1186 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (aux_sym_10624 D (t • Z i j)) b) (hu : ∀ α ∈ aux_sym_3254 D r 3, aux_sym_1372 α ∈ aux_sym_11009 D) {y} (hy : y ∈ D.X)
    (h : auxDef_10724 D) {c c' V R E W : ℕ} (aux_sym_2778 : aux_sym_8639 D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : auxDef_10724 D, aux_decl_452 D y (g.1 *ᵥ y) ≤ c ^ 2 → AuxNs231 (D.aux_sym_6532 y) R g.1 ∧ AuxNs231 (D.aux_sym_6532 y) R g⁻¹.1)
    (aux_sym_4711 : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.aux_sym_5807 3, γ ≠ 1 → 1 ≤ W * aux_decl_452 D x (aux_sym_47 γ x)) {p : ℕ → aux_sym_3583 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ i, 0 < m i ∧ aux_sym_995 D 1 (aux_sym_47 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, aux_sym_995 D 1 y (p i) → m i ≤ {γ ∈ D.aux_sym_5807 3 | aux_sym_995 D c (aux_sym_47 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ aux_sym_3254 D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖aux_decl_38 ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, aux_sym_8639 D (h.1 *ᵥ y) ((aux_sym_1372 α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * aux_sym_8639 D y v := by
  letI : MeasurableSpace (auxDef_10724 D) := borel _
  haveI : BorelSpace (auxDef_10724 D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := aux_lem_15822 (aux_sym_10142 hy).2
  have aux_sym_2639 : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have aux_sym_10280 : (2 : ℝ) ≤ E := le_trans (by simp; positivity) aux_sym_2639
  have aux_sym_5432 : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ aux_sym_8639 D y v := fun v => (aux_sym_10142 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → aux_sym_8639 D y (A *ᵥ v) ≤ a ^ 2 * aux_sym_8639 D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : auxDef_10724 D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have aux_sym_5336 : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.aux_sym_1771.comp (continuous_subtype_val.sub continuous_const))))
  have aux_sym_5555 : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' aux_sym_5432).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have aux_sym_3657 : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have aux_sym_5270 : κ 1 ≠ 0 := by rw [hκ, show (1 : auxDef_10724 D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have aux_sym_9236 : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * aux_sym_8639 D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, aux_decl_452] using om _ _ y (aux_sym_5555 g z).le⟩
  have aux_sym_4183 : ∀ (g w x : auxDef_10724 D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → aux_sym_8639 D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * aux_sym_8639 D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, aux_eq_lem_10397, div_eq_mul_one_div]
    exact om _ _ v (hN.aux_sym_3679 (one_div_le_one_div_of_le two_pos aux_sym_10280) (aux_sym_5555 x a) (aux_sym_5555 _ b))
  have fr : ∀ g : auxDef_10724 D, g = 1 ∨ g = h → ∀ γ ∈ subgroupDef_52 D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := aux_sym_4711 (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (aux_sym_7426 ℝ) e).trans aux_eq_lem_9070)))
    rw [mul_assoc g⁻¹] at b
    have u := aux_sym_4183 g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = aux_sym_47 γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left aux_sym_2778 (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (subgroupDef_52 D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (subgroupDef_52 D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ aux_sym_5270, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 aux_sym_5270 (by simpa using e))⟩]
    exact isOpen_ne_fun (aux_sym_5336.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, aux_sym_7955⟩ := le_of_finset_sum_lem_4 Measure.haar hu hy v1 v2 v3
  replace aux_sym_7955 := aux_sym_7955.trans (mul_le_mul_left (aux_decl_89 Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l aux_sym_5432.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj aux_sym_7955
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt aux_sym_9236.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := rep _ Measure.haar (subgroupDef_52 D 3) (subgroupDef_51 D r) (fun j => subgroupDef_52 D (3 * r ^ j)) F κ (aux_sym_5843 dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => aux_sym_10111 (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (aux_ne_zero_lem_1046 (by omega) hu) fd
    (aux_sym_7955.trans_lt fin.lt_top) aux_sym_5336 aux_sym_9236 aux_sym_3657
  have := aux_sym_4293 (subgroupDef_52 D 3)
  have aux_sym_849 : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (aux_sym_7955.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin aux_sym_7955
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (aux_sym_3657 g).1)
      (aux_sym_5336.integrable_of_hasCompactSupport aux_sym_9236) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (aux_sym_9620 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) aux_sym_849
  obtain ⟨a, a1, a2, a3⟩ := aux_iff_lem_506 hu
  obtain ⟨δ, g, d1, d2⟩ := aux_sym_4646 tau aux_sym_3463 aux_sym_1539 sp aux_sym_3166 T n1 aux_sym_6544 aux_sym_1186 a a2 Q (by simpa only [a3] using aux_sym_1323) aux_sym_1492 aux_sym_4257 (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((aux_sym_9620 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have aux_sym_8407 := (aux_sym_9620 1).2.2.1 (fr 1 (.inl rfl))
      have aux_sym_6691 := (aux_sym_9620 h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ aux_sym_849.ne' ((aux_sym_9620 h).2.1.trans (aux_sym_9620 1).2.1.symm)] at aux_sym_6691
      have aux_sym_5404 : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have aux_sym_9087 : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right aux_sym_5404 (mul_pos aux_sym_9087 aux_sym_9087), mul_le_mul_of_nonneg_right s1 aux_sym_9087.le])
  obtain ⟨γ, m, γ', m', x, x1, aux_sym_9368⟩ := ((aux_sym_9620 1).2.2.2 h).1 δ d1
  have z : ∀ ε : subgroupDef_51 D r, ε.1 ∈ subgroupDef_52 D 3 → ‖aux_decl_38 ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show aux_decl_38 ℚ_[r] (aux_sym_3395 γ) = aux_sym_364 ℚ_[r] γ.1 from aux_eq_lem_12512 _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroupDef_51 D r, ε.1 = γ := ⟨⟨γ, aux_sym_5843 dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : subgroupDef_51 D r, ε.1 = γ' := ⟨⟨γ', aux_sym_5843 dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (aux_sym_10648 (z ε m) _).trans ((aux_sym_1545 (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show aux_sym_1372 (a (ε' * δ * ε)) = _ from a1 _]
  exact aux_sym_4183 h _ x v x1 (by rwa [mul_one] at aux_sym_9368)

theorem aux_sym_6342 (aux_sym_6806 : aux_sym_8323) (gp : auxDef_144) (num : AuxNs1720) (aux_sym_10937 : auxDef_4082) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (tr : aux_sym_10769) (aux_sym_4243 : auxDef_8510) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_3463 : auxDef_191)
    (aux_sym_1539 : auxDef_6171) (aux_sym_10069 : auxDef_4962) : auxDef_2554 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, aux_sym_6069, aux_sym_3129⟩ := cut.aux_sym_10990
  obtain ⟨r, hr, aux_sym_3166, Z₀, T₀⟩ := prime_le_lem_3 aux_sym_6069
  obtain ⟨aux_sym_10146, aux_sym_10091⟩ := aux_sym_9030 T₀
  obtain ⟨d, aux_sym_5344⟩ := aux_sym_8070 num tr aux_sym_4243 s₀ aux_sym_3129 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, aux_sym_10937⟩ := aux_sym_10937 n
  obtain ⟨aux_sym_10046, aux_sym_10069⟩ := aux_sym_10069 n
  have := Fact.mk gp
  have k := aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_5800.const
  have i := aux_sym_9078.aux_sym_3096.aux_sym_787.aux_sym_5800.aux_decl_6
  have pE := (((k (16 * c1)).mul (aux_lem_27992 c2 (i.add ((k 2).mul (aux_lem_27992 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((aux_lem_27992 (aux_sym_10146 * 4) ((k 4).mul (((k 2).mul (aux_lem_27992 n (aux_lem_27992 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + aux_sym_10046) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + aux_sym_10046) ^ c1)))).add (k 1))))).mul (aux_lem_27992 aux_sym_10046 i)))).mul (aux_lem_27992 aux_sym_10146 i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh aux_sym_4982 => ?_⟩
  obtain ⟨Z', ν, T, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_sym_10091 D ι X b
  replace aux_sym_5344 := aux_sym_5344 D ι X sp le b
  replace aux_sym_10937 := aux_sym_10937 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := aux_sym_10069 D X le sp b.2.2.2.2.1
  have hu := fun α => mem_of_coprime_lem_6 (r := r) (α := α) (by omega) fun α q => aux_sym_9570 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aux_sym_816 ι y₀ = y at aux_sym_5344 aux_sym_4982 ⊢
  have hy := aux_sym_5344.1
  have nn : ∀ v, 0 ≤ aux_sym_8639 D y v := fun v => (aux_sym_10142 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + aux_sym_10046) ^ c1 * E + 1) * (1 + aux_sym_10046) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ aux_sym_10046 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, aux_decl_452 D x' x ≤ aux_sym_10046 ^ 2 → ∀ v, 0 ≤ aux_sym_8639 D x' v → aux_sym_8639 D x v ≤ ((1 + aux_sym_10046) ^ c1 : ℕ) ^ 2 * aux_sym_8639 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg aux_sym_10046, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have aux_sym_4711 : ∀ (Z' : ℕ) x, AuxNs5263 D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.aux_sym_5807 3, γ ≠ 1 →
      1 ≤ W * aux_decl_452 D x (aux_sym_47 γ x) := fun Z' x a l γ m n => (((aux_sym_10937 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((aux_sym_10142 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, aux_sym_6438⟩ := norm_le_of_prime_finset_lem (aux_decl_585 aux_sym_3555 aux_sym_1247) aux_sym_3463 aux_sym_1539 sp aux_sym_3166 T n1 aux_sym_6544 aux_sym_1186 hu hy ⟨h, hh⟩ (c := aux_sym_10046) (V := (X + Z + 2) ^ aux_sym_10046)
    (R := (1 + aux_sym_10046) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (aux_decl_416 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((aux_sym_6806 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [aux_eq_lem_10397] at this
        exact this (nn v)
      exact (aux_sym_4730.aux_sym_5800.aux_eq_lem_6306 (aux_decl_416 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ aux_sym_4711 _ y aux_sym_5344 (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ aux_sym_4711 Z _ aux_sym_4982 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨aux_lem_33483 a1, hu α a1, (of_norm_lem_7 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ aux_sym_10146) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ aux_sym_10146 ≤ (4 * Y) ^ (aux_sym_10146 * 4) * (X + Z + 2) ^ aux_sym_10146 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((aux_sym_9071 g _ a2).trans (by exact_mod_cast this)) 1
  have aux_sym_10280 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (aux_sym_6438 v) aux_sym_8455).trans (mul_assoc _ _ (aux_sym_8639 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end aux_sym_6671.aux_sym_10278.M
