import Proofs.Matrix.MatrixDetSubmoduleEq44
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up aux_sym_4059)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}

theorem aux_lem_31527 (δ δ' : aux_sym_9078.aux_sym_5458 g) {σ : aux_sym_3628 g} (h : σ ∈ aux_sym_5808 g) : aux_sym_9078.aux_sym_47 (δ * δ').1 σ = aux_sym_9078.aux_sym_47 δ.1 (aux_sym_9078.aux_sym_47 δ'.1 σ) := by
  obtain ⟨l1, aux_sym_1247, -, aux_sym_3490⟩ := aux_lem_15994 g
  rw [l1, l1, l1, ← ((aux_sym_3490 _ (aux_sym_1247 δ').1).2 σ h).2.2 _ (aux_sym_1247 δ).1, ← aux_sym_9078.aux_sym_7320.T.aux_sym_2869, Submonoid.coe_mul]
theorem aux_lem_28096 (σ : aux_sym_3628 g) : aux_sym_9078.aux_sym_47 (1 : aux_sym_9078.aux_sym_5458 g).1 σ = σ := by
  rw [(aux_lem_15994 g).1, Submonoid.coe_one, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_9282, ((aux_lem_15994 g).2.2.1 σ).1]
theorem aux_sym_6825 (γ γ' : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (γ * γ') y = aux_sym_47 γ (aux_sym_47 γ' y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_4990 γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem aux_lem_255 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 1 y = y := (congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)
theorem aux_decl_416 (a : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D 3).1 γ).1 a).1
theorem aux_eq_lem_16018 (a : γ ∈ D.aux_sym_5807 3) (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D (aux_sym_47 γ y) (aux_sym_47 γ v) = aux_sym_8639 D y v :=
  A.Is.aux_sym_8639 (m := D.mem) (m' := D.mem) ⟨(aux_eq_lem_10532 γ).1, aux_eq_lem_13218 (aux_decl_416 a)⟩ y v
theorem aux_mem_lem_172 (a : γ ∈ D.aux_sym_5807 3) (c : aux_sym_3395 γ * l = l * aux_sym_3395 γ) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 l) := by
  refine ⟨(aux_decl_416 a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg aux_sym_4062 c
  rw [aux_eq_lem_15563, aux_eq_lem_15563, show aux_sym_4062 (aux_sym_3395 γ) = aux_sym_7426 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [aux_sym_47, mulVec_mulVec, show aux_sym_1372 l * _ = _ from this.symm, ← mulVec_mulVec, show aux_sym_4062 l *ᵥ y = y from hy.2]
theorem aux_lem_15042 (a : γ ∈ D.aux_sym_5807 3) {Z : ℕ} (h : AuxNs5263 D Z y) : AuxNs5263 D Z (aux_sym_47 γ y) := ⟨(aux_decl_416 a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * aux_sym_8639 D _ (aux_sym_3459 _) at this ⊢
  rwa [← aux_eq_lem_16018 a, aux_sym_47, aux_sym_47, ← aux_eq_lem_7753, e] at this⟩
def aux_sym_7730 (h : aux_sym_8690 D l r τ B q) (N : ℕ) : Subgroup (aux_sym_5527 D.n × aux_sym_9078.aux_sym_5458 g) where
  carrier := {a | a.1 ∈ D.aux_sym_5807 3 ∧ aux_sym_9078.AuxNs1940 N a.2.1 1 ∧ aux_sym_3395 a.1 * l = l * aux_sym_3395 a.1 ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), τ (aux_sym_47 a.1 y) = aux_sym_9078.aux_sym_47 a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, aux_sym_4059.2 rfl, show aux_sym_7426 ℚ 1 * l = l * aux_sym_7426 ℚ 1 by rw [aux_eq_lem_9070, one_mul, mul_one],
    fun y _ => (congrArg τ (aux_lem_255 y)).trans (aux_lem_28096 _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, aux_sym_6438⟩ ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ => ⟨mul_mem a1 aux_sym_8407, aux_sym_4059.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [aux_sym_4059.1 a2, aux_sym_4059.1 aux_sym_6691, ← map_mul, one_mul])), show aux_sym_7426 ℚ (a.1 * b.1) * l = l * aux_sym_7426 ℚ (a.1 * b.1) from
      (aux_eq_lem_4990 (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 aux_sym_5404, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, aux_sym_6825, aux_sym_6438 _ (aux_mem_lem_172 aux_sym_8407 aux_sym_5404 hy), aux_sym_9087 y hy, aux_lem_31527 _ _ (aux_sym_178 h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, aux_sym_6438⟩ => by
    have c : aux_sym_3395 a.1⁻¹ * l = l * aux_sym_3395 a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : aux_sym_3395 a.1 * aux_sym_3395 a.1⁻¹ = 1 ∧ aux_sym_3395 a.1⁻¹ * aux_sym_3395 a.1 = 1 := aux_eq_lem_10532 a.1
      linear_combination (norm := noncomm_ring) e2 * l * aux_sym_3395 a.1⁻¹ - aux_sym_3395 a.1⁻¹ * a3 * aux_sym_3395 a.1⁻¹ - aux_sym_3395 a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, aux_sym_4059.2 ?_, c, fun y hy => ?_⟩
    · rw [← aux_sym_9078.aux_sym_7320.T.aux_lem_84 a.2, map_mul, aux_sym_4059.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := aux_mem_lem_172 (inv_mem a1) c hy
      have := aux_sym_6438 _ f
      rw [← aux_sym_6825, mul_inv_cancel, aux_lem_255] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← aux_lem_31527 _ _ (aux_sym_178 h f), inv_mul_cancel, aux_lem_28096]

theorem aux_sym_204 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := aux_sym_9078.aux_sym_7320.T.aux_decl_297 P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem aux_sym_373 (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_10678 : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have aux_sym_9368 : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have aux_sym_2778 : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (aux_sym_5684 aux_sym_9368 (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (aux_sym_5684 aux_sym_9368 (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [aux_decl_287 aux_sym_9368 (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [aux_decl_287 aux_sym_9368 (k + 1), aux_decl_287 aux_sym_9368 (k + 1 + 1), aux_decl_287 aux_sym_9368 (k + 1 + 1 + 1), x1 k]
theorem aux_sym_485 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_4711 : auxDef_4082) (aux_sym_5344 : auxDef_5048) : auxDef_9595 := fun n g q => by
  obtain ⟨c, aux_sym_4982⟩ := aux_sym_4982 aux_sym_3555 aux_sym_4711 n g q
  obtain ⟨c₁, aux_sym_5344⟩ := aux_sym_5344 n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 aux_sym_5336 h l1 N aux_sym_3759 => ?_⟩
  have fx : ∀ v, aux_sym_1372 l *ᵥ v = v := fun v => by rw [l1, show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec]
  have cm : ∀ γ, aux_sym_3395 γ * l = l * aux_sym_3395 γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, aux_sym_5944, -⟩ := aux_sym_5344 D B n1 s1 aux_sym_5336 B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨aux_sym_10665.P.aux_sym_4150, fx _⟩
  obtain ⟨m, V, R, z, aux_sym_4982⟩ := aux_sym_4982 D l r τ B n1 s1 aux_sym_5336 h
  obtain ⟨⟨t, -, t2, -, aux_sym_8421⟩, aux_sym_4982⟩ := aux_sym_4982 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := aux_sym_4982 y hy aux_sym_5944
  choose _ δ hδ using fun a : D.aux_sym_5807 3 => aux_sym_4982 _ (aux_mem_lem_172 a.2 (cm _) hy) (aux_lem_15042 a.2 aux_sym_5944)
  obtain ⟨ζ, Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := h.aux_sym_5619
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixDef_73 '' Z)
  choose W aux_sym_3055 aux_sym_2416 using f1
  have hs := (Submodule.span ℝ (matrixDef_73 '' Z)).finrank_le
  have zc : ∀ k, ζ * matrixDef_73 (W k) = matrixDef_73 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (aux_eq_lem_13430 _ _).symm.trans ((congrArg matrixDef_73 ((aux_sym_619 A' a').2.2.1 _ (aux_sym_3055 k))).trans (aux_eq_lem_13430 _ _))) ζ aux_sym_7014).eq
  rw [← f2, ← funext aux_sym_2416] at aux_sym_7014
  clear aux_sym_2416 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (matrixDef_73 '' Z)) = s at hs W aux_sym_3055 aux_sym_7014 zc
  let d : D.aux_sym_5807 3 → Option (Fin D.n ⊕ Fin s) → AuxNs196 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => aux_sym_8374 R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (aux_sym_5527 D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ aux_sym_7730 h N := ⟨(aux_sym_7730 h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.aux_sym_5807 3 → AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ := fun a => LinearMap.mulRight ℝ (matrixDef_73 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (matrixDef_73 (u.elim (fun i => aux_sym_8374 R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (matrixDef_73 (u.elim (fun i => aux_sym_8374 R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg matrixDef_73 (congrFun e (some u))
      simp only [d, Option.elim, aux_eq_lem_13430] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) aux_sym_7014
    have aux_sym_7858 : ∀ x, φ a (aux_sym_3178 r (aux_sym_47 a x)) = φ b (aux_sym_3178 r (aux_sym_47 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := sum_eq_lem_505 P x
      simp only [aux_sym_47, mulVec_sum, mulVec_smul, map_sum, map_smul, ← aux_eq_lem_7753]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), aux_sym_4059.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← aux_sym_9078.aux_sym_7320.T.aux_lem_84 (δ a), Submonoid.coe_mul, map_mul, map_mul, aux_sym_4059.1 (show aux_sym_9078.AuxNs1940 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := aux_mem_lem_172 a.2 (cm _) (aux_mem_lem_172 (inv_mem b.2) (cm _) hx)
    have := aux_sym_7858 (aux_sym_47 b.1⁻¹ x)
    rw [← aux_sym_6825 b.1, mul_inv_cancel, aux_lem_255] at this
    rw [aux_lem_31527 _ _ (aux_sym_178 h hx), ← (aux_lem_18853 g).2.1 (aux_sym_9078.AuxNs6879.aux_eq_lem_1907 aux_lem_15994 (δ a) (aux_sym_178 h f)).1 (aux_sym_9078.AuxNs6879.aux_eq_lem_1907 aux_lem_15994 (δ b) (aux_sym_178 h hx)).1 (by
      rw [aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 _ (aux_sym_178 h f), aux_sym_9078.aux_sym_7320.T.aux_eq_lem_16387 aux_lem_15994 _ (aux_sym_178 h hx), (aux_sym_2634 _ f).2, (aux_sym_2634 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, aux_eq_lem_11820, aux_eq_lem_11820, this]), ← aux_lem_31527 _ _ (aux_sym_178 h f), inv_mul_cancel, aux_lem_28096, aux_sym_6825]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_sym_204 (ι := Option (Fin D.n ⊕ Fin s) × aux_sym_6975 g × aux_sym_6975 g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := aux_mem_lem_172 a.2 (cm _) hy
    push_cast at t t2 aux_sym_8421 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 aux_sym_8421 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, aux_sym_2941 (matrixDef_73 A) → aux_sym_225 (aux_sym_822 (τ (aux_sym_47 a y))) (matrixDef_73 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (aux_le_lem_7554 t (by
        have := (hδ a).hA _ s i j
        rw [← aux_eq_lem_13430, ← aux_eq_lem_13430] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := z.aux_sym_225 h f (fx (aux_sym_3459 (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show aux_sym_8639 D (aux_sym_47 a y) (aux_sym_3459 (a.1.1 *ᵥ P.1ᵀ i)) = aux_sym_8639 D y (aux_sym_3459 (P.1ᵀ i)) by rw [aux_eq_lem_7753]; exact aux_eq_lem_16018 a.2 y _] at aux_sym_6691
      exact k _ aux_sym_8407 (aux_sym_6691.trans ((aux_le_lem_395 t (aux_sym_8421.trans_eq (pow_one T).symm) (aux_le_lem_395 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (aux_le_lem_5219 hy.1 _)) (mul_nonneg (sq_nonneg _) (aux_le_lem_5219 hy.1 _))).trans (aux_sym_5684 t (by omega))))
    · have aux_sym_8407 := aux_iff_lem_1934.2 (aux_sym_619 _ (aux_sym_3055 i)).2.1
      refine k _ aux_sym_8407 ((aux_eq_lem_7106 (aux_sym_178 h f) aux_sym_8407 ?_).trans_le (le_trans (by exact_mod_cast (aux_sym_619 _ (aux_sym_3055 i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(aux_sym_2634 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (aux_sym_619 _ (aux_sym_3055 i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace aux_sym_4725 := aux_sym_4725.trans (aux_sym_373 B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at aux_sym_4725 ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, aux_sym_7635, aux_sym_4725⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩

end aux_sym_6671.aux_sym_10278.R
