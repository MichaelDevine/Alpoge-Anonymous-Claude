import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq39

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29 auxDef_6)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem of_complex_lem_357 (h0 : auxDef_6) {κ : Type} [Fintype κ] {k : aux_sym_7288.AuxStruct297} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : aux_sym_9152 k x) (ne : x ≠ 0) :
    aux_sym_9507 (aux_sym_638 x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem le_of_complex_lem_30 (h0 : auxDef_6) (h1 : AuxNs474) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : aux_sym_7288.AuxStruct297} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : aux_sym_9152 k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    aux_sym_9507 y ∧ complexDef_631 y ≤ complexDef_631 (aux_sym_638 x) ∧ aux_sym_9152 k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = aux_sym_638 x (f a, f b) := fun a b => by rw [aux_sym_638, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (aux_lem_17471 fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (of_complex_lem_357 h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem finrank_card_le_lem_2 {I : Type} [Fintype I] (k : aux_sym_7288.AuxStruct297) [FiniteDimensional ℚ k] {P : I → aux_sym_7288.AuxStruct297 → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : aux_sym_7288.AuxStruct297, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : aux_sym_7288.AuxStruct297, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : aux_sym_7288.AuxStruct297, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, aux_sym_1247, aux_sym_2187⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (aux_sym_2187 i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul aux_sym_1247 (d a)

theorem of_finrank_lem_5 (h0 : auxDef_6) (aux_sym_2616 : aux_sym_2859.aux_sym_10335) {M : ℕ} {k : aux_sym_7288.AuxStruct297} {τ : aux_sym_3628 g} (hk : AuxStruct101 M k τ) (ne : aux_sym_9136 M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : complexDef_631 (aux_sym_9136 M τ) ≤ X) : AuxNs211 M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have aux_sym_3129 : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := aux_sym_2616 k _ _ aux_sym_3129
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, aux_sym_3129, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / aux_sym_9136 M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem aux_lem_12508 {M : ℕ} (M0 : 0 < M) {τ : aux_sym_3628 g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ C) (P x) :
    ∃ a, ‖aux_sym_7320.auxDef_4665 τ x‖ ≤ Real.exp (C + t) * ‖aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖aux_sym_347 M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [aux_lem_30961] at a1 a2
  rw [aux_decl_224, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : aux_sym_6975 g → ℤ) = 0 from rfl, aux_eq_lem_9178] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem aux_eq_lem_16023 (v : aux_sym_2832.aux_sym_8656 g r ℝ) (j : Fin r) : (v *ᵥ fun i => (aux_sym_317 (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [aux_sym_317, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem of_matrix_lem_315 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : AuxNs4273 U X) (le : X ≤ Y) : AuxNs4273 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem aux_lem_4195 : auxDef_735 := by
  intro ⟨f, aux_sym_2616, _, aux_sym_2765, _, b, _⟩ h0 h1 n1 aux_sym_10871 aux_sym_7739 pt dg aux_sym_1168 aux_sym_4847 gp c1 g c c0
  refine aux_lem_6749 (aux_lem_9112 (aux_lem_9112 (aux_sym_4847 g c c0) (gp g)) (aux_lem_9112 (b.2.2.1 g c c0) (f.aux_sym_6730 g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, aux_sym_4847⟩, C, gp⟩, ⟨C₀, C0, lo⟩, aux_sym_3185, -⟩ r
  obtain ⟨m, e₂, aux_sym_7739⟩ := aux_sym_7739 (aux_sym_6975 g)
  obtain ⟨e₃, dg⟩ := dg (aux_sym_6975 g)
  obtain ⟨e₄, aux_sym_1168⟩ := aux_sym_1168 (aux_sym_6975 g) M (m * r) aux_sym_3185 M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (aux_sym_6975 g) M aux_sym_3185 M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (aux_sym_6975 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : aux_sym_207 fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst aux_sym_5944 hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, aux_sym_6589, _⟩ ⟨_, aux_sym_3939, aux_sym_10749, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace aux_sym_5944 := congrFun aux_sym_5944 X
  replace he := he X
  beta_reduce at hp hδ hβ aux_sym_5944 he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have aux_sym_1112 : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ aux_sym_3185
  have d := aux_lem_29330 f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N aux_sym_3759 aux_sym_6544 y => aux_lem_30961 N _ y ▸ (b.1 g N aux_sym_3759 aux_sym_6544 _ hr.1).1 y
  simp only [aux_lem_30961] at co
  have z0 : ∀ v : aux_sym_2832.aux_sym_8656 g r ℝ, v *ᵥ aux_sym_529 0 = 0 := fun v => by simp [show aux_sym_529 (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have aux_sym_7014 : ∀ (v : aux_sym_2832.aux_sym_8656 g r ℝ) j, v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]
  have nu : aux_sym_9136 M (aux_sym_358 T) = aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 (aux_sym_358 T)) M 0 := funext fun a => by
    rw [aux_eq_lem_16537 (aux_lem_29330 f) hr.1]
    simp [aux_decl_224, aux_sym_1065, aux_sym_165, aux_eq_lem_14222]
  have s0 := le_of_complex_lem_30 h0 h1 rk (ne M M0 aux_sym_1112 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have aux_sym_7160 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [aux_eq_lem_16023] at aux_sym_7160
  have s1 := fun j => le_of_complex_lem_30 h0 h1 rk (ne M M0 aux_sym_1112 ((aux_sym_4028 T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (AuxNs6879.aux_ne_zero_lem_866 _) (aux_sym_7160 j)
  clear co aux_sym_7160 b aux_sym_2765 hT rk
  generalize aux_sym_358 T = τ at *
  generalize aux_sym_4028 T = v at *
  have hk : AuxStruct101 M k τ := ⟨hr.1, aux_sym_3939, aux_sym_10749, fun a b => by rw [aux_sym_177, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have aux_sym_2679 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, 𝔩, hl, aux_sym_9087⟩ := aux_sym_4847 τ k _ hr hk (of_finrank_lem_5 h0 aux_sym_2616 hk (nu ▸ ne M M0 aux_sym_1112 0) dX (nu ▸ s0.2.1.trans hX))
  clear aux_sym_4847
  have aux_sym_5409 : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := aux_sym_7739 _ _ p T'.aux_sym_5331 d.1 (Nat.cast_nonneg _) (aux_lem_30828 aux_sym_5404 aux_sym_5409)
  clear aux_sym_7739
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_step_40238 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : aux_sym_1148 (aux_sym_7320.auxDef_4665 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [aux_sym_2859.aux_sym_8482, aux_sym_53]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (aux_sym_10871.2 g τ hr.1) (a1 l).1 M0 aux_sym_1112
  have aux_sym_3759 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, aux_sym_1247, d2, r2⟩ := finrank_card_le_lem_2 k₁ (b := β) (P := fun (i : Fin (m * r)) K => aux_sym_9152 K (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (aux_sym_345 (aux_sym_4933 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (aux_sym_3759 i.divNat)
    obtain ⟨K₁, _, u1, aux_sym_2778, aux_sym_3055⟩ := finrank_le_lem_22 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := aux_sym_3759 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, aux_sym_8753, aux_sym_2416, y2⟩ := dg _ _ _ K₁ _ _ T' (aux_sym_3759 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, aux_sym_10939, aux_sym_9490, h_step_28263⟩ := dg _ _ _ K₂ _ _ T' (aux_sym_3759 _) fun σ hσ => G K₂ (u1.trans aux_sym_8753) σ hσ 0
    rw [aux_sym_7014] at y2
    rw [z0] at h_step_28263
    refine ⟨K₃, inferInstance, aux_sym_9490.trans ((Nat.mul_le_mul_right _ (aux_sym_2416.trans (Nat.mul_le_mul_right _ aux_sym_3055))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (aux_sym_10939 (aux_sym_8753 aux_sym_2778)) (fun a b => aux_sym_10939 (y2 a b)) h_step_28263 a b)⟩
    have := h_step_40238 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, aux_sym_6544, -, aux_sym_1186⟩ := n1 _ _ _ g T' (aux_sym_7320.aux_decl_328 g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ complexDef_631 (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (complexDef_631 (aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have aux_sym_5578 : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := aux_sym_1168 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (aux_sym_345 (aux_sym_4933 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (aux_sym_7320.aux_decl_328 g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => aux_sym_5578 p (by omega) ((abs_neg _).trans_le ((aux_sym_8407 i j).trans aux_sym_5409))) s0.1 (aux_sym_5578 X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have aux_sym_1323 := (aux_sym_1186 _ ((aux_sym_6544 _).2 (s1 i.modNat).1)).1 _ (aux_sym_3759 i.divNat) (dvd_mul_left _ _)
      have aux_sym_1492 := (aux_sym_1186 _ ((aux_sym_6544 _).2 s0.1)).1 _ (aux_sym_3759 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 aux_sym_1323.1 aux_sym_1492.1).imp_right fun h => aux_sym_5578 (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (aux_sym_6975 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (aux_sym_6975 g))
      push_cast
      linarith [aux_sym_1323.2, aux_sym_1492.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (aux_lem_12508 M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (aux_sym_5578 (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (aux_sym_6691.trans aux_sym_5409) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ aux_sym_1247 r2)
  obtain ⟨q, v₀, U, q0, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := c1 τ hr.1 v (fun l => aux_sym_4933 (A l)) D ((Z + 2) ^ e₄ + δ) aux_sym_6589 (fun l => ⟨(a1 l).1.1,
    (h_step_40238 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have aux_sym_9551 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, aux_lem_30828 aux_sym_9087 (aux_sym_5409.trans aux_sym_9551), aux_lem_30828 aux_sym_5404 (aux_sym_5409.trans aux_sym_9551), q0, aux_sym_2778.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), of_matrix_lem_315 h_step_28263 he, aux_sym_9215⟩

end aux_sym_2832.aux_sym_2594
