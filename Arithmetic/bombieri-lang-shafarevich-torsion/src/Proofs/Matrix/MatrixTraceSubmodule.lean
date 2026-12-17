import Proofs.IntermediateField.IntermediateFieldPolyMatrix2
import Proofs.Matrix.MatrixTraceSubmoduleLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex aux_sym_2859
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev aux_sym_3555 (N : ℕ) : AuxNs196 g ℤ →+* AuxNs196 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem aux_iff_lem_503 {N : ℕ} {A B : AuxNs196 g ℤ} : aux_sym_9078.AuxNs1940 N A B ↔ aux_sym_3555 N A = aux_sym_3555 N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem aux_sym_7137 {N N' : ℕ} {A B : AuxNs196 g ℤ} (d : N ∣ N') (h : aux_sym_9078.AuxNs1940 N' A B) : aux_sym_9078.AuxNs1940 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem eq_of_complex_lem_463 (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem aux_eq_lem_3940 (E : AuxNs196 g ℤ) (N : ℕ) (a b : aux_sym_6975 g → ℤ) :
    aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [aux_sym_165, aux_sym_53, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← eq_of_complex_lem_463, this, aux_sym_2758, ex]
  congr 2
  push_cast
  ring

theorem aux_eq_lem_9178 (E : AuxNs196 g ℤ) (N : ℕ) (θ : (aux_sym_6975 g → ℝ) → ℂ) : aux_sym_1065 E (aux_sym_53 N 0) θ = θ := by
  ext p
  simp [aux_sym_1065, show aux_sym_53 N (0 : aux_sym_6975 g → ℤ) = 0 from funext fun i => by simp [aux_sym_53], aux_sym_165, aux_sym_2758]

theorem aux_eq_lem_11814 (d : auxDef_7556) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (N : ℕ) (a : aux_sym_6975 g → ℤ) :
    (aux_sym_5344 τ fun i => (a i : ℚ) / N) = auxDef_4665 τ (aux_sym_53 N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [aux_sym_53]

theorem aux_eq_lem_16537 (d : auxDef_7556) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (M : ℕ) (c : aux_sym_6119 g M) :
    aux_sym_9136 M τ c = auxDef_4665 τ (aux_sym_53 M fun i => (c i : ℕ)) := by
  rw [← aux_eq_lem_11814 d h, aux_sym_9136]
  simp

theorem aux_sym_8244 (aux_sym_5655 : AuxNs5713) (aux_sym_4629 : finrankDef_51) (d : auxDef_7556) : aux_sym_8878 := by
  intro g σ τ u N mk aux_sym_3759
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [aux_eq_lem_9178, ← aux_eq_lem_11814 d mk.src, ← aux_eq_lem_11814 d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := aux_sym_4059.1 h2
    have z := aux_lem_30912 (n := 2 * N ^ 2) (by positivity)
    rw [aux_eq_lem_3940, aux_eq_lem_3940, map_zpow₀, h1, eq_of_complex_lem_463, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨h_step_24355, t, aux_sym_741, fr, -, le, -⟩ := (aux_sym_4629 g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : h_step_24355 = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((aux_sym_5655 g h_step_24355 τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact aux_sym_741 N aux_sym_3759

theorem aux_decl_137 (base : auxDef_369) (a1 : auxDef_7294) (aux_sym_6438 : ringHomComplexDef_24) (d : auxDef_7556) (c2 : auxDef_11752) : aux_sym_10825 := by
  intro g
  refine aux_lem_6749 (aux_lem_9112 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨aux_sym_3185, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast aux_lem_30912 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aux_lem_14276 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), eq_of_complex_lem_463] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : aux_sym_9078.AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_step_15108, h⟩ := mk.val
  replace h : ∀ c, σ (aux_sym_9136 M τ c) = κ * aux_sym_9136 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [aux_eq_lem_9178] at p
    rw [aux_eq_lem_16537 d hk.1, aux_eq_lem_16537 d mk.tgt, ← aux_eq_lem_11814 d hk.1, h M _ (by positivity) dvd_rfl, aux_eq_lem_11814 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := aux_sym_4059.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_27, aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 aux_sym_8380 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * aux_sym_9136 M τ c₀ / σ (aux_sym_9136 M τ c₀), div_ne_zero (mul_ne_zero h_step_15108 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [aux_sym_177, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_step_30728 := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (aux_sym_3185.mul_left 2)) (aux_sym_7137 (aux_sym_3185.mul_left 2))
  have aux_sym_5663 : 4 ∣ 2 * M ^ 2 := (aux_sym_3185.pow two_ne_zero).mul_left 2
  have u4 := (aux_iff_lem_503.1 (mk.aux_sym_6375 4 _ (by positivity) aux_sym_5663)).trans (aux_iff_lem_503.1 (aux_sym_7137 aux_sym_5663 u1))
  refine ⟨_, (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk ((aux_sym_6438 g).2 γ τ' mk.tgt h_step_30728), ?_⟩
  simpa only [aux_iff_lem_503, map_mul, u4, map_one, mul_one] using h_step_30728

theorem aux_sym_369 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem aux_lem_27155 {u u' : ℕ → AuxNs196 g ℤ} (aux_sym_6375 : ∀ N N', 0 < N' → N ∣ N' → aux_sym_9078.AuxNs1940 N (u N) (u N'))
    (aux_sym_1850 : ∀ N, 0 < N → aux_sym_9078.AuxNs1940 N (u' N * u N) 1) {ψ : AuxNs196 g ℤ} {φ : AuxNs196 g ℚ} (h : aux_sym_5838 u u (aux_sym_345 ψ) φ) :
    ∃ ψ', aux_sym_345 ψ' = φ ∧ ∀ N, 0 < N → aux_sym_9078.AuxNs1940 N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, aux_sym_1531, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := aux_lem_3805 (hA.trans (aux_sym_7850 D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := aux_iff_lem_503.1 (h D aux_sym_1531)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((aux_iff_lem_503.1 (aux_sym_1850 D aux_sym_1531)).trans (map_one _)))
    have c : aux_sym_3555 D ((D : ℤ) • ψ) = aux_sym_3555 D 0 := aux_iff_lem_503.1 (aux_sym_4059.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using aux_sym_4059.1 (aux_iff_lem_503.2 (show aux_sym_3555 D B = aux_sym_3555 D 0 by
      rw [← mul_one (aux_sym_3555 D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((aux_sym_7850 D m).symm.trans hB), fun N aux_sym_3759 => ?_⟩
  rw [aux_iff_lem_503, map_mul, map_mul, aux_iff_lem_503.1 (aux_sym_6375 N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← aux_iff_lem_503]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem aux_lt_lem_39 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {x : AuxNs196 g ℤ} (c : aux_sym_822 τ * aux_sym_4062 (aux_sym_3395 x) = aux_sym_4062 (aux_sym_3395 x) * aux_sym_822 τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := aux_lem_13115 p p.inv fun h : aux_sym_4062 (aux_sym_3395 x) = 0 => hx (aux_lem_3805 (aux_lem_5426 (h.trans (map_zero (aux_sym_8297.comp aux_sym_1763)).symm)))
  have iq : (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J _ ℝ) := inv_eq_right_inv (by
    rw [aux_sym_9137, neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_822 τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have aux_sym_4775 : aux_sym_4062 (aux_sym_3395 (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [aux_sym_4062, aux_sym_3395, J, one_apply] <;> split_ifs <;> simp
  rw [iq, aux_sym_9137, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (aux_sym_4062 _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_822 τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← aux_sym_4775,
    show (aux_sym_4062 (aux_sym_3395 x))ᵀ = aux_sym_4062 (aux_sym_3395 xᵀ) from rfl, ← aux_eq_lem_15563, ← aux_eq_lem_15563, ← aux_eq_lem_15563, ← aux_eq_lem_7136, ← aux_eq_lem_7136, ← aux_eq_lem_7136, trace_eq_of_matrix_lem_15,
    aux_eq_lem_14840, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem aux_eq_lem_16149 {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem aux_eq_lem_2623 {n : ℕ} {k : ℤ} {u v x x' y y' : AuxNs196 g ℤ} (hk : aux_sym_9078.AuxNs1940 n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (aux_sym_6589 : aux_sym_9078.AuxNs1940 n (v * u) 1) (hx : aux_sym_9078.AuxNs1940 n (u * x) (x' * u)) (hy : aux_sym_9078.AuxNs1940 n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : AuxNs196 g ℤ, ((x.trace : ℤ) : ZMod n) = (aux_sym_3555 n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : AuxNs196 g ℤ, aux_sym_3555 n xᵀ = (aux_sym_3555 n x)ᵀ := fun _ => rfl
  simp only [aux_iff_lem_503, t, r, map_mul, map_zsmul, map_one] at hk aux_sym_6589 hx hy ⊢
  exact aux_sym_369 (by rw [← map_mul, J_squared, map_neg, map_one]) hk aux_sym_6589 hx hy

theorem aux_decl_48 (l1 : AuxNs382) (a3 : auxDef_798) (aux_sym_1305 : aux_sym_849) : AuxNs222 := by
  intro g σ τ u mk h4 N aux_sym_3759 ψ hψ
  obtain ⟨⟨u', -, aux_sym_1850⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (AuxNs196 g ℤ) := ((Subring.centralizer {aux_sym_822 τ}).comap (aux_sym_8297.comp aux_sym_1763)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ aux_sym_822 τ * aux_sym_4062 (aux_sym_3395 x) = aux_sym_4062 (aux_sym_3395 x) * aux_sym_822 τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → aux_sym_9078.AuxNs1940 N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := aux_lem_27155 mk.aux_sym_6375 aux_sym_1850 l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := aux_sym_1305 A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N aux_sym_3759
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact aux_lt_lem_39 l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine aux_eq_lem_16149 fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact aux_eq_lem_2623 hk (aux_sym_1850 n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := aux_sym_4059.1 (aux_iff_lem_503.2 (show aux_sym_3555 4 (ρ x).1 = aux_sym_3555 4 x.1 by
      have := aux_iff_lem_503.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, aux_iff_lem_503.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show aux_sym_4062 (aux_sym_3395 (4 • m)) = 4 • aux_sym_4062 (aux_sym_3395 m) from map_nsmul (aux_sym_8297.comp aux_sym_1763) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end aux_sym_9078.aux_sym_7320
