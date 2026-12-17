import Proofs.Padic.PadicMatrixDetEq2
import Proofs.Polynomial.PolyMatrixLinearMapLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.AuxNs165
open aux_sym_9078 (aux_sym_5591)
open aux_sym_6671.aux_sym_10665 (aux_sym_364)

variable {D D' : AuxStruct54} {ι ι' : Type} {Γ : Subgroup (aux_sym_5527 D.n)} {Γ' : Subgroup (aux_sym_5527 D'.n)} {u : aux_sym_3583 D.n ℝ → ι → ℂ} {u' : aux_sym_3583 D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem aux_sym_7313 (c : AuxNs6671 D Γ k u) (r : ℕ) : AuxNs6671 D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ aux_sym_5355 D from (c.aux_sym_5355 p.1).1) (pow_mem (c.aux_sym_5355 p.2).1 r), aux_lem_24731 (c.aux_sym_5355 p.1).2 (aux_lem_18473 (c.aux_sym_5355 p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (aux_lem_3815 (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem exists_of_complex_lem_30 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, AuxNs6671 D (D.aux_sym_5807 3) (k + 1) θ := by
  obtain ⟨k, aux_sym_5270, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_5270
  exact ⟨k, fun i => ⟨B.aux_sym_5811 i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : aux_sym_6649)
include v
theorem aux_lem_32467 {E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) {Δ} (g : subgroupDef_35 e Γ Γ' Δ) (c : AuxNs6671 D Γ k u) (c' : AuxNs6671 D' Γ' k u') :
    AuxNs6671 E Δ k (aux_sym_2838 e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ aux_sym_5355 E from mem_of_complex_lem_82 h v.ch (c.aux_sym_5355 p.1).1) (mem_of_complex_lem_200 h v.ch (c'.aux_sym_5355 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z <;>
    obtain ⟨a, b⟩ := (aux_iff_lem_1557 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [aux_eq_lem_1239, eq_of_complex_lem_867, aux_sym_364, aux_lem_32126, complex_eq_lem_499 h v.ch a b]
    exact (congrArg₂ _ ((c.aux_sym_5355 p.1).2 α i x a) ((c'.aux_sym_5355 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((eq_of_complex_lem_867 u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := aux_sym_1815 e z'
    obtain ⟨a', b'⟩ := (aux_iff_lem_1557 h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [eq_of_complex_lem_867, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (aux_lem_3815 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (aux_lem_3815 (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (aux_eq_lem_1239 _ _ _ _).symm⟩
theorem den (aux_sym_4045 : auxDef_6583) {E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : auxDef_688 e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.aux_sym_5807 3, AuxNs4273 (E.aux_decl_364 (aux_sym_47 γ (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)))) Y → ∀ a, aux_sym_7755 a ∈ D.aux_decl_364 x → ∃ b, (N : ℚ) • φ *ᵥ aux_sym_7755 a = aux_sym_7755 b := by
  obtain ⟨l, aux_sym_4045⟩ := aux_sym_4045 D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (aux_iff_lem_1557 h _ _).2 ⟨i, p.2 x i⟩
  rw [aux_eq_lem_4801 v (aux_mem_lem_1826 v.lv (aux_decl_416 v.lv o)) (y := aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (aux_lem_18236 h v γ).1 o
  have aux_sym_5336 : E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)) ≤ LinearMap.range ((linearMapDef_122 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := aux_le_lem_7911 ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (aux_sym_5035 e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (aux_eq_lem_15649 h _ _ _ _).symm⟩, L.aux_lem_33201.2 fun ψ => ⟨_, (congrArg (aux_sym_5035 e _) (L.eq_of_matrix_linear_map_lem_13 ψ φ x).symm).trans (eq_of_linear_map_lem_25 ψ).symm⟩⟩
  have aux_sym_5555 : ∀ a b, aux_sym_5088 (aux_sym_352 e α β) *ᵥ aux_sym_5035 e a b = aux_sym_5035 e (aux_sym_5088 α *ᵥ a) (aux_sym_5088 β *ᵥ b) := fun a b => by rw [aux_sym_5088, aux_lem_32126, aux_eq_lem_2886]; rfl
  have aux_sym_3657 : ∀ {n} (γ : aux_sym_5527 n) a, aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.aux_eq_lem_10532 γ).2).trans (one_mulVec a))
  have aux_sym_9236 : ∀ b, aux_sym_297 e 0 b ∈ (E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x))).map (aux_sym_5088 (aux_sym_352 e α β)).mulVecLin → b = 0 := fun b ⟨w, aux_sym_3055, aux_sym_2416⟩ => by
    obtain ⟨a, rfl⟩ := aux_sym_5336 aux_sym_3055
    obtain ⟨aux_sym_2778, y2⟩ := (aux_iff_lem_1301 _ _ _ _).1 ((aux_sym_5555 a (φ *ᵥ a)).symm.trans aux_sym_2416)
    rw [← y2, ← aux_sym_3657 α a, aux_sym_2778, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, aux_sym_6544⟩ := aux_sym_4045 _ _ t fun b w _ => aux_sym_9236 b w
  obtain ⟨y, aux_sym_2778⟩ := aux_lem_3240.1 (aux_le_lem_7911 (aux_lem_18702 h (L.aux_lem_32166 z)) w)
  obtain ⟨a', y2⟩ := aux_sym_5336 aux_sym_2778
  obtain ⟨rfl, rfl⟩ : a' = aux_sym_7755 a ∧ φ *ᵥ a' = y := (aux_iff_lem_1301 _ _ _ _).1 y2
  obtain ⟨f, h_step_28263⟩ := aux_sym_6544 (α.1 *ᵥ a) (aux_sym_5088 β *ᵥ φ *ᵥ aux_sym_7755 a) ⟨_, aux_sym_2778, (aux_sym_5555 _ _).trans (congrArg (aux_sym_5035 e · _) (aux_sym_122.aux_eq_lem_11509 _ a).symm)⟩
    fun b w => by simp [aux_sym_9236 b w, aux_decl_12]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← aux_sym_3657 β (φ *ᵥ _), ← mulVec_smul, h_step_28263]
  exact (congrArg _ (aux_sym_122.aux_eq_lem_11509 _ f).symm).trans (funext fun _ => by simp [aux_sym_7755])
theorem aux_sym_5846 (hk : aux_sym_7685) (pc : aux_sym_5976) (aux_sym_10648 : AuxNs6120) (ms : auxDef_2683) (aux_sym_4045 : auxDef_6583) {S : aux_sym_10109} (aux_sym_822 : aux_sym_7375 S) : auxDef_12031 S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := aux_decl_266 D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := exists_of_complex_lem_30 ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := exists_of_complex_lem_30 B'
  obtain ⟨T, t1, t2⟩ := aux_lem_184 ((v.aux_sym_9982 ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := aux_sym_7594 v aux_sym_10648 (aux_sym_4329 v.lv ((v.aux_sym_9982 E).1 3 three_pos)) (aux_lem_32467 v h (aux_lem_18236 h v) (aux_sym_7313 c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ aux_sym_7313 c' k)) ms aux_sym_822
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v aux_sym_4045 h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : aux_sym_4062 α *ᵥ y ∈ AuxStruct54.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((aux_iff_lem_1557 h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (aux_sym_47 t (aux_sym_4062 α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (aux_sym_47 t (aux_sym_4062 α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, aux_sym_8753⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, aux_sym_9368⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, aux_sym_3055, aux_sym_2416⟩ := x1 _ z
    obtain ⟨β, aux_sym_8407, aux_sym_6691, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (auxDef_13783 (S.C D)) (auxDef_13783 (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 aux_sym_3055
    obtain ⟨w', aux_sym_9490, aux_sym_4648⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ aux_sym_3055
    obtain ⟨-, -, aux_sym_10939, aux_sym_1945, -⟩ := (S.C D).wf _ _ _ _ u1
    have aux_sym_4323 : AuxNs6696 w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ aux_sym_3055).2.2.2.1
    have h_step_46098 : AuxNs6696 w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ aux_sym_9490).2.2.2.1
    have aux_sym_6253 : ∀ {α : aux_sym_5046 D.n ℚ}, D.AuxNs199 ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => aux_sym_9398 i.1
    rw [aux_iff_lem_888 aux_sym_1945 aux_sym_4323] at aux_sym_6691
    have cc := (((AuxNs6696.const A).mul aux_sym_1945).mul (.const A')).mul h_step_46098
    have q : aux_sym_41 (fun N => A * u N * A' * w' N) = aux_sym_7848 (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : aux_sym_41 u = aux_sym_7848 β⁻¹ * (aux_sym_41 w * aux_sym_7848 α) := by rw [aux_sym_6691, ← mul_assoc, ← aux_eq_lem_11842, nonsing_inv_mul _ (aux_sym_6253 aux_sym_8407), aux_eq_lem_885, one_mul]
      rw [aux_eq_lem_308, aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, aux_lem_10617, aux_sym_3395, aux_sym_3395, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (aux_sym_7848 α) (aux_sym_7848 α⁻¹), ← aux_eq_lem_11842, mul_nonsing_inv _ (aux_sym_6253 i), aux_eq_lem_885, one_mul, ← aux_eq_lem_308,
        aux_sym_3133 fun N p => aux_lem_21845 (aux_sym_4648 N p), aux_lem_25729, mul_one, aux_eq_lem_11842, Nat.cast_pow, sq]
    obtain ⟨Z, aux_sym_7014⟩ := aux_eq_lem_8362 cc q
    choose G aux_sym_619 using aux_lem_30736 (aux_lem_4726 ((aux_iff_lem_1224 cc (.const Z)).2 (q.trans (aux_sym_7014 ▸ (aux_lem_10617 Z).symm)) _ (pow_pos d0 2))) (aux_sym_6724 aux_sym_8753 aux_sym_6933)
    have aux_sym_2634 : aux_sym_3395 (of G) = α * β⁻¹ := (aux_decl_336 (pow_pos d0 2)).1 (aux_sym_7014 ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (aux_sym_619 i l).symm)
    have aux_sym_6603 : aux_sym_4062 (aux_sym_3395 (of G)) *ᵥ aux_sym_4062 β *ᵥ y = aux_sym_4062 α *ᵥ y := by
      rw [mulVec_mulVec, ← aux_eq_lem_15563, aux_sym_2634, nonsing_inv_mul_cancel_right _ _ (aux_sym_6253 aux_sym_8407)]
    obtain ⟨γ, g1, g2⟩ := (aux_lem_16364 v.lv ⟨_, L', J, j⟩).1 (of G) (show aux_sym_5908 L' (aux_sym_3395 (of G)) from aux_sym_2634 ▸ ⟨((isUnit_iff_isUnit_det _).2 (aux_sym_6253 i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_6253 aux_sym_8407))), fun x => by
        have := aux_sym_8407.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (aux_sym_6253 aux_sym_8407), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (aux_sym_6253 aux_sym_8407), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (aux_sym_6253 aux_sym_8407)]⟩) _ (aux_sym_8407.2.2.2 y m) (aux_sym_6603.symm ▸ z)
    obtain ⟨t, aux_sym_2778, δ, y2, h_step_28263⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 aux_sym_10939)).2.2
    obtain ⟨s', s2, aux_sym_7098⟩ := aux_lem_29024 (aux_sym_9368 _ _ _ aux_sym_3055 aux_sym_2416).2.2 (aux_lem_7253 ((B'.sep _ (aux_sym_9938 v.lv (t1 t aux_sym_2778) z) _ (aux_sym_8407.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← aux_sym_10662, ← h_step_28263]
      exact (AuxStruct23.aux_sym_3653 γ _).symm.trans (congrArg _ ((congrFun (aux_sym_122.aux_eq_lem_9447 γ) _).symm.trans (by rw [aux_sym_5088, g2]; exact aux_sym_6603)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ aux_sym_2778, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have aux_sym_9858 : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have aux_sym_4813 : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (aux_sym_47 t (aux_sym_4062 α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (aux_sym_4062 α *ᵥ y) i) := congrFun aux_sym_7098
    simp only [eq_of_complex_lem_867, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, aux_sym_4813]
    conv_lhs => rw [aux_sym_9858 p.1.1, aux_sym_9858 p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end aux_sym_6671.aux_sym_4230
