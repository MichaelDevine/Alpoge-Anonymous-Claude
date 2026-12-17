import Proofs.Padic.PadicMatrixTraceEqZero
import Proofs.MvPolynomial.MvpolyMatrixSubmodule56
import Proofs.Matrix.MatrixDetAlgHomEq5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open Matrix Complex Filter Topology Metric aux_sym_6671.E.AuxNs4262 aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_2962.K
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_4990 aux_eq_lem_10532 aux_eq_lem_9070 aux_lem_25823 aux_lem_31058 aux_lem_8125 aux_lem_25332)
open aux_sym_6671.E (aux_sym_3254 aux_sym_7106 aux_sym_274)
open aux_sym_6671.aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_6671.H (aux_sym_192)
open aux_sym_6671.aux_sym_2902 (aux_sym_3653 aux_sym_995)
open aux_sym_6671.aux_sym_10665 (auxDef_10560 aux_sym_4497)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_9078.F (aux_sym_4243)
variable {l M N N' : ℕ} {D : AuxStruct54} {α β : aux_sym_5046 D.n ℚ} {γ γ' : aux_sym_5527 D.n} {B T W : Set (aux_sym_3583 D.n ℝ)} {g : aux_sym_5046 D.n ℝ} {U : aux_sym_5898 D.n}
  {b y : aux_sym_3583 D.n ℝ}

theorem aux_sym_357 (ir : D.auxDef_5201 B) (m : b ∈ B) (aux_sym_768 : B ⊆ D.X) {𝒞 : Set (Set (aux_sym_3583 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 Y) (h : ∀ f ∈ D.aux_sym_4913, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (aux_sym_10006 D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (aux_iff_lem_658.1 (cl Y (Set.mem_insert _ _))).2 x (aux_sym_768 p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((aux_sym_10006 D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def aux_sym_9845 (T : Set (aux_sym_3583 D.n ℝ)) : Set (aux_sym_3583 D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.aux_sym_4913 | ∀ y ∈ T, f y = 0}, f x = 0}
theorem aux_mem_lem_354 (h : y ∈ D.X) (m : y ∈ T) : y ∈ aux_sym_9845 T := ⟨h, fun _ a => a.2 y m⟩
theorem aux_lem_16525 (h : aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W) (s : T ⊆ W) : aux_sym_9845 T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (aux_iff_lem_658.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem aux_lem_15729 (h : aux_sym_9078.F.aux_sym_223 D.X {f | ∃ k, D.AuxStruct153 N k f} W) : aux_sym_995 D N W := by
  obtain ⟨a, c⟩ := aux_iff_lem_658.1 h
  refine ⟨aux_iff_lem_658.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => aux_mem_lem_2483⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (aux_sym_3705 u (a m)) n
  exact r (aux_eq_zero_lem_156 (Γ := D.aux_sym_5807 N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem aux_lem_11651 (h : B ⊆ D.X) : aux_sym_1032 (D.aux_sym_5807 N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact aux_sym_3705 u (h m)
theorem aux_lem_10414 (u : γ ∈ D.aux_sym_5807 N) (m : y ∈ aux_sym_1032 (D.aux_sym_5807 N) B) : aux_sym_47 γ y ∈ aux_sym_1032 (D.aux_sym_5807 N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, aux_sym_10662]⟩
theorem aux_eq_lem_2304 : (aux_sym_5088 γ * α * aux_sym_5088 γ')⁻¹ = aux_sym_5088 γ'⁻¹ * α⁻¹ * aux_sym_5088 γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (aux_sym_5088 γ)⁻¹ = aux_sym_5088 γ⁻¹ from inv_eq_right_inv (aux_eq_lem_10532 γ).1,
    show (aux_sym_5088 γ')⁻¹ = aux_sym_5088 γ'⁻¹ from inv_eq_right_inv (aux_eq_lem_10532 γ').1]
theorem aux_lem_24188 (γ γ' : aux_sym_5527 D.n) (h : aux_sym_10647 N α) : aux_sym_10647 N (aux_sym_5088 γ * α * aux_sym_5088 γ') := by
  obtain ⟨aux_sym_3759, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : aux_sym_5527 D.n) {A α}, aux_sym_3395 A = (N : ℚ) • α → aux_sym_3395 (γ.1 * A * γ'.1) = (N : ℚ) • (aux_sym_5088 γ * α * aux_sym_5088 γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (aux_sym_7081 _) _ _).trans (congrArg (· * _) (map_mul (aux_sym_7081 _) _ _))
  have z : ∀ γ : aux_sym_5527 D.n, (aux_sym_5088 γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1).ne_zero
  exact ⟨aux_sym_3759, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ aux_eq_lem_2304.symm)⟩
theorem aux_eq_lem_4759 (i : D.AuxNs199 D α) (U : aux_sym_5898 D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (det_lem_54 i), nonsing_inv_mul _ (det_lem_54 i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem aux_lem_27278 (i : D.AuxNs199 D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (aux_eq_lem_4759 i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (aux_eq_lem_4759 i U).2, e]; exact (aux_eq_lem_4759 i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : aux_sym_5046 D.n ℚ_[l]} {j : ℕ}
theorem aux_lem_3655 {A A' : Set (aux_sym_5046 D.n ℚ)} (h : AuxNs1071 (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', aux_sym_5088 γ * α * aux_sym_5088 γ' ∈ A') : AuxNs1071 (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := aux_lem_24188 γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (aux_sym_5088 γ'), show aux_sym_5088 γ' * aux_sym_5088 γ'⁻¹ = 1 from (aux_eq_lem_10532 γ').1, mul_one, ← mul_assoc,
      show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, one_mul] at this
theorem norm_le_lem_246 (h : γ ∈ D.aux_sym_5807 (M * l ^ j)) : ‖aux_decl_38 ℚ_[l] (aux_sym_5088 γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖aux_decl_38 ℚ_[l] (aux_sym_5088 γ)‖ ≤ 1 := by
  have z : ∀ A : aux_sym_5046 D.n ℤ, ‖aux_decl_38 ℚ_[l] (aux_sym_7081 _ A)‖ ≤ 1 := fun A => (aux_sym_10707 zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := aux_lem_29948 (aux_sym_2902.aux_sym_9260 (dvd_mul_left _ M) (aux_sym_8451 h))
  refine ⟨?_, z _⟩
  rw [show aux_sym_5088 γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem aux_mem_lem_1403 (h : γ ∈ D.aux_sym_5807 (M * l ^ j)) (h' : γ' ∈ D.aux_sym_5807 (M * l ^ j)) (a : α ∈ aux_sym_3254 D l M) : aux_sym_5088 γ * α * aux_sym_5088 γ' ∈ aux_sym_3254 D l M :=
  aux_lem_16902 (aux_lem_16902 (aux_mem_lem_1615 (Fact.out : l.Prime).pos (aux_sym_2902.aux_sym_10111 (dvd_mul_right _ _) h)) a)
    (aux_mem_lem_1615 (Fact.out : l.Prime).pos (aux_sym_2902.aux_sym_10111 (dvd_mul_right _ _) h'))
theorem aux_mem_lem_664 (p : aux_sym_360 D ε) (h : γ ∈ D.aux_sym_5807 (M * l ^ (j + 1))) (h' : γ' ∈ D.aux_sym_5807 (M * l ^ (j + 1))) (a : α ∈ auxDef_9089 D M ε) :
    aux_sym_5088 γ * α * aux_sym_5088 γ' ∈ auxDef_9089 D M ε := by
  have e1 := (aux_sym_10707 zero_le_one).2 p.2
  have k : ∀ γ ∈ D.aux_sym_5807 (M * l ^ (j + 1)), ∀ γ' ∈ D.aux_sym_5807 (M * l ^ (j + 1)), ∀ α, aux_sym_8252 1 (ε + (1 - ε) * aux_sym_274 α) →
      aux_sym_8252 1 (ε + (1 - ε) * aux_sym_274 (aux_sym_5088 γ * α * aux_sym_5088 γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, aux_sym_6544⟩ := norm_le_lem_246 h
    obtain ⟨aux_sym_1186, aux_sym_9071⟩ := norm_le_lem_246 (inv_mem h)
    have i : aux_decl_38 ℚ_[l] (aux_sym_5088 γ) * aux_decl_38 ℚ_[l] (aux_sym_5088 γ⁻¹) = 1 := by rw [← map_mul, show aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 from (aux_eq_lem_10532 γ).1, map_one]
    have hm : L.aux_sym_10576 D.L (aux_decl_38 ℚ_[l] (aux_sym_5088 γ)) := of_ring_hom_lem_115 _ (aux_lem_10051 h).2.2.1
    change aux_sym_8252 1 (ε + (1 - ε) * aux_decl_38 ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize aux_decl_38 ℚ_[l] (aux_sym_5088 γ) = G, aux_decl_38 ℚ_[l] (aux_sym_5088 γ⁻¹) = G' at n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 i hm
    have i' := mul_eq_one_comm.1 i
    have c := aux_sym_2962.AuxNs4467.aux_sym_9224.aux_lem_290 (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.aux_decl_130 i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((aux_sym_10648 e1 _).trans aux_sym_1186) ((aux_sym_1545 aux_sym_9071 _).trans
        ((aux_sym_1545 e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) aux_decl_167 j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := norm_le_lem_107 (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (aux_sym_1545 d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * aux_decl_38 ℚ_[l] α * aux_decl_38 ℚ_[l] (aux_sym_5088 γ')) = G * ((ε + (1 - ε) * aux_decl_38 ℚ_[l] α + -ε) * aux_decl_38 ℚ_[l] (aux_sym_5088 γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (aux_sym_10707 zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((aux_sym_1545 aux_sym_6544 _).trans ((aux_sym_10648 (norm_le_lem_246 h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((aux_sym_10707 zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨aux_mem_lem_1403 h h' a.1, k γ h γ' h' α a.2.1, by rw [aux_eq_lem_2304]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem aux_lem_25294 (p : aux_sym_360 D ε) (h : γ ∈ D.aux_sym_5807 (M * l ^ (j + 1))) (m : y ∈ D.X) (a : AuxStruct27 D M ε (aux_sym_47 γ y)) : AuxStruct27 D M ε y :=
  ⟨m, aux_lem_3655 a.2.1 fun α u => ⟨γ, γ⁻¹, aux_mem_lem_664 p h (inv_mem h) u.1, show aux_sym_192 D _ _ = _ by
    rw [aux_lem_29333, aux_lem_29333, aux_eq_lem_7574, aux_eq_lem_7574, aux_sym_3653, show aux_sym_192 D α y = y from u.2]⟩, fun U t n n' => aux_lem_3655 (a.2.2 _
      (aux_eq_lem_7574 γ y ▸ (aux_lem_25332 D D _ U y (aux_lem_10051 h) t.1).2.2.2.2 t) (mt (aux_lem_27278 (aux_lem_10051 h)).1 n) (mt (aux_lem_27278 (aux_lem_10051 h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, aux_mem_lem_664 p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem subset_of_submodule_coprime_lem (c : M.Coprime l) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.aux_sym_5807 (M * l ^ j) ∧ ∀ y ∈ B, aux_sym_47 γ y ∈ B) ∧ A = aux_sym_3395 γ.1 - 1}) :
    ∃ j₀, ∀ i, aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + j₀))) B ⊆ aux_sym_1032 (D.aux_sym_5807 (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.aux_sym_5807 (M * l ^ j) | ∀ y ∈ B, aux_sym_47 γ y ∈ B} ≤ D.aux_sym_5807 (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.PadicMatrixNs.aux_sym_10587 D l _ (le.trans (aux_sym_2902.aux_sym_10111 aux_sym_7414)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (aux_decl_442 (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.aux_sym_5807 (M * l ^ j) | ∀ y ∈ B, aux_sym_47 γ y ∈ B}, ∀ y ∈ aux_sym_1032 (D.aux_sym_5807 (M * l ^ i)) B,
      aux_sym_47 γ y ∈ aux_sym_1032 (D.aux_sym_5807 (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, aux_mem_lem_469 a.1 u, _, a.2 y m, by rw [← aux_sym_10662, ← aux_sym_10662, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [aux_sym_324]
    | mul γ δ _ _ p q => exact fun y m => by rw [aux_sym_10662]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, aux_sym_6612, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_6612.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, aux_sym_10662]
      refine aux_lem_10414 (inv_mem (aux_lem_26490 (pow_mem (le a) _) (aux_sym_2902.aux_lem_1067.2 (congrArg Units.val hr)))) ?_
      clear hr aux_sym_6612
      induction r with
      | zero => rwa [pow_zero, aux_sym_324]
      | succ r ih => rw [pow_succ', aux_sym_10662]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (aux_decl_38 ℚ_[l] (aux_sym_5088 δ)) ⟨(δ.isUnit.map (aux_sym_7081 _)).map _, of_ring_hom_lem_115 _ (aux_lem_10051 u).2.2.1⟩ ((aux_sym_580 e).1
    ((norm_le_lem_246 u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (aux_sym_6612 (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, aux_sym_10662]
  refine aux_lem_10414 ((aux_iff_lem_611 (aux_lem_28807 u) (aux_lem_28807 (le a))).2 (aux_sym_2902.aux_lem_4726 fun p q => ?_)) (st γ a y (aux_mem_lem_2483 m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (aux_sym_2902.aux_lem_30736 (aux_sym_2902.aux_sym_9260 (dvd_mul_right _ _) (aux_sym_8451 (le a)))
    (aux_sym_2902.aux_lem_4726 (aux_sym_2902.aux_sym_9260 (dvd_mul_right _ _) (aux_sym_8451 u))) p q) (aux_sym_3308 (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : auxDef_10560) (c : AuxStruct68 D)
include c
theorem aux_sym_10945 (a : aux_sym_4497 D g) (h : aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W) : aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 {x ∈ D.X | g *ᵥ x ∈ W} :=
  aux_iff_lem_658.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (aux_iff_lem_658.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, aux_mem_lem_987 aux_lem_25823 aux_lem_31058 c a p, fun x u => q _ u.2, r⟩⟩
theorem aux_mem_lem_1063 {T' : Set (aux_sym_3583 D.n ℝ)} (a : aux_sym_4497 D g) (h : ∀ y ∈ T, g *ᵥ y ∈ aux_sym_9845 T') (m : y ∈ aux_sym_9845 T) : g *ᵥ y ∈ aux_sym_9845 T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨aux_mem_lem_987 aux_lem_25823 aux_lem_31058 c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem aux_lem_28671 (h : B ⊆ D.X) : aux_sym_995 D N (aux_sym_9845 (aux_sym_1032 (D.aux_sym_5807 N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact aux_mem_lem_1063 c (aux_lem_27576 cn u) (fun x v => aux_mem_lem_354 (aux_sym_3705 u (aux_lem_11651 h v)) (aux_lem_10414 u v)) m) fun _ => aux_mem_lem_2483⟩
theorem aux_lem_23346 (aux_sym_10256 : F.aux_sym_3740) (h : D.aux_sym_5787 U y) : aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 (D.aux_sym_179 U y) := aux_iff_lem_658.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (aux_sym_10256 D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.aux_sym_4567.aux_eq_lem_9659 h.1
  obtain ⟨C, _, aux_sym_2926, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : aux_sym_3583 D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact aux_sym_10665.P.aux_sym_9876 (aux_mem_lem_987 aux_lem_25823 aux_lem_31058 c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (aux_sym_2926 x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← aux_sym_7103.Q.aux_eq_lem_11382 r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem aux_mem_lem_210 (aux_sym_3759 : 0 < N') (ir : D.auxDef_5201 B) (m : b ∈ B) (aux_sym_768 : B ⊆ D.X) (a : aux_sym_4497 D g) (cl : aux_sym_995 D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ aux_sym_9845 (aux_sym_1032 (D.aux_sym_5807 N) W)) : ∃ γ ∈ D.aux_sym_5807 N, ∀ x ∈ B, aux_sym_47 γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := aux_sym_5990 aux_sym_3759 le_rfl (le_refl (D.aux_sym_5807 N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := aux_sym_357 ir m aux_sym_768 (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | aux_sym_7426 ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => aux_sym_10945 c a (aux_sym_10945 c (aux_lem_27576 cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨aux_mem_lem_987 aux_lem_25823 aux_lem_31058 c a' p, fun y v => z _ (by
        have aux_sym_4298 := aux_lem_11651 (aux_iff_lem_658.1 cl.1).1 v
        obtain ⟨δ, d, w, aux_sym_4542, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ aux_sym_4298, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨aux_sym_4298, cl.2.le ⟨_, inv_mem e, w, aux_sym_4542, (aux_sym_10662 _ _ _).symm.trans (congrArg (aux_sym_47 · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem aux_decl_379 (ch : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (aux_sym_10622 : auxDef_4396) (al : auxDef_9491) (aux_sym_6313 : aux_sym_122) (aux_sym_10730 : H.AuxNs1875.subalgebraComplexEventuallyDef) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713)
    (aux_sym_3939 : F.compactDef_3) (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (ta : primeCoprimeDef_5) (bu : matrixTraceSubmoduleDef) (id : auxDef_9569) : auxDef_691 := by
  intro D l _ M ε s aux_sym_7414 cp d pl y j W ge aux_sym_8367 my aux_sym_10766
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have aux_sym_3759 : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have aux_sym_5246 := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := aux_sym_10261 D _ (aux_sym_3759 _) aux_sym_5246
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 hB
  have aux_sym_10622 := aux_sym_10622 D _ _ θ 𝒯 (aux_sym_3759 _) aux_sym_5246 hB
  have aux_sym_3954 := aux_lem_15729 aux_sym_8367.1
  have h_step_53111 := (aux_iff_lem_658.1 aux_sym_3954.1).1
  have up : ∀ Y, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) Y → aux_sym_9078.F.aux_sym_223 D.X {f | ∃ k, D.AuxStruct153 (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, aux_decl_80 G.aux_sym_8744 G.aux_sym_5355.2.2 p⟩
  have hW : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W := ⟨(aux_sym_10622 W).2 aux_sym_3954, aux_sym_8367.2.1, fun Y Z p q => aux_sym_8367.2.2 Y Z (up Y p) (up Z q)⟩
  have aux_sym_5928 : ∀ h ∈ aux_sym_4243 θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨h_step_53111 m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (aux_sym_3583 D.n ℝ)} {N}, B ⊆ T → aux_sym_1032 (D.aux_sym_5807 N) B ⊆ aux_sym_1032 (D.aux_sym_5807 N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.auxDef_5201 B → b ∈ B → B ⊆ W → ∀ α : aux_sym_5046 D.n ℚ, (∃ j' W', aux_sym_8288 D (M * l ^ (j + 1 + j')) W' ∧
      aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1))) W' = W ∧ aux_sym_192 D α '' W' ⊆ W) → ∃ γ ∈ D.aux_sym_5807 (M * l ^ (j + 1)), ∀ x ∈ B, aux_sym_192 D (α * aux_sym_5088 γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (aux_mem_lem_210 cn c (aux_sym_3759 _) ir m (le.trans h_step_53111) (aux_lem_963 aux_lem_20394) (aux_lem_15729 p.1) fun x u =>
      Set.mem_of_eq_of_mem (aux_sym_1759 x) (aux_mem_lem_354 (h_step_53111 (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [aux_lem_29333, aux_eq_lem_7574, show aux_sym_4062 1 *ᵥ x = x from aux_sym_1759 x]⟩⟩
  obtain ⟨B, h, U, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, ir, aux_sym_4226, Γ, -, 𝓡, st, aux_sym_2167, aux_sym_1289⟩ := aux_sym_10730 D _ _ θ 𝒯 (aux_sym_3759 _) aux_sym_5246 hB W hW
  obtain ⟨-, -, b, aux_sym_9404, -⟩ := aux_sym_9087 _ aux_sym_5404.choose_spec.1 aux_sym_5404.choose_spec.2
  obtain ⟨t, sub, lc⟩ := aux_sym_4226 b aux_sym_9404
  have aux_sym_768 := aux_sym_8407.trans h_step_53111
  have least : ∀ U' y', B ⊆ D.aux_sym_179 U' y' → D.aux_sym_179 U b ⊆ D.aux_sym_179 U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.AuxNs1875.exp_eq_lem_28 aux_sym_5791 t.1 m
    have := aux_sym_1289 (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [aux_sym_135]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (aux_sym_2167 i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b aux_sym_9404)).2)) b aux_sym_9404 z u 1 (one_mem _)
    rw [aux_sym_324, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.AuxNs199 D α → D.aux_sym_5787 U' y' → (∀ x ∈ B, aux_sym_192 D α x ∈ aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1))) (D.aux_sym_179 U' y')) →
      ∃ γ ∈ D.aux_sym_5807 (M * l ^ (j + 1)), D.aux_sym_179 U b ⊆ aux_sym_192 D (aux_sym_5088 γ * α)⁻¹ '' D.aux_sym_179 U' y' ∧ U ≤ U'.map (aux_sym_5088 γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := aux_sym_357 ir aux_sym_9404 aux_sym_768 ((((aux_sym_3939 D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (aux_sym_192 D α b) 1).inter_right (aux_lem_25823 _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.aux_sym_5807 (M * l ^ (j + 1)), Y = aux_sym_47 γ '' D.aux_sym_179 U' y')).image fun Y => {x ∈ D.X | aux_sym_4062 α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := aux_sym_8248 u n
      exact aux_sym_10945 c (aux_lem_963 i) (q ▸ aux_lem_23346 cn c aux_sym_10256 p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (aux_sym_192 D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (aux_sym_192 D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, aux_sym_4542, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((aux_lem_8125 D _).1 γ).1 u).1, rfl⟩, _, ⟨w, aux_sym_4542, r.symm⟩, q, aux_sym_5080 i (aux_sym_768 p)⟩, γ, u, rfl⟩, rfl⟩,
        aux_sym_768 p, w, aux_sym_4542, r.symm⟩)
    have i' := aux_lem_28435 (aux_lem_10051 (inv_mem u)) i
    obtain ⟨p, q, -⟩ := aux_lem_25332 D D _ U' y' (aux_lem_29732 i') n
    have k := least _ _ fun x v => q.le (let ⟨w, aux_sym_4542, r⟩ := (le v).2; ⟨w, aux_sym_4542, show aux_sym_192 D _ w = x by
      rw [← aux_sym_3653 γ w, r, ← aux_eq_lem_7574, show aux_sym_4062 α *ᵥ x = aux_sym_192 D α x from rfl, ← aux_lem_29333, ← aux_lem_29333, mul_assoc,
        nonsing_inv_mul _ (det_lem_54 i'), aux_sym_1759]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((aux_sym_5655 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, aux_sym_10146, aux_sym_10046, h_step_48969, aux_sym_6327, aux_sym_1403⟩ := aux_sym_6313 D _ _ θ 𝒯 (aux_sym_3759 _) aux_sym_5246 hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := aux_sym_10046 _ aux_sym_10146.choose_spec.1 aux_sym_10146.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ aux_lem_20394 (aux_sym_6327 _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (aux_sym_1759 x) (aux_sym_5928 _ c2 aux_sym_10146 _
      (al D _ _ θ 𝒯 (aux_sym_3759 _) aux_sym_5246 hB _ _ (aux_sym_6327 _ m₁).1.1).1.1 (fun y p q => om (aux_sym_6327 _ m₁).2 (aux_sym_10046 y p q)) (aux_sym_8407 v))
    obtain rfl := (aux_lem_27278 (aux_lem_29732 (aux_lem_28435 (aux_lem_10051 u) aux_lem_20394))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := subset_of_submodule_coprime_lem (B := B₁) cp M0 aux_sym_5246 fun x => by
      obtain ⟨m, a, γ, p, e⟩ := aux_sym_1403 x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans h_step_53111
    have cl := aux_lem_28671 cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ aux_sym_9845 (aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => aux_mem_lem_354 (x1 v) (aux_mem_lem_2483 v)
    refine aux_lem_3655 (mem_of_coprime_lem_2 aux_sym_2926 ta bu id s M0 cp (aux_sym_5246.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => aux_sym_10766 (h_step_53111.antisymm (e.ge.trans (aux_lem_16525 aux_sym_3954.1 ((dp _).trans ((om c1).trans aux_sym_3954.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ h_step_48969 m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := aux_mem_lem_210 cn c (aux_sym_3759 _) h_step_48969 m₁ x1 (aux_lem_963 (aux_lem_28435 (aux_lem_33483 m.1.1) (aux_lem_10051 u))) cl fun x v => aux_sym_5928 _ c2 aux_sym_10146 _
      ((aux_sym_10622 _).2 (aux_lem_28671 cn c (aux_iff_lem_658.1 cl.1).1)) (fun y p q => aux_mem_lem_354 (h_step_53111 p) (om s1 (aux_sym_10046 y p q))) (e x v)
    have un := aux_mem_lem_1403 u' u m.1.1
    replace e' : ∀ x ∈ B₁, aux_sym_192 D (aux_sym_5088 γ' * α * aux_sym_5088 γ) x ∈ aux_sym_9845 (aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, aux_lem_29333, aux_eq_lem_7574]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => aux_mem_lem_1063 c (aux_lem_963 (aux_lem_33483 un)) (fun y p => ?_) v⟩
    generalize aux_sym_5088 γ' * α * aux_sym_5088 γ = β at un e'
    obtain ⟨i, hi⟩ := (aux_decl_442 (l := l) (‖aux_decl_38 ℚ_[l] β‖ * ‖aux_decl_38 ℚ_[l] β⁻¹‖) (pow_pos (aux_sym_6612 (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, aux_sym_4542, rfl⟩ := dp i p
    have uβ := det_lem_54 (aux_lem_33483 un)
    obtain ⟨δ', o', e1⟩ := aux_lem_26672 cp (aux_lem_16902 (aux_lem_16902 un (show aux_sym_5088 δ ∈ aux_sym_3254 D l M from aux_mem_lem_1615 (Fact.out : l.Prime).pos
        (aux_sym_2902.aux_sym_10111 (dvd_mul_right _ _) o))) (aux_lem_7243 un)) (j := j + 1 + j₀) (by
      rw [show aux_decl_38 ℚ_[l] (β * aux_sym_5088 δ * β⁻¹) - 1 = aux_decl_38 ℚ_[l] β * ((aux_decl_38 ℚ_[l] (aux_sym_5088 δ) - 1) * aux_decl_38 ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_le_lem_246 o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w aux_sym_4542, show aux_sym_192 D β _ = _ by
      rw [← aux_eq_lem_7574, ← aux_eq_lem_7574, ← aux_lem_29333, ← aux_lem_29333, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have h_step_35127 := aux_sym_5928 _ aux_sym_6691 aux_sym_5404 _ (al D _ _ θ 𝒯 (aux_sym_3759 _) aux_sym_5246 hB _ _ t.1).1.1 fun y p q => om sub (aux_sym_9087 y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := h_step_35127 my
  replace ge := aux_lem_25294 pl u₀ m₀.1 ge
  have key : ∀ α ∈ auxDef_9089 D M ε, (∃ j' W', aux_sym_8288 D (M * l ^ (j + 1 + j')) W' ∧ aux_sym_1032 (D.aux_sym_5807 (M * l ^ (j + 1))) W' = W ∧
      aux_sym_192 D α '' W' ⊆ W) → ∃ γ' γ, aux_sym_5088 γ' * α * aux_sym_5088 γ ∈ auxDef_9089 D M ε ∧ aux_sym_192 D (aux_sym_5088 γ' * α * aux_sym_5088 γ) y₀ ∈ D.aux_sym_179 U b ∧
        U.map (aux_sym_5088 γ' * α * aux_sym_5088 γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir aux_sym_9404 aux_sym_8407 α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (aux_lem_28435 (aux_lem_33483 m.1) (aux_lem_10051 u)) t.1 fun x v => h_step_35127 (e x v)
    have i := aux_lem_33483 (aux_mem_lem_1403 u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, aux_sym_4542, e⟩ := p m₀
    exact ⟨γ', γ, aux_mem_lem_664 pl u' u m, by rwa [← e, ← aux_lem_29333, mul_nonsing_inv _ (det_lem_54 i), aux_sym_1759],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (aux_eq_lem_4759 i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.aux_sym_179 U b, x = b := fun x v => sub_eq_zero.1 ((L.aux_lem_31391 (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact aux_lem_3655 ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact aux_lem_3655 (ge.2.2 U (((aux_sym_5655 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end aux_sym_6671.aux_sym_2639.aux_sym_8648
