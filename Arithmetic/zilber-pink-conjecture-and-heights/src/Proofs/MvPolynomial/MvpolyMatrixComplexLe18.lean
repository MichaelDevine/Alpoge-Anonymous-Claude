import Proofs.MvPolynomial.MvpolyPolyComplexLe9
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace aux_sym_4729.aux_sym_6445.AuxNs2714
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial
open aux_sym_10278.J (aux_lem_6526 aux_sym_5190)
variable {D : AuxStruct54} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10261 : auxDef_369) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2)

theorem AuxNs76 (g : AuxStruct114 F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((aux_le_lem_6523 (by omega) B).trans (g.le B))
theorem aux_sym_9982 (g : AuxStruct114 F) (s : aux_sym_2788 D B) (m : AuxNs34 M B) : M ^ D.n ^ 2 ≤ F B :=
  have : aux_sym_2733 (aux_sym_4813 s.1) M 0 := ⟨m.2.2⟩
  have : aux_sym_2733 (aux_sym_4813 s.1) D.n 0 := ⟨s.2.1.1⟩
  AuxNs76 g (aux_le_lem_3231 s.1 _)
include lv
theorem aux_sym_4091 (g : AuxStruct114 F) (q : aux_sym_2117 F D R) (b : R ≤ B) (m : AuxNs34 M B) (l : k ≤ F B) {u} (h : D.AuxStruct153 M k u) :
    (∀ y, aux_sym_1951 D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.aux_sym_4091 (F B) (b.trans (aux_sym_10656 g B)) _ k l u (aux_lem_5725 (aux_sym_5190 lv m.1) (aux_sym_9982 g (aux_sym_9924 q.sd b) m)) (aux_lem_6526 h)
include aux_sym_10261 it ho
theorem aux_sym_6207 {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒞 : aux_sym_3583 D.n ℝ → Prop} (p : 0 < M) (z : aux_sym_6058 Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : AuxStruct23.aux_sym_7418 D M η w) (m : ∀ i, D.AuxStruct153 M (w * j) (f · i)) (d : aux_sym_9049 D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.AuxStruct153 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ aux_sym_1633 Z (η y) ∧ aux_sym_1633 Z (f y)) : aux_sym_3715 D (aux_sym_1701 (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨AuxStruct23.mem_of_complex_lem_118 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ h_step_6593 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ h_step_23458 h_step_31902 using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P aux_sym_918 aux_sym_3199 using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨l.1⟩
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨l.2.1⟩
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, aux_sym_8737 ℂ (aux_sym_4813 z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact h_step_31902 y i⟩
  have aux_sym_7769 : aux_sym_7604 (A 1 Z) fun c : Unit × (κ → aux_sym_5412 (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : aux_sym_5412 (Fin r) j // Finsupp.weight 1 (aux_sym_1403 μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (aux_sym_9551 (c.2 i)) * u y i' = eval (x y) (aux_sym_9551 (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (aux_sym_9551 (c.2 i₀)) ≠ 0 := aux_lem_3209 z
  have cc : aux_decl_368 ℂ (κ → aux_sym_5412 (Fin r) j → ℂ) ≤ A 1 Z := aux_le_lem_3231 z _
  have e0 : ∀ y i, eval (x y) (aux_sym_9551 fun μ : aux_sym_5412 (Fin r) j => (P i).coeff (aux_sym_1403 μ)) = σ y ^ j * f y i := fun y i => by
    rw [coeff_eq_of_mvpoly_lem_9 (aux_sym_918 i).totalDegree_le, hx, hom (aux_sym_918 i), ← aux_sym_3199 i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, aux_sym_10146⟩, aux_sym_10046⟩ := (AuxNs366.aux_lem_6471 Unit _ (A 1 Z) ((aux_sym_10768 z).aux_sym_8675 1) (Nat.zero_le _) cc _ aux_sym_7769 () () (fun i μ => (P i).coeff (aux_sym_1403 μ))
    ⟨fun i μ => by_contra fun n => μ.2 (aux_sym_918 i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (h_step_6593 _)) n₀)⟩).1
  rw [aux_eq_lem_9196] at aux_sym_10046
  have al : auxDef_6426 ℂ (A 1 (A 3 Z)) c := AuxNs366.aux_sym_8548.1 Unit _ _ ((aux_sym_10768 z).aux_sym_8675 3) (Nat.zero_le _) (cc.trans (aux_le_lem_6523 (by omega) Z)) _ _ (·.elim) aux_sym_10046
  rw [aux_eq_lem_9196] at al
  have hm : ∀ i, (aux_sym_9551 (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range aux_sym_1403 := by_contra fun q => n (coeff_eq_zero_lem_10 _ q)
    exact by_contra fun q => n ((coeff_eq_lem_174 _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (aux_sym_9551 (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := complex_eq_lem_124 lv aux_sym_10261 it ho (a := fun y i => eval (η y) (aux_sym_9551 (c i))) (aux_sym_5190 lv p) (fun i => ⟨aux_lem_6526 (fa i), aux_lem_6526 (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (aux_sym_9551 (c i)) * f y i' - eval (η y) (aux_sym_9551 (c i')) * f y i)
      ⟨(AuxStruct23.aux_sym_5355 D).sub_mem ((AuxStruct23.aux_sym_5355 D).mul_mem (fa i).1 (m i').1) ((AuxStruct23.aux_sym_5355 D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (h_step_6593 ⟨y, e⟩)) (h_step_23458 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => aux_sym_10146 (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => aux_sym_9551 (c i), inv_ne_zero t0, fun i => ⟨hm i, (of_card_lem_56 (fun μ => al (i, μ, ())) ((aux_le_lem_3231 z _).trans (aux_le_lem_6523 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem aux_lem_24864 (g : AuxStruct114 F) : complexCardDef_9 F := fun D R q B b M w r η j κ _ f m l u v aux_sym_4243 d v' => by
  have z : aux_sym_6058 B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (aux_sym_10656 g _).trans (aux_sym_10656 g _)
  have a' := a.trans (aux_sym_10656 g _)
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨le_trans (by omega) l⟩
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨le_trans (by omega) l⟩
  exact (aux_sym_6207 lv aux_sym_10261 it ho m.1 (le_trans z a') (by omega) u.2 aux_sym_4243 d (fun k e _ => aux_sym_4091 lv g q b m (e.trans (AuxNs76 g (aux_le_lem_3231 z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      aux_lem_7231 h (((aux_le_lem_6523 (by omega) _).trans (g.le _)).trans (aux_lem_14776 g (j := 4) (k := 9) (by omega) B))

end aux_sym_4729.aux_sym_6445.AuxNs2714
