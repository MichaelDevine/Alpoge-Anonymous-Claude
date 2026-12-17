import Proofs.Matrix.MatrixDetSubmoduleEq29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.Ab
open Matrix
open L (aux_sym_10576 aux_sym_7426 aux_lem_8125)
open aux_sym_7836 (aux_sym_10647 aux_sym_3395)
open W (aux_sym_816 AuxNs79 auxDef_194)
open aux_sym_2639 (AuxNs5727 auxDef_150 AuxNs3273 aux_sym_4818 aux_sym_235 aux_sym_98 aux_decl_816 aux_decl_267 complexSumDef_51 auxDef_11254 auxDef_5943)
open aux_sym_10665 (auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {M N d d' : ℕ} {x y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {a g : aux_sym_5566 D.n} {γ : aux_sym_5527 D.n}
  {Ξ h_step_14826 : Set (aux_sym_3583 D.n ℝ)} {δ : aux_sym_5566 D.n × aux_sym_5566 D.n}
variable (cn : auxDef_10560)
include cn
variable (up : auxDef_11254) (aux_sym_4243 : auxDef_5943) {w r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D 3 w z Δ) (lv : AuxNs5727 D Γ M)
include up aux_sym_4243 E lv
section
variable (n : D.aux_sym_5787 U x) (pr : D.aux_sym_5355 U x < aux_sym_3558 D.L D.y₀) (dg : aux_sym_4818 D (D.aux_sym_5807 3) U x d)
include n pr dg
end
omit E lv
theorem aux_lem_17176 [aux_sym_4729.T.Sc] (fx : aux_sym_6671.aux_sym_2639.T.complexSumDef_51) : aux_sym_6671.aux_sym_6929.T.complexFinsetCardDef_5 := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | aux_sym_3759
  · exact aux_lem_29909 aux_lem_9753 (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have aux_sym_838 : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ aux_sym_4831 (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => aux_sym_1032 (D.aux_sym_5807 (3 * N ^ 2)) (D.aux_sym_179 (aux_decl_816 (aux_decl_102 (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.aux_sym_7570 (aux_decl_816 (aux_decl_102 (δ i))) (x i) ∧ aux_sym_4818 D (D.aux_sym_5807 3) (aux_decl_816 (aux_decl_102 (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => aux_decl_102 (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨aux_sym_2672 (h1 _ g t).1, (h1 _ g t).2, v.1⟩, aux_sym_2672 (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (aux_sym_10111 (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, auxDef_150 D Γ {y | ∃ δ, aux_sym_4831 δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ aux_sym_816 g⁻¹.1 '' D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := aux_sym_3750 cn m aux_sym_3759
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, aux_sym_4831 δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (aux_sym_2672 (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (aux_sym_2672 (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine aux_lem_29909 (card_mem_of_finset_lem_2 ((t ×ˢ t).filter fun δ => aux_sym_4831 δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ aux_sym_816 g⁻¹.1 '' D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have aux_sym_10648 := L.aux_lem_4423 (d2 0).1
    refine aux_lem_29909 (aux_sym_10276 cn up aux_sym_4243 E lv aux_sym_10648 (aux_lem_241 E.pos.1 (aux_sym_2672 (h1 _ _ u₀).1) (h _ _ u₀).2.1 aux_sym_10648 fun _ a => aux_lem_10803.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨aux_sym_2672 (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ aux_sym_838 (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, aux_sym_2778, y2⟩ := v.2.ge ((aux_iff_lem_1432 f).2 ⟨m, f⟩)
    have := ((aux_iff_lem_1432 f).1 aux_sym_2778).2.aux_sym_4629 (aux_sym_9587 γ)
    rw [aux_eq_lem_9582, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (aux_sym_3583 D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ aux_sym_4831 δ x ∧ (𝒢 δ).Nonempty) ∧
      aux_sym_1032 (D.aux_sym_5807 (3 * N ^ 2)) (D.aux_sym_179 (aux_decl_816 (aux_decl_102 δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 aux_sym_9368 using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (aux_sym_3583 D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((aux_sym_9368 _ (v i)).symm.trans (e.trans (aux_sym_9368 _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((aux_sym_4243 D).1 _).aux_sym_2745 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((aux_iff_lem_1432 (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine aux_lem_29909 (card_mem_of_finset_lem_2 fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : aux_sym_4831 δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (aux_sym_9368 _ v).le ⟨1, one_mem _, _, (aux_iff_lem_1432 (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (aux_sym_10665.P.aux_sym_324 _).symm⟩
  have := ((aux_iff_lem_1432 f).1 b).2.aux_sym_4629 (aux_sym_9587 γ)
  rw [aux_eq_lem_9582, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, aux_sym_10111 (dvd_mul_right _ _) a, rfl⟩, _,
    (aux_iff_lem_1432 this).2 ⟨aux_eq_lem_9582 γ x ▸ aux_sym_9938 a m, f.aux_sym_4629 _⟩, by rw [_root_.mul_inv_rev, aux_eq_lem_8987, aux_eq_lem_9037]⟩
end aux_sym_6671.aux_sym_6929.Ab
