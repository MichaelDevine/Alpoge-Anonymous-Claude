import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe13
import Proofs.MvPolynomial.MvpolyPolyMatrixIff11
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_6529.AuxNs5161 AuxNs4961
open W (aux_sym_5458 auxDef_194 aux_decl_190 aux_sym_816)

variable {D : AuxStruct54}

theorem aux_eq_lem_12700 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (1 : aux_sym_5527 D.n) y = y := by
  simp [aux_sym_47, Matrix.map_one]
theorem aux_eq_lem_7936 (a b : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (a * b) y = aux_sym_47 a (aux_sym_47 b y) := by
  rw [← aux_sym_6759, aux_eq_lem_7136, aux_eq_lem_8987, aux_sym_6759, aux_sym_6759]
theorem aux_mem_lem_1788 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) {y : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) : aux_sym_47 γ y ∈ D.X :=
  aux_sym_6759 γ y ▸ (aux_sym_2279 h).2.2.2 y m
theorem aux_eq_lem_3753 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) {U : aux_sym_5898 D.n} (h : D.aux_sym_1508 U = ⊥) :
    D.aux_sym_1508 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : aux_sym_5898 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem aux_lem_13219 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 3) {x : aux_sym_3583 D.n ℝ} (c : D.aux_sym_3590 x) : D.aux_sym_3590 (aux_sym_47 γ x) := by
  have a := aux_sym_2279 h
  obtain ⟨-, -, -, m, -⟩ := aux_lem_25332 D D (aux_sym_3395 γ) _ x a (aux_lem_4423 (aux_lem_32166 c.1))
  refine ⟨aux_mem_lem_1788 h c.1, ?_⟩
  rw [← aux_sym_6759]
  change D.aux_sym_1508 (D.aux_decl_364 (aux_sym_4062 (aux_sym_3395 γ) *ᵥ x)) = ⊥
  rw [m]
  exact aux_eq_lem_3753 a c.2
theorem det_le_lem_16 {B : ℕ} (aux_sym_8675 : aux_sym_6058 B) (z : AuxNs4961.aux_sym_1601 D B) : (aux_sym_9261 D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (aux_le_lem_670 z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (aux_sym_9261 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((aux_sym_9261 D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have aux_sym_3389 : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := aux_sym_255 aux_sym_8675 aux_sym_3389 aux_sym_3389
  have aux_sym_1112 : D.n * (B * B) ≤ A 2 B := aux_sym_255 aux_sym_8675 (up n1) m1
  have aux_sym_9946 : D.n * (D.n * (B * B)) ≤ A 3 B := aux_sym_255 aux_sym_8675 (up n1) aux_sym_1112
  have aux_sym_2364 : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := aux_sym_9569 aux_sym_8675 aux_sym_9946 (up n1)
  have aux_sym_9157 : D.n.factorial ≤ A 4 B := up (aux_sym_3081 aux_sym_8675 n1)
  have aux_sym_4065 := aux_sym_255 aux_sym_8675 aux_sym_9157 aux_sym_2364
  exact (Nat.add_le_add_right h' 1).trans (ad aux_sym_8675 aux_sym_4065 (aux_sym_2745 aux_sym_8675 (by decide)))
theorem det_lem_64 : W.aux_sym_8415 D D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 1) ((aux_sym_9261 D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [aux_sym_816] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem of_det_lem_10 {F : ℕ → ℕ} (g : AuxStruct114 F) {B k c : ℕ} (aux_sym_8675 : aux_sym_6058 B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (aux_sym_9261 D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : aux_sym_5527 D.n} {w : aux_sym_3583 D.n ℝ}
    (st : aux_sym_4990 ((D.n * F B + 1) ^ B) t)
    (al : auxDef_6426 ℝ (F (((aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : auxDef_6426 ℝ (aux_sym_8270 F B) (aux_sym_47 t w) := by
  have aux_sym_6110 : aux_sym_6058 (F B) := aux_sym_8675.trans (aux_sym_10656 g B)
  have a1 : (aux_sym_9261 D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad aux_sym_8675 hX (aux_sym_151 le_rfl)
  have a2 : (aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad aux_sym_8675 a1 (aux_sym_151 hk)
  have a3 : (aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad aux_sym_8675 a2 (aux_sym_2745 aux_sym_8675 (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have aux_sym_6438 : ((aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad aux_sym_6110 (aux_sym_9569 aux_sym_6110 a3 hc) (aux_sym_151 (aux_sym_10656 g B))
  have aux_sym_6135 : F (((aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up aux_sym_6438 (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := aux_sym_255 aux_sym_6110 (hn.trans (aux_sym_10656 g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad aux_sym_6110 s1 (aux_sym_2745 aux_sym_6110 (by decide))
  have aux_sym_7098 : (D.n * F B + 1) ^ B ≤ A 3 (F B) := aux_sym_9569 aux_sym_6110 s2 (aux_sym_151 (aux_sym_10656 g B))
  have aux_sym_9858 : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up aux_sym_7098 (by decide : 3 ≤ 9)).trans (g.le _)).trans (aux_sym_10656 g _)
  have aux_sym_9925 : aux_sym_6058 (F (F (F B))) := (aux_sym_6110.trans (aux_sym_10656 g _)).trans (aux_sym_10656 g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans aux_sym_9925
  have fin : A 1 (F (F (F B))) ≤ aux_sym_8270 F B := aux_sym_249 g (i := 3) (j := 1) le_rfl
  intro j
  change aux_sym_1701 (aux_sym_8270 F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), aux_sym_1701 (AuxNs924.aux_sym_9569^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    AuxNs924.aux_lem_24486 (AuxNs924.aux_lem_17504 ((st j.1 l).1.trans (by exact_mod_cast aux_sym_9858)) (by omega)) (AuxNs924.aux_sym_8505 (al (l, ())) aux_sym_6135) K2
  have hs := AuxNs924.sum_mem_of_card_lem_2 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((aux_sym_10656 g B).trans ((aux_sym_10656 g _).trans (aux_sym_10656 g _)))).trans (AuxNs924.aux_sym_2349 4 _)) hm
  exact AuxNs924.aux_sym_8505 hs (by rw [← Function.iterate_add_apply]; exact (AuxNs924.aux_le_lem_5047 aux_sym_9925).trans fin)
theorem aux_lem_2852 : auxDef_3386 := fun cos F g red aux_sym_4051 dim aux_sym_4091 D R s aux_sym_10448 => by
  have e0 : ∀ B, F B ≤ aux_sym_8270 F B := fun B => aux_le_lem_6760 g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have aux_sym_1795 := aux_lem_30134 s hB
    have aux_sym_8675 : aux_sym_6058 B := aux_sym_1795.1
    obtain ⟨c, hc, e⟩ := dim D B aux_sym_1795 aux_sym_10448
    have h := e D 1 _ Γ B k n (fun i y => f y i) aux_sym_10448 le_rfl det_lem_64 lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have aux_sym_6110 : aux_sym_6058 (F B) := aux_sym_8675.trans (aux_sym_10656 g B)
    have x0 : (aux_sym_9261 D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad aux_sym_8675 (det_le_lem_16 aux_sym_8675 (aux_lem_13301 aux_sym_1795)) (aux_sym_2745 aux_sym_8675 (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((aux_sym_9261 D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := aux_sym_9569 aux_sym_6110 x0 hc
    exact (aux_sym_255 aux_sym_6110 p1 (aux_sym_151 (aux_sym_10656 g B))).trans (aux_le_lem_6760 g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have aux_sym_1795 := aux_lem_30134 s hB
    have aux_sym_8675 : aux_sym_6058 B := aux_sym_1795.1
    obtain ⟨c, hc, e⟩ := aux_sym_4091 D.n B aux_sym_8675 aux_sym_1795.2.1.1
    refine e D _ le_rfl aux_sym_10448 det_lem_64.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have h_step_48776 : R ≤ ((aux_sym_9261 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := aux_sym_4051 D _ y (aux_lem_30134 s h_step_48776) (aux_sym_6529.aux_sym_7990.aux_lem_29261 sp le_self_add)
    have gen := (red D B aux_sym_1795).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans aux_sym_8675)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have aux_sym_4298 : y ∈ D.X := sp.1.1
    have aux_sym_10236 : aux_sym_47 t (aux_sym_47 γ y) ∈ D.X := aux_mem_lem_1788 ht (aux_mem_lem_1788 hγ aux_sym_4298)
    have ye : y = aux_sym_47 (γ⁻¹ * t⁻¹) (aux_sym_47 t (aux_sym_47 γ y)) := by
      rw [← aux_eq_lem_7936, ← aux_eq_lem_7936, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, aux_eq_lem_12700]
    have aux_sym_4403 := (aux_iff_lem_1079.1 sec).2 _ hδ _ aux_sym_10236
    rw [ye, aux_sym_4403, hf _ ⟨aux_lem_13219 ht cm, of_det_lem_10 g aux_sym_8675 aux_sym_1795.2.1.1 hk hc (det_le_lem_16 aux_sym_8675 (aux_lem_13301 aux_sym_1795)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (aux_lem_30134 s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : aux_sym_5527 D.n, aux_sym_4990 (F B) γ → aux_sym_4990 (aux_sym_8270 F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end aux_sym_4729.AuxNs4685
