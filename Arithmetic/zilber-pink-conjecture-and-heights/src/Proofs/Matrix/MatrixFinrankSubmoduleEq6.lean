import Proofs.IntermediateField.IntermediateFieldMatrixFinrank11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_9078.aux_sym_3096
open aux_sym_10278 (aux_sym_9701)
variable {D D' : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_4418 (aux_sym_5655 : F.AuxNs5713) {α : aux_sym_3340 D D'} (h : D.Hom D' α) (t : D.AuxNs458 U y) : aux_sym_5784 D'.L (aux_sym_13 (aux_sym_251 D' (U.map α.mulVecLin))) ∧
    (∀ a b, aux_sym_9701 α *ᵥ aux_sym_1028 D.L a b = aux_sym_1028 D'.L (aux_sym_9701 α *ᵥ a) (aux_sym_9701 α *ᵥ b)) ∧ (∀ a ∈ aux_sym_13 U, aux_sym_9701 α *ᵥ a ∈ aux_sym_13 (aux_sym_251 D' (U.map α.mulVecLin))) ∧
    ∀ e, aux_sym_6941 D'.L (aux_sym_13 (aux_sym_251 D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ aux_sym_13 U, (e * aux_sym_9701 α) *ᵥ a = e *ᵥ b := by
  have s := aux_lem_19479 aux_sym_5655 ((aux_lem_6514 h t.1.1).aux_sym_10867 t)
  refine ⟨s, fun a b => ?_, aux_lem_7480 fun a u => eq_of_matrix_lem_336 α a ▸ aux_lem_15541 (aux_le_lem_5559 ⟨a, u, rfl⟩), fun e f b => (f.aux_sym_1139 s b).elim fun c u =>
    u.2 ▸ aux_lem_7480 (V := (aux_sym_13 U).map (e * aux_sym_9701 α).mulVecLin) (aux_lem_22471 fun a v => ⟨_, aux_lem_15541 v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← eq_of_matrix_lem_336, mulVec_mulVec]⟩) c u.1⟩
  rw [aux_sym_1028, aux_sym_1028, aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_9701 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (eq_of_complex_lem_866 (U := ⊤) (fun c _ => ?_) a (Top.U.aux_lem_7321 a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 b, aux_eq_lem_10312 (aux_sym_9701 α *ᵥ b), mulVec_neg, eq_of_matrix_lem_336, aux_sym_10566, aux_sym_10566, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((aux_eq_lem_11993 _ _).symm.trans ((congrArg aux_sym_9701 (h.1 c)).trans (aux_eq_lem_11993 _ _)))
theorem card_of_complex_sum_lem (aux_sym_5655 : F.AuxNs5713) {ι : Type} [Fintype ι] {E : ι → AuxStruct54} {α : ∀ j, aux_sym_3340 D (E j)} {β : ∀ j, aux_sym_3340 (E j) D} {B : ℕ} (t : D.AuxNs458 U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ aux_sym_4528 B (aux_sym_9701 (β j)) ∧ aux_sym_4528 B (aux_sym_9701 (aux_sym_9261 (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : aux_sym_9930 (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      aux_sym_6941 (E j).L (aux_sym_13 (aux_sym_251 _ (U.map (α j).mulVecLin))) e → aux_sym_6941 (E j').L (aux_sym_13 (aux_sym_251 _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ aux_sym_13 U, ψ *ᵥ aux_sym_9701 (α j) *ᵥ a = (e' * aux_sym_9701 (α j')) *ᵥ a) → aux_sym_4528 B ψ) {P} (p : aux_sym_6941 D.L (aux_sym_13 U) P) :
    aux_sym_4528 ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := aux_lem_3347 t.1 ((aux_sym_5655 D U y).2 t).2.1.ge
  have i := fun j => aux_sym_4418 aux_sym_5655 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.aux_decl_456
  have v := fun j e f d => aux_decl_130 s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (complex_eq_lem_42 D) (mul_eq_one_comm.1 (complex_eq_lem_42 _))
  have n0 : ∀ j (e : aux_sym_5046 (E j).n ℂ), e * aux_sym_9701 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_complex_lem_866 (B := 0) (fun c u => by rw [eq_of_matrix_lem_336, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, aux_sym_9701 (β j) * ∑ e ∈ T j, e * aux_sym_9701 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := eq_of_complex_lem_866 (A := ∑ j, aux_sym_9701 (β j) * aux_sym_9701 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_336, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, aux_sym_8244, m, m', m1, aux_sym_1112, aux_sym_9946⟩ := v j e ((t1 j e).1 u) d
  have aux_sym_10718 : aux_sym_4528 ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine sum_mem_of_complex_finset_lem_24 (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (sum_mem_of_complex_finset_lem_24 (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * aux_sym_9701 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact complex_lem_295.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, aux_sym_8244, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((aux_sym_10718.mul (h j).2.2).mul (aux_sym_10718.aux_sym_79.mul (aux_lem_28457 (aux_sym_9261 D.L ℤ)))).aux_decl_448 m1 aux_sym_9946).le (Nat.mul_le_mul_left _ aux_sym_1112)

theorem aux_lem_19898 (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (fd : F.auxDef_4529) (aux_sym_2616 : aux_sym_10335)
    (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (pc : aux_sym_5976) (sp : auxDef_11408) (aux_sym_10448 : aux_sym_5618) (p0 : normDef_19) (t1 : AuxNs475) (aux_sym_8421 : aux_sym_3388) (on : aux_sym_2281.auxDef_3747) (S : aux_sym_10109) :
    auxDef_1151 S := fun X ty aux_sym_5344 r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := aux_sym_240 X aux_sym_10256 aux_sym_5791 aux_sym_5655 sp on D
  choose 𝒰 c₁ u1 aux_sym_8753 aux_sym_10939 using fun j => (a1 j).2.2.elim fun U₀ u => aux_sym_1319 X ty aux_sym_5344 r1 aux_sym_3555 aux_sym_2767 lv aux_sym_10256 aux_sym_5655 aux_sym_6849 fd aux_sym_10448 p0 t1 aux_sym_8421 (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => aux_sym_105 (D := D) pa aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (aux_sym_8753 p.1) (aux_sym_8753 p.2)
  choose c₃ h_step_45198 using fun j => aux_exists_lem_211 (β j)
  choose c₄ h_step_16111 using fun j => aux_exists_lem_211 (aux_sym_9261 (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, aux_sym_8407⟩ : aux_sym_5800 fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, aux_sym_6691⟩ : aux_sym_5800 fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans aux_sym_9368)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (aux_sym_9368.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have aux_sym_6281 : ∀ U, AuxNs5436 D U y → aux_sym_10920 D y U → ∃ N ≤ Z ^ c, D.AuxNs313 U N := fun U ex m => by
    choose γ g1 g2 using fun j => aux_sym_10939 j y k η U Z (Z ^ (n + 1)) i h ex aux_sym_7014 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have aux_sym_8244 : ∀ j, (¬ ∀ a ∈ U, (aux_sym_5088 (γ j) * α j) *ᵥ a = 0) → AuxNs236 S U y (𝒰 j) (aux_sym_5088 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((aux_sym_8619 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have aux_sym_10718 : n ≤ Z ^ e := le_add_self.trans (aux_sym_8407 Z aux_sym_619)
    refine (aux_lem_23574 ex.1.1 (aux_lem_3347 ex.1.1 ((aux_sym_5655 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (card_of_complex_sum_lem aux_sym_5655 (n := n) (B := Z ^ e)
      (α := fun j => aux_sym_5088 (γ j) * α j) (β := fun j => β j * aux_sym_5088 (γ j)⁻¹) ex.1 (fun j => ⟨aux_lem_4254 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_step_16111 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, aux_lem_692] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (aux_sym_619.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (aux_sym_8244 j d) (aux_sym_8244 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (aux_sym_8407 Z aux_sym_619)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (aux_sym_6691 Z aux_sym_619), u.2⟩
    rw [aux_eq_lem_11993, show aux_sym_9701 (aux_sym_5088 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_step_45198 j).mul (aux_lem_28457 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, aux_sym_6544⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.AuxNs313 U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aux_lem_11929 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, aux_sym_3314⟩ := split aux_sym_10256 aux_sym_5791 aux_sym_5655 ex.1 ex.2.1 d
    obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_6281 V (aux_lem_3925 ex v1.1.1 le_sup_left) v1
    obtain ⟨N', aux_sym_1186, aux_sym_9071⟩ := ih V' aux_sym_3314 (aux_lem_3925 ex v2 aux_sym_3314.le)
    exact ⟨N' * N, (Nat.mul_le_mul aux_sym_1186 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt aux_sym_3314)),
      aux_lem_26717 (aux_lem_296 aux_sym_6544 aux_sym_9071.1) (mul_comm N N' ▸ aux_lem_296 aux_sym_9071 aux_sym_6544.1) ((aux_sym_5655 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, aux_sym_6544, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg aux_sym_2634 _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end aux_sym_6671.aux_sym_2639.R
