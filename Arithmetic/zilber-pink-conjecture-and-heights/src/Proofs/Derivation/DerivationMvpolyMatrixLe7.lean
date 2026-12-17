import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly144
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem aux_lem_23837 {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem aux_lem_22738 {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have aux_sym_838 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) aux_sym_838),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) aux_sym_838⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace AuxStruct249
variable {S : AuxNs2700} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : AuxStruct249 S O C X}
theorem AuxNs149.sum_eq_lem_713 (hD : D.AuxNs149) (δ : D.aux_sym_1806) (h : ∀ o b, δ (D.aux_sym_1797 δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.aux_decl_181 δ χ = δ (D.aux_decl_102 δ (D.aux_decl_322 χ c)) - ∑ o, D.e χ o * D.aux_sym_852 δ o (c o) := by
  rw [hD.sum_eq_lem_308 δ χ hc, map_add, map_sum, aux_decl_181]
  simp only [aux_sym_8893, hD.aux_sym_4350 δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem AuxNs149.aux_sym_8847 (hD : D.AuxNs149) [Nonempty C] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) {ρ : ℕ} (aux_sym_6778 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.aux_sym_1806) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (aux_sym_5952 : ∀ i j, D.aux_sym_1797 (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (h_step_54887 : ∀ o b, D.aux_sym_1797 (δ z) o b ∈ D.k₀) (χ : X) :
    D.aux_decl_181 (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, aux_sym_8122 S (D.aux_decl_322 χ c) ∈ D.K := fun c => aux_sym_10887 (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have aux_sym_3558 : ∀ c, D.aux_decl_102 (δ z) (D.aux_decl_322 χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (aux_sym_3558 c)
  have hφ' : ∀ c, aux_sym_8122 S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ aux_sym_3558 c
  obtain ⟨d, ω, hd, hω⟩ := hD.aux_lem_184 δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => aux_sym_3189 (P c)
  let aux_sym_3429 : (O → C) → aux_sym_5734 S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => aux_sym_5827 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → aux_sym_8122 S (aux_sym_3429 c) = D.aux_decl_181 (δ z) χ := fun c hc => by
    rw [hD.sum_eq_lem_713 _ (fun o b => aux_sym_5653 _ (h_step_54887 o b)) χ hc, map_add, hd, aeval_eq_of_ring_hom_lem, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, aux_sym_852, ← funext (hω z o), ← aux_eq_lem_12172 (aux_sym_8122 S) aux_eq_lem_15406]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 h_step_41160 aux_sym_6778 δ hφ' hd hω
    (Sum.elim (fun p : O × _ => aux_sym_5827 D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact aux_lem_22924 (fun z => aux_sym_8122 S z ∈ D.k₀) hD.aux_sym_2745.1 (fun c => ⟨hD.aux_sym_2745.2 c, inv_mem (hD.aux_sym_2745.2 c)⟩)
          (fun b => (hω z o b).symm ▸ h_step_54887 o b) hD.aux_sym_2745.2 i
      · exact ((aux_sym_8122 S).map_rat_algebraMap q.1).symm ▸ aux_mem_lem_1669 q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (aux_sym_3429 D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → aux_sym_3429 D.c₀ m = aux_sym_3429 c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => eventually_filter_iff_lem_2.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.aux_decl_322 χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => eventually_filter_iff_lem_2.1 (by rw [hφ, map_mul, aux_eq_lem_15406, hd]; rfl)
  have aux_sym_7858 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : aux_sym_5734 S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_filter_iff_lem_2.1 (by rw [hω, aux_sym_5952, apply_ite (aux_sym_8122 S), map_one, map_zero])
  filter_upwards [e1, e2, aux_sym_7858] with m e1 e2 aux_sym_7858
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, aux_sym_7833 v (fun i o e => ω i o e m) (D.aux_sym_425 φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((aux_sym_7858 j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := aux_lem_23837 v H h1 z (h1 z)
  have a2 := aux_lem_23837 v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := aux_lem_23837 v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have aux_sym_6438 := hn c (S.k m) v E
    (fun p : O × _ => aux_sym_5827 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => aux_lem_22924 (fun z : aux_sym_5734 S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_lem_22738 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 aux_sym_6438 (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans aux_sym_5404⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add aux_sym_8407 ((congrArg v (aeval_eq_of_ring_hom_lem (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans aux_sym_6691)

theorem AuxNs149.aux_sym_2577 (hD : D.AuxNs149) [Nonempty C] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) {ρ : ℕ} (aux_sym_6778 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.aux_sym_1806) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (h_step_54887 : ∀ p i, Ω p i = D.aux_sym_1797 (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.aux_decl_102 (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.aux_lem_184 δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, aux_sym_7167⟩ := hD.aux_sym_7167
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → aux_sym_5734 S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.aux_decl_322 χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      aux_sym_8122 S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI aux_sym_8036 c hc => by
    have r1 : ∀ p, (fun i => aux_sym_8122 S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (h_step_54887 p i).symm
    refine ((aux_sym_8122 S).map_det _).trans (matrix_det_eq_of_finrank_lem ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => aux_sym_8122 S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) aux_sym_8036)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => aux_sym_8122 S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((aux_sym_8122 S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : aux_sym_8122 S (rr c (.inr χ) i) = D.aux_decl_102 (δ i) (D.aux_decl_322 χ c) := (map_mul _ _ _).trans (by rw [aux_eq_lem_15406, hd]; rfl)
          rw [Pi.sub_apply, e, hD.sum_eq_lem_308 _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_step_54887, aux_decl_102, aux_sym_7167, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases aux_sym_6544 : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [aux_sym_6544, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have aux_sym_5336 := key I (fun j => (h j).1.2) n1
  have aux_sym_5555 := key I' (fun j => (h j).2.2) aux_sym_6544
  rw [← aux_sym_5336 _ c0, ← aux_sym_5555 _ c0]
  refine hD.use h0 h_step_41160 aux_sym_6778 δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [eventually_filter_iff_lem_5.1 ((aux_sym_5555 _ c0).trans_ne aux_sym_6544),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => eventually_filter_iff_lem_2.1 ((aux_sym_5336 _ c0).trans (aux_sym_5336 c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => eventually_filter_iff_lem_2.1 ((aux_sym_5555 _ c0).trans (aux_sym_5555 c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem AuxNs149.aux_sym_216 (hD : D.AuxNs149) [Nonempty C] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) (aux_sym_3533 : matrixDetSubfieldDef) :
    ∃ δ : D.aux_sym_1806, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.aux_sym_1797 δ o b) = 0) ∧ ∀ χ, δ (D.aux_decl_181 δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := aux_decl_33 (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, aux_sym_3336, aux_sym_7167⟩ := hD.aux_sym_7167
  obtain ⟨Ω, h_step_54887⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.aux_sym_1797 (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.aux_decl_102 (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨aux_sym_3044, hcb⟩ : ∃ aux_sym_3044 : (Fin ρ → S.G) → D.aux_sym_1806, ∀ x a, aux_sym_3044 x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => aux_sym_3244 x δ⟩
  have aux_sym_9003 : ∀ x o b, D.aux_sym_1797 (aux_sym_3044 x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [aux_sym_1797, hcb, dotProduct, h_step_54887, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_6212 : ∀ x χ, D.aux_decl_102 (aux_sym_3044 x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [aux_decl_102, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, aux_sym_3044 x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have aux_sym_2337 : ∀ δ : D.aux_sym_1806, (∀ o b, D.aux_sym_1797 δ o b = 0) → ∀ o c, δ (aux_sym_8122 S (D.x o c)) = 0 := fun δ h o c => by
    simp only [aux_sym_7167, h, mul_zero, Finset.sum_const_zero]
  have aux_sym_4882 : ∀ δ : D.aux_sym_1806, (∀ o c, δ (aux_sym_8122 S (D.x o c)) = 0) → ∀ o b, D.aux_sym_1797 δ o b = 0 := fun δ h o b => by
    simp only [aux_sym_1797, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact aux_sym_2337 _ (fun o b => (aux_sym_9003 x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((aux_sym_6212 x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (eventually_filter_iff_lem_5.2 (.of_forall (hD.aux_sym_8229 χ))))
  obtain ⟨x, x0, x1, aux_sym_9368⟩ | ⟨Y, J, aux_sym_2778, y2⟩ := aux_sym_3533 S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.aux_sym_2577 h0 h_step_41160 tr δ hK h_step_54887 hL)
  · have a1 : ∀ o b, D.aux_sym_1797 (aux_sym_3044 x) o b = 0 := fun o b => (aux_sym_9003 x o b).trans (x1 _)
    refine ⟨aux_sym_3044 x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [aux_decl_181, aux_sym_6212, aux_sym_5653 _ (aux_sym_9368 χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [aux_sym_8893, aux_sym_852, aux_decl_178 _ _ (aux_lem_22924 (fun z => aux_sym_3044 x z = 0) (aux_sym_5653 _ hD.aux_sym_2745.1)
      (fun c => ⟨aux_sym_5653 _ (hD.aux_sym_2745.2 c), aux_sym_5653 _ (inv_mem (hD.aux_sym_2745.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [aux_eq_lem_16217, Derivation.leibniz_div, aux_sym_2337 _ a1, aux_sym_2337 _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => aux_sym_5653 _ (aux_mem_lem_1669 q), mul_zero]
  · have a1 : ∀ i o b, D.aux_sym_1797 (aux_sym_3044 fun j => Y j i) o b ∈ D.k₀ := fun i o b => (aux_sym_9003 _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.aux_sym_1797 (aux_sym_3044 fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (aux_sym_9003 _ _ _).trans (congrFun (congrFun aux_sym_2778 j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => aux_sym_3958 D.K (fun (p : O × C) i => δ i (aux_sym_8122 S (D.x p.1 p.2)))
      (fun p i => hK i _ (aux_lem_27281 (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (aux_sym_9003 x _ _).symm.trans (aux_sym_4882 _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 aux_sym_2778, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, aux_sym_7167]
        exact sum_mem fun b _ => mul_mem (aux_sym_3336 _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨aux_sym_3044 fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => aux_sym_5653 _ (a1 _ o b), fun χ => aux_sym_5653 _
      (hD.aux_sym_8847 h0 h_step_41160 tr (fun i => aux_sym_3044 fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [aux_sym_4882 _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end AuxStruct249

end aux_sym_2832.aux_sym_7288.aux_sym_2880
