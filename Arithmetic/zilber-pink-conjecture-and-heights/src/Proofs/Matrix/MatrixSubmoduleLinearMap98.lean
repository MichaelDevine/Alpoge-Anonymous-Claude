import Proofs.Matrix.MatrixDetSubmoduleNeZero19
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix aux_sym_8460 aux_sym_5898
open L (aux_sym_10576 aux_eq_lem_10312 aux_eq_lem_14178)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K} {a h x y : aux_sym_3583 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : aux_sym_5046 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (aux_sym_3583 n K)}
variable [CharZero K]
theorem aux_lem_28621 [aux_sym_4729.T.Sc] (p1 : aux_sym_6671.aux_sym_6929.T.linearMapDef_97) (dom : aux_sym_6671.aux_sym_6929.T.AuxNs3028) (un : aux_sym_6671.aux_sym_6929.T.auxDef_14023) (fin : auxDef_7921) (aux_sym_10007 : aux_sym_6671.aux_sym_6929.T.aux_sym_7279) (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) (aux_sym_8633 : aux_sym_4436) : aux_sym_6671.aux_sym_6929.T.auxDef_4762 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, aux_sym_10007⟩ := aux_sym_10007 n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, aux_sym_10007⟩ := aux_sym_10007 c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, aux_sym_2719⟩ := aux_sym_2719 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨aux_sym_3389, d, ok⟩ := aux_sym_8407 pd.ok.1
  have aux_sym_9569 : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ aux_sym_3389
  obtain ⟨a, r, sp, aux_sym_6612, rc, ⟨a', h_step_11456, Q⟩, aux_sym_3342⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((aux_sym_9569 (Nat.le_add_left _ _)).trans_lt l)
  have la := aux_sym_5843 ((aux_sym_10007 L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (aux_sym_9569 (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace aux_sym_2719 := (aux_sym_2719 n L K v b pd.ok.1).1
  have aux_sym_10448 := pd.aux_sym_6886.1.1
  obtain ⟨h, x, E, F, B, aux_sym_5862, aux_sym_3558⟩ := dom c (by omega) L K T R e μ a d aux_sym_10448 pd.aux_sym_6886.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (aux_sym_8633 n n' L L' K T' R' e e' ψ d (aux_sym_8407 pd.ok.2).2.1 pd.aux_sym_6886.1 pd.aux_sym_6886.2.2).2.2
  replace hy : aux_sym_10496 R' e := ⟨aux_sym_10448, pd.aux_sym_6886.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 aux_sym_10007 dom
  have aux_sym_6617 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, aux_sym_10448.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (aux_sym_6617 _).2 (aux_sym_1028 aux_sym_10448 ((aux_sym_6617 x).1 p) ((aux_sym_6617 y).1 q))
  have aux_sym_9279 := (aux_sym_6617 a).2 sp.2.2.1
  have hV := (aux_sym_6617 h).2 aux_sym_5862.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have aux_sym_9724 : 0 < ρ := by rw [hρ]; positivity
  have h_step_42640 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have h_step_16186 : ρ ≤ 1 := by
    by_contra! w
    exact (h_step_42640.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (aux_sym_3558 0 y q ((aux_sym_6617 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (aux_sym_6617 y).1 p ▸ aux_lem_99 ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (aux_sym_3558 k _ (aux_sym_4990.mem_of_matrix_lem_18 (aux_sym_10448.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, aux_sym_10448.1])).2 (by omega)) q
  have key : ∀ u u', aux_sym_3254 L v c V a r u → aux_sym_3254 L v c V (-a) (b ^ C₁) u' → aux_sym_6742 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub aux_sym_9279 aux_sym_6612.le ((le_mul_of_one_le_left aux_sym_6612.le (one_le_pow₀ (one_le_pow₀ aux_sym_3389))).trans
      (hρ.ge.trans (h_step_16186.trans (one_le_pow₀ aux_sym_3389))))).2
    have U' := (un (-a) _ (aux_lem_30676 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem aux_sym_9279) (by positivity)
      (aux_sym_9569 (k := C₁) (by omega))).2
    have w : ∀ u, aux_sym_3254 L v c V a r u → aux_sym_8736 v 1 u.1 := fun u p => by
      simpa using (aux_lem_9735 (U u p).2.1 (hρ.ge.trans h_step_16186)).add aux_lem_25994
    exact ⟨(AuxNs5756.aux_iff_lem_1094 aux_sym_9724.le).2 ⟨aux_sym_2719 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨aux_sym_2719 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨aux_sym_2719 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => aux_sym_10871 d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := key u u' p p'
  replace aux_sym_3657 := aux_sym_3657 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at aux_sym_3657
  have aux_sym_8600 := (aux_sym_6617 _).1 (aux_sym_5555.2.1 h hV)
  have aux_sym_9236 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← aux_sym_6371 u' y, ← aux_sym_255, aux_iff_lem_1680 aux_sym_5555.1, aux_sym_3657]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨aux_sym_5862.ty, aux_sym_5862.mem, aux_sym_208 R' T' (R'.dec _).1 fun k o => (o ?_).elim, aux_sym_8600,
    fun z => aux_sym_5862.w.2.2.1 (by rw [← aux_sym_1850 (u * u') h, z, mulVec_zero]), aux_lem_7720 aux_sym_5555.1 aux_sym_5862.w.2.2.2⟩, aux_sym_9724, h_step_42640, fun i =>
    ⟨fun y m s p q => ⟨_, (aux_sym_9236 i _).1 ((aux_sym_6371 u y).symm ▸ m), aux_lem_7195 aux_sym_9724.le (inv_mem aux_sym_5336) p q⟩,
      fun y m s p q => ⟨_, (aux_sym_9236 i y).2 m, aux_lem_7195 aux_sym_9724.le aux_sym_5336 p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.aux_sym_638 aux_sym_8600 o
    have := aux_decl_77 R' (aux_sym_10075 R' k) k ((u * u').1 *ᵥ h)
    rw [aux_eq_lem_10312, aux_lem_13713 (y := R'.c k) d0 aux_sym_5555 ((aux_sym_6617 _).2 (aux_sym_1028 aux_sym_10448 w (hy.aux_sym_6568 k w).1)) (aux_sym_6643 R' h_step_11456 (aux_sym_10075 R' k)), neg_zero, mulVec_zero, aux_sym_105, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (aux_sym_6617 _).2 (by
    rw [mulVec_mulVec, aux_sym_4990.aux_iff_lem_1168.1 (is.1 m).2, ← mulVec_mulVec, (aux_sym_6617 y).1 p])
  exact rel fin d aux_sym_9724 aux_sym_5862.w.2.2.2 hV (aux_sym_6643 R sp.1 aux_sym_5862.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := aux_sym_3342 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end aux_sym_6671.aux_sym_6929.AuxNs188
