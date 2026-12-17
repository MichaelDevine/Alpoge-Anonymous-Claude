import Proofs.Matrix.MatrixSubmoduleLinearMapEq31
import Proofs.Padic.PadicMatrixRingHom

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix aux_sym_8460 aux_sym_5898
open L (aux_sym_10576 aux_eq_lem_10312 aux_eq_lem_14178)

theorem aux_sym_204 {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K} {a h x y : aux_sym_3583 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : aux_sym_5046 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (aux_sym_3583 n K)}
theorem aux_mem_lem_2635 (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  aux_lem_99 ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [aux_eq_lem_10312]
    exact neg_mem (aux_lem_99 ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => aux_mem_lem_1498 (by omega) (aux_sym_4990.aux_mem_lem_1383 q p)) p)) q
theorem aux_sym_1850 (g : GL (Fin n) K) (y : aux_sym_3583 n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem aux_sym_6371 (g : GL (Fin n) K) (y : aux_sym_3583 n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := aux_sym_1850 g⁻¹ y
theorem aux_sym_255 (g u : GL (Fin n) K) (y : aux_sym_3583 n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem aux_iff_lem_2093 (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [aux_sym_1850] using aux_sym_4990.mem_of_matrix_lem_18 ((aux_sym_4990.aux_iff_lem_718.1 (inv_mem m)).1 _) p, aux_sym_4990.mem_of_matrix_lem_18 ((aux_sym_4990.aux_iff_lem_718.1 m).1 h)⟩
theorem aux_iff_lem_1680 (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [aux_sym_1850] using aux_lem_13674 ((aux_sym_4990.aux_iff_lem_718.1 (inv_mem m)).1 _) p, aux_lem_13674 ((aux_sym_4990.aux_iff_lem_718.1 m).1 h)⟩
theorem aux_lem_7720 (m : g ∈ G L K) (z : aux_sym_9732 L c h) : aux_sym_9732 L c (g.1 *ᵥ h) := top_unique fun y _ => aux_sym_6371 g y ▸
  aux_sym_4990.aux_lem_27012 z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((aux_iff_lem_2093 m).2 p)) _
theorem aux_lem_30676 (z : aux_sym_9732 L c h) : aux_sym_9732 L c (-h) := top_unique fun y _ => aux_sym_4990.aux_lem_27012 z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (aux_iff_lem_1556.2 (by rw [aux_eq_lem_14178, neg_mulVec, aux_iff_lem_1556.1 p, Int.cast_neg, neg_smul]))) y
theorem aux_lem_7195 (p : 0 ≤ r) (m : g ∈ aux_sym_10459 L v r) {s : ℝ} (q : 0 ≤ s) (w : AuxNs34 v s x) : AuxNs34 v s (g.1 *ᵥ x) ∧ AuxNs34 v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, aux_sym_1112⟩ := (AuxNs5756.aux_iff_lem_1094 p).1 m
  refine ⟨one_mul s ▸ m1.1.aux_sym_317 w one_pos.le q, ?_⟩
  have := (AuxNs5756.of_matrix_lem_243 aux_sym_1112).aux_sym_317 w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def AuxNs4327 (L : MatrixSumStruct n) (V : Submodule K (aux_sym_3583 n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem aux_sym_8407 (ok : AuxNs149 L v c b) : 1 ≤ b ∧ (aux_sym_9261 L K).det ≠ 0 ∧ ∀ k, AuxNs149 L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (aux_sym_9261 L K).det)
  have : v.ν ((2 * c).factorial * (aux_sym_9261 L K).det) ≤ 1 := aux_sym_4990.aux_sym_3266 ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem aux_mem_lem_1765 (p : aux_sym_3254 L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [aux_sym_255]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact aux_mem_lem_2635 (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem aux_lem_13713 (aux_sym_3558 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ AuxNs4327 L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← aux_sym_6371 g y, aux_iff_lem_2093 s.1] at q
  have := aux_iff_lem_1556.1 ((aux_iff_lem_2093 s.1).2 (aux_sym_3558 (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [aux_sym_6371, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def aux_sym_6742 (u u' : GL (Fin n) K) : Prop := u ∈ aux_sym_10459 L v r ∧ u * u' ∈ AuxNs4327 L V ∧ ∀ m ∈ AuxNs4327 L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem aux_sym_10871 (aux_sym_3558 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : aux_sym_3254 L v c V (-a) b u) (p' : aux_sym_3254 L v c V (-a) b u⁻¹) (s : g ∈ AuxNs4327 L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← aux_sym_6371 g y, ← f, aux_iff_lem_1680 s.1] at q
    rw [← aux_sym_6371 g y, aux_iff_lem_1680 s.1]
    exact aux_sym_3558 _ (s.2.2 y p) q
  rw [aux_sym_255, ← aux_iff_lem_1680 (y := y) s.1]
  exact ⟨fun w => by simpa only [aux_sym_1850] using aux_mem_lem_1765 p' q _ w, aux_mem_lem_1765 p q _⟩
theorem rel (fin : auxDef_7921) (d : (aux_sym_9261 L K).det ≠ 0) (aux_sym_6612 : 0 < r) (z : aux_sym_9732 L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (aux_sym_3558 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ aux_sym_10459 L v 1) (sV : 𝒜 ≤ AuxNs4327 L V)
    (Q : ∀ g : 𝒜, ∃ u u', aux_sym_6742 L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (aux_sym_7328 L v h r).relIndex 𝒜 ≠ 0 ∧ (aux_sym_7328 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ AuxNs4327 L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [aux_sym_255, q, aux_sym_1850]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → aux_sym_8736 v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := aux_lem_7195 aux_sym_6612.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (aux_lem_7195 one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (aux_lem_7195 (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← aux_sym_255, ← aux_sym_255, ← aux_sym_255, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos aux_sym_6612, aux_sym_255, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine aux_sym_204 _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨aux_lem_7720 (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine aux_lem_13713 aux_sym_3558 (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((aux_iff_lem_2093 (s g').1.1).2 ha)

theorem aux_sym_5331 (p1 : linearMapDef_97) (dom : AuxNs3028) (un : auxDef_14023) (fin : auxDef_7921) (aux_sym_10007 : aux_sym_7279) (aux_sym_2719 : auxDef_9297) (aux_sym_8633 : aux_sym_4436) : auxDef_4762 := by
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
