import Proofs.Padic.PadicPolyPowerSeriesIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.AuxNs152
open AuxNs2111 Finset aux_sym_3900
variable {p n : ℕ} [Fact p.Prime] {u u' : aux_sym_10408 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem aux_sym_5205 (a : AuxNs4853 u e O) : ∃ J : ℚ_[p] →+* ℂ, (∀ c : ℤ_[p], J c ∈ e.range) ∧ ∀ c, ∃ m : ℕ, (p : ℂ) ^ m * J c ∈ e.range := by
  let z : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict _ fun c => (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le c.2⟩
  have i : Function.Injective (e.comp (PowerSeries.C.comp z)) := fun _ _ y =>
    Subtype.ext (u.j.injective (congrArg Subtype.val (PowerSeries.C_injective (a.inj y))))
  have k : ∀ c : ℤ_[p], IsFractionRing.lift i (c : ℚ_[p]) ∈ e.range := fun c => ⟨_, (IsFractionRing.lift_algebraMap i c).symm⟩
  refine ⟨_, k, fun c => ?_⟩
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  exact ⟨m, by simpa using k ⟨p ^ m * c, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ ((norm_nonneg c).trans_lt l)]; exact l.le⟩⟩
def aux_sym_10453 (O : Subring ℂ) {N : ℕ → Subgroup (aux_sym_4881 u e t)} (h : Antitone N) : Subring ℂ := AuxNs231 p O ⊓
  { carrier := {x | ∃ m, ∀ g ∈ N m, g.1 x = x}
    one_mem' := ⟨0, fun _ _ => map_one _⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _⟩
    neg_mem' := fun ⟨m, a⟩ => ⟨m, fun g v => by rw [map_neg, a g v]⟩
    mul_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_mul, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩
    add_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_add, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩ }

theorem aux_lem_21196 : auxDef_10813 := fun cp aux_sym_8265 fr aux_sym_1009 aux_sym_10648 aux_sym_4565 sp aux_sym_1889 p _ u e t O h2 a h n ρ u' s r g1 g2 => by
  classical
  have aux_sym_1323 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have q0 := one_pos.trans aux_sym_1323
  obtain ⟨N, aux_sym_5420, hN⟩ := aux_lem_11 (⟨⟨fun g => ρ g.1, r.1.1⟩, fun g g' => r.1.2.1 _ g.2.1 _ g'.2.1⟩ : aux_sym_4881 u e t →* _) (aux_sym_822 u e t)
  have nz : ∀ (m : ℕ) (g : aux_sym_4881 u e t), ‖(aux_sym_822 u e t g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ↔ g.1 (aux_sym_9820 p m) = aux_sym_9820 p m := fun m g => by
    rw [← padic_norm_iff_lem, map_sub, map_one, sub_eq_zero]; exact padic_complex_iff_lem
  choose b aux_sym_8407 aux_sym_3389 aux_sym_6691 aux_sym_5404 using fun m : ℕ => @complex_finset_eq_of_subgroup_lem p n _ u e t O aux_sym_1889 h2 a h ρ r _ (zpow_pos q0 _) (N m) (hN m).1 (hN m).2.1
    fun g v => (((hN m).2.2 g).1 v).1
  obtain ⟨J, aux_sym_6704, aux_sym_2033⟩ := aux_sym_5205 a
  have aux_sym_5086 : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  have aux_sym_6909 : ∀ (g : aux_sym_5908) (m : ℕ) x, g (p ^ m * x) = p ^ m * g x := fun g m x => by rw [map_mul, map_pow, map_natCast]
  have aux_sym_8014 : ∀ (g : aux_sym_4881 u e t) c, g.1 (J c) = J c := fun g c => let ⟨m, f, y⟩ := aux_sym_2033 c
    mul_left_cancel₀ (pow_ne_zero m aux_decl_444) (by rw [← aux_sym_6909, ← y, g.2.1])
  letI : Algebra ℚ_[p] (aux_sym_10453 O aux_sym_5420) := (J.codRestrict (aux_sym_10453 O aux_sym_5420) fun c =>
    (⟨(aux_sym_2033 c).imp fun _ y => aux_sym_5086 y, 0, fun g _ => aux_sym_8014 g c⟩ : J c ∈ aux_sym_10453 O aux_sym_5420)).toAlgebra
  have st : ∀ g : aux_sym_4881 u e t, ∀ x ∈ aux_sym_10453 O aux_sym_5420, (aux_sym_4881 u e t).subtype g x ∈ aux_sym_10453 O aux_sym_5420 := fun g x ⟨⟨m, v⟩, m', v'⟩ =>
    ⟨⟨m, (aux_sym_6909 g.1 m x ▸ aux_sym_3919 a g.2.1 v :)⟩, m', fun g' w => (congrArg (·.1 x) (show g' * g = g * (g⁻¹ * g' * g) by group)).trans
      (congrArg g.1 (v' _ ((hN m').1.conj_mem' _ w _)))⟩
  let α : aux_sym_4881 u e t →* aux_sym_10453 O aux_sym_5420 ≃ₐ[ℚ_[p]] aux_sym_10453 O aux_sym_5420 := .mk' (fun g => .ofRingEquiv (f := aux_sym_81 _ _ st g) fun c => Subtype.ext (aux_sym_8014 g c))
    fun _ _ => AlgEquiv.ext fun _ => rfl
  let ν : aux_sym_10453 O aux_sym_5420 → ℝ := fun x => ⨆ g : aux_sym_4881 u e t, u'.v.ν (s (g.1 x))
  have le : ∀ (x : aux_sym_10453 O aux_sym_5420) (g : aux_sym_4881 u e t), u'.v.ν (s (g.1 x)) ≤ ν x := fun x => le_ciSup (x.2.1.elim fun m v =>
    ⟨p ^ m, Set.forall_mem_range.2 fun g => by
      have := aux_sym_842 a g1 (aux_sym_3919 a g.2.1 v)
      rwa [aux_sym_6909, map_mul, map_mul, map_pow, map_pow, map_natCast, u'.v.hp.2, inv_pow, inv_mul_le_one₀ (pow_pos q0 m)] at this⟩)
  have nn := u'.v.ν.nonneg
  have sj := aux_eq_lem_175 (u := u') (s.comp J) fun c => aux_sym_842 a g1 (aux_sym_5086 (aux_sym_6704 c))
  have hν : aux_decl_582 (p := p) ν := ⟨fun x => (nn _).trans (le x 1), by simp [ν], fun x y => ciSup_le fun g => by
      rw [Subring.coe_add, map_add, map_add]; exact (u'.v.aux_sym_2268 _ _).trans (max_le_max (le x g) (le y g)), fun x y => ciSup_le fun g => by
      rw [Subring.coe_mul, map_mul, map_mul, map_mul]; exact mul_le_mul (le x g) (le y g) (nn _) ((nn _).trans (le x g)),
    fun c x => ciSup_le fun g => by
      rw [show (c • x).1 = J c * x from rfl, map_mul, aux_sym_8014, map_mul, map_mul, show s (J c) = _ from sj c, (u'.hj c).2]
      exact mul_le_mul_of_nonneg_left (le x g) (norm_nonneg _),
    fun x z => Subtype.ext ((map_eq_zero s).1 (u'.v.ν.eq_zero.1 (((le x 1).trans_eq z).antisymm (nn _))))⟩
  have n1 : ∀ x : aux_sym_10453 O aux_sym_5420, ν x ≤ 1 ↔ x.1 ∈ O := fun x => ⟨fun l => x.2.1.elim fun m v => aux_sym_10648 p u e t O h2 a h u' s x m g1 g2 v
    fun σ w => (le x ⟨σ, w⟩).trans l, fun v => ciSup_le fun g => aux_sym_842 a g1 (aux_sym_3919 a g.2.1 v)⟩
  have aux_sym_7769 := (aux_decl_456 aux_sym_1009 fr aux_sym_4565 h2 a h).2
  have ext : ∀ (s₀ : O →+* ℂ) (s' : AuxNs231 p O →+* ℂ), (∀ (x : AuxNs231 p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s₀ ⟨p ^ m * x, h⟩) → ∀ (τ : aux_sym_5908)
      (g : aux_sym_4881 u e t), (∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x') → ∀ x x' : AuxNs231 p O, g.1 x = x' → τ (s' x) = s' x' :=
    fun s₀ s' k τ g w x x' y => x.2.elim fun m v => mul_left_cancel₀ (pow_ne_zero m aux_decl_444) (by
      have y' : g.1 (p ^ m * x) = p ^ m * x' := by rw [aux_sym_6909, y]
      rw [← aux_sym_6909, k x m v, k x' m (y' ▸ aux_sym_3919 a g.2.1 v)]
      exact w _ _ y')
  have on : ∀ z, ∃ g : aux_sym_4881 u e t, z = aux_sym_822 u e t g ∧ ∀ x ∈ AuxNs231 p O, u'.v.ν (s (g.1 x)) = u'.v.ν (s x) := fun z => by
    obtain ⟨τ, m, c⟩ := (aux_sym_8265 p u').2.1 z
    obtain ⟨g, c1, c2⟩ := aux_sym_7769 u' (s.comp O.subtype) (fun x v => (u'.hW _).2 ⟨v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ ((u'.hW _).1 (g1 f).1).1 :))
      fun ⟨j, y⟩ => (congrArg s y ▸ g2 j :), aux_sym_842 a g1 x.2⟩) τ m
    exact ⟨g, c1 z c, fun x v => (congrArg _ (ext _ (s.comp (AuxNs231 p O).subtype) (fun x m _ => by simp) τ g c2 ⟨x, v⟩
      ⟨_, v.imp fun m v => (aux_sym_6909 g.1 m x ▸ aux_sym_3919 a g.2.1 v :)⟩ rfl).symm).trans (m.1 _)⟩
  have aux_sym_2814 : ∀ j, aux_sym_9820 p j ∈ O := fun j => le_of_complex_lem_65 a h j (aux_lem_21202 j).pow_eq_one (Subring.subset_closure (.inr (.inr rfl)))
  let ζ : ℕ → aux_sym_10453 O aux_sym_5420 := fun j => ⟨aux_sym_9820 p j, le_of_subring_complex_lem_3 (aux_sym_2814 j), j, fun g v => (nz j g).1 (((hN j).2.2 g).1 v).2⟩
  have aux_sym_10448 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (p : ℝ) ^ (-m : ℤ) ≤ ε := fun ε y => (PadicInt.exists_pow_neg_lt p y).imp fun _ => le_of_lt
  have T : (aux_decl_622 hν α (aux_sym_822 u e t) (Set.range N)).aux_sym_6951 ζ ⊤ := by
    refine ⟨h2, fun g x => (Equiv.mulRight (G := aux_sym_4881 u e t) g).surjective.iSup_comp fun g => u'.v.ν (s (g.1 x.1)), ?_, fun ε y =>
      (aux_sym_10448 ε y).elim fun m l => ⟨_, ⟨m, rfl⟩, fun g v => (((hN m).2.2 g).1 v).2.trans l⟩, ⟨dense_univ, fun y _ => ⟨fun _ => trivial,
        y.2.2.elim fun m v => ⟨_, ⟨m, rfl⟩, fun g w => Subtype.ext (v g w)⟩⟩⟩, ?_, ⟨Subtype.ext (show aux_sym_9820 p 0 = 1 by simpa using (aux_lem_21202 (p := p) 0).pow_eq_one),
      Subtype.ext ((map_sum (aux_sym_10453 O aux_sym_5420).subtype _ _).trans ((by simpa using aux_lem_21202 (p := p) 1 : IsPrimitiveRoot (aux_sym_9820 p 1) p).geom_sum_eq_zero
        (Fact.out : p.Prime).one_lt)), fun j => ⟨Subtype.ext (aux_eq_lem_5110 j), (n1 _).2 (aux_sym_2814 j), fun g => Subtype.ext
          (aux_sym_4076 g.1 j _ (aux_lem_21202 j).pow_eq_one)⟩⟩, fun x _ f l => ?_⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, i, -⟩ := hN m
      refine ⟨‹_›, i, Set.forall_mem_range.2 fun m' => ⟨_, ⟨max m m', rfl⟩, le_inf (aux_sym_5420 le_sup_left) (aux_sym_5420 le_sup_right)⟩,
        (aux_decl_388 (p := p) i.index_ne_zero).imp fun ε y => ⟨y.1, fun w l => ?_⟩⟩
      obtain ⟨v, rfl⟩ := y.2 w l
      obtain ⟨g, rfl, -⟩ := on v
      exact ⟨_, (N m).pow_index_mem g, map_pow (aux_sym_822 u e t) _ _⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, _, i⟩ := hN m
      obtain ⟨j, k, x, y, c1, c2, aux_sym_10146⟩ := aux_decl_33 aux_sym_1009 fr sp h2 a h g1 g2 (N m) (b m) (aux_sym_8407 m) (aux_sym_3389 m) (aux_sym_6691 m) fun g v w =>
        aux_sym_5404 m g fun z => w ((i g).2 ⟨z, (nz m g).2 (aux_iff_lem_1290.1 v m)⟩)
      have c0 : ∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ aux_sym_10453 O aux_sym_5420 := fun w v => ⟨(c1 w v).1, max j m, fun g z => eq_of_subfield_complex_lem_5
        ((nz j g).1 (((hN j).2.2 g).1 (aux_sym_5420 le_sup_left z)).2) (aux_sym_6691 m g (aux_sym_5420 le_sup_right z)) (c1 w v).2.1⟩
      have aux_sym_10046 : ∀ w : aux_sym_10453 O aux_sym_5420, (∃ i, w.1 = x i ∨ w.1 = y i) → (∀ g ∈ N m ⊓ (aux_sym_822 u e t).ker, α g w = w) ∧ ν w ≤ p := fun w v =>
        ⟨fun g z => Subtype.ext (eq_of_subfield_complex_lem_5 (aux_iff_lem_1290.1 z.2 j) (aux_sym_6691 m g z.1) (c1 w v).2.1), ciSup_le fun g => by
          obtain ⟨g', d1, d2⟩ := on (aux_sym_822 u e t g)
          rw [← mul_inv_cancel_left g' g]
          exact (d2 _ (st (g'⁻¹ * g) _ w.2).1).trans_le ((c1 w v).2.2 (g'⁻¹ * g) (by
            rw [MonoidHom.mem_ker, map_mul, map_inv, d1, inv_mul_cancel]))⟩
      refine ⟨_, fun i => ⟨x i, c0 _ ⟨i, .inl rfl⟩⟩, fun i => ⟨y i, c0 _ ⟨i, .inr rfl⟩⟩, ⟨y 0, c0 _ ⟨0, .inr rfl⟩⟩, fun w v => ⟨trivial,
        aux_sym_10046 w (v.elim (fun z => ⟨0, .inr (congrArg Subtype.val z)⟩) (Exists.imp fun _ => Or.imp (congrArg Subtype.val)
          (congrArg Subtype.val)))⟩, fun g v => Subtype.ext (((map_sum (aux_sym_10453 O aux_sym_5420).subtype _ _).trans (c2 g v)).trans
            (apply_ite Subtype.val _ _ _).symm), Subtype.ext (((aux_sym_10453 O aux_sym_5420).subtype.toAddMonoidHom.map_finsum
              (Set.toFinite (α := (aux_sym_822 u e t).ker ⧸ (N m).subgroupOf (aux_sym_822 u e t).ker) _)).trans aux_sym_10146)⟩
    · obtain ⟨j, v⟩ := (subfield_complex_mem_of_finset_lem a h ∅ (x := x.1) fun g w _ => congrArg Subtype.val (f g w)).exists
      obtain ⟨P, y⟩ : x.1 ∈ (Polynomial.eval₂RingHom (aux_sym_7489 e (t j) 1).subtype (aux_sym_9820 p j)).range := Subring.closure_le.2 (by
        rintro z (w | rfl | rfl)
        exacts [⟨.C ⟨z, Subring.subset_closure (.inl w)⟩, Polynomial.eval₂_C _ _⟩, ⟨.C ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩,
          Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩])
        (aux_lem_415 aux_sym_1009 fr h2 a h j (aux_lem_21202 j).pow_eq_one ((n1 x).1 l) (by simpa only [coe_empty, Set.union_empty, Subfield.closure_eq] using v))
      have c0 : ∀ (c : aux_sym_7489 e (t j) 1) (g : aux_sym_4881 u e t), g.1 c = c := fun c g =>
        (Subring.closure_le (t := g.1.toRingHom.eqLocus (RingHom.id ℂ))).2 (by
          rintro _ (⟨f, rfl⟩ | rfl | rfl)
          exacts [g.2.1 f, g.2.2 j, map_one g.1]) c.2
      have c1 := fun c : aux_sym_7489 e (t j) 1 => le_of_complex_lem_65 a h j (one_pow _) c.2
      rw [show x = ∑ i ∈ range (P.natDegree + 1), (⟨_, le_of_subring_complex_lem_3 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ * ζ j ^ i : aux_sym_10453 O aux_sym_5420) from
        Subtype.ext ((map_sum (aux_sym_10453 O aux_sym_5420).subtype _ _).trans ((Polynomial.eval₂_eq_sum_range _ _).symm.trans y)).symm]
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨(⟨_, le_of_subring_complex_lem_3 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ : aux_sym_10453 O aux_sym_5420), trivial, j, i,
        fun g _ => Subtype.ext (c0 _ g), ((n1 _).2 (c1 _)).trans aux_sym_1323.le, rfl⟩
  obtain ⟨S, ι, κ, c1, T', c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := cp p _ _ T
  have mk : ∀ N' : Subgroup S.G, ∀ g, κ.symm g ∈ N' ↔ g ∈ N'.map κ.toMonoidHom := fun _ _ => Subgroup.mem_map_equiv.symm
  refine ⟨S, (aux_sym_4881 u e t).subtype.comp κ.toMonoidHom, ⟨_, _, T'⟩, c1, Set.ext fun σ => ⟨fun ⟨g, y⟩ => y ▸ (κ g).2, fun v =>
    ⟨κ.symm ⟨σ, v⟩, congrArg Subtype.val (κ.apply_symm_apply _)⟩⟩, fun ε y => (aux_sym_10448 ε y).elim fun m l => ⟨(N m).comap κ.toMonoidHom,
      (aux_sym_10046 _).2 ⟨m, (Subgroup.map_comap_eq_self_of_surjective κ.surjective _).symm⟩, fun g v i j => by
        rw [← aux_sym_6671.AuxNs3605.J.aux_eq_lem_6704]; exact ((((hN m).2.2 _).1 v).1 i j).trans l⟩, fun u₀ S₀ ι₀ k₀ s₀ M w => ?_⟩
  obtain ⟨s', k⟩ := aux_lem_3903 (p := p) s₀
  have aux_sym_5270 : ∀ (x : AuxNs231 p O) v, s' x = s₀ ⟨x, v⟩ := fun x v => by simpa using k x 0 (by simpa using v)
  have aux_sym_5336 := aux_sym_3641 a s₀ fun x v => w x (.inl v)
  let φ : aux_sym_10453 O aux_sym_5420 →+* ℂ := s'.comp (Subring.inclusion inf_le_left)
  have aux_sym_3657 : ∀ x : aux_sym_10453 O aux_sym_5420, x.1 ∈ O → u₀.v.ν (φ x) ≤ 1 := fun x v => (congrArg _ (aux_sym_5270 ⟨x, x.2.1⟩ v)).trans_le (aux_sym_5336 _)
  have aux_sym_5555 := aux_eq_lem_175 (u := u₀) (φ.comp (algebraMap _ _)) fun c => aux_sym_3657 _ (aux_sym_5086 (aux_sym_6704 c))
  obtain ⟨f, f1, f2⟩ := aux_sym_4544 S₀ ⟨ι₀.toRingHom.comp φ, fun c => (congrArg ι₀ (aux_sym_5555 c)).trans (M.cp.2.2 c).symm⟩ M.cp.1 fun x =>
    (M.cp.2.1 _).trans_le (not_lt.1 fun l => by
      obtain ⟨d, i, aux_sym_7635, aux_sym_4725⟩ := aux_sym_10411 (p := p) (norm_nonneg _) l
      have := aux_sym_3657 _ ((n1 _).1 (((norm_smul ((p : ℚ_[p]) ^ i) (x ^ d)).trans_le (by
        rw [Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos q0 _)]; exact (norm_pow_le x d).trans aux_sym_7635))))
      change u₀.v.ν (φ (algebraMap ℚ_[p] (aux_sym_10453 O aux_sym_5420) _ * @id (aux_sym_10453 O aux_sym_5420) x ^ d)) ≤ 1 at this
      rw [map_mul, map_mul, map_pow, map_pow, show φ _ = _ from aux_sym_5555 _, (u₀.hj _).2, Padic.norm_p_zpow, zpow_neg,
        inv_mul_le_one₀ (zpow_pos q0 _)] at this
      exact aux_sym_4725.not_ge this)
  replace f1 : ∀ x : aux_sym_10453 O aux_sym_5420, f (ι x) = ι₀ (φ x) := fun x => DFunLike.congr_fun f1 x
  have aux_sym_9338 : ∀ g, k₀ g ∈ u₀.G ∅ := fun g => M.aux_sym_7594.2.1 ▸ ⟨g, rfl⟩
  have aux_sym_3081 : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (one_mul ‖x‖).symm ▸ f2 x
  refine ⟨f, f2, fun N' v => ?_, fun y y' x z => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)⟩
  · obtain ⟨m, q⟩ := (aux_sym_10046 _).1 v
    refine (M.aux_sym_10587.2 (insert (aux_sym_9820 p m) ((b m).attach.image fun x : b m => s₀ ⟨x.1, aux_sym_3389 m _ x.2⟩)) ((forall_mem_insert _ _ _).2
      ⟨(IsIntegral.of_pow (pp (p := p) m) (by rw [(aux_lem_21202 m).pow_eq_one]; exact isIntegral_one)).isAlgebraic, forall_mem_image.2 fun x _ => ?_⟩)).imp
      fun N₀ v₀ => ⟨v₀.1, fun σ z => ?_⟩
    · letI := (Subring.inclusion aux_sym_5086).toAlgebra
      exact (((isIntegral_algHom_iff (⟨O.subtype, fun _ => rfl⟩ : O →ₐ[e.range] ℂ) O.subtype_injective).1
        ((a.int _).1 (aux_sym_3389 m _ x.2))).map_of_comp_eq ((s₀.comp (Subring.inclusion aux_sym_5086)).codRestrict u₀.K fun y =>
          ((u₀.hW _).1 (w _ (.inl y.2))).1) s₀ rfl).isAlgebraic
    obtain ⟨g, d1, d2⟩ := aux_sym_7769 u₀ s₀ w _ (aux_sym_9338 σ)
    have d3 := (v₀.2 σ z).2.2
    have aux_sym_2730 : κ (κ.symm g) = g := κ.apply_symm_apply g
    refine ⟨κ.symm g, (mk _ _).2 (q ▸ ((hN m).2.2 g).2 ⟨by_contra fun y => ?_, by
      rw [← d1 _ (aux_sym_4076 _), ← padic_norm_iff_lem, map_sub, map_one, sub_eq_zero]; exact padic_complex_iff_lem.2 (d3 _ (mem_insert_self _ _))⟩),
      (d1 _ (M.aux_sym_7594.2.2 σ).1).trans (((aux_sym_10146 _).1.trans (congrArg _ aux_sym_2730)).symm), fun x x' y => d2 x x' ((congrArg (·.1 x.1) aux_sym_2730).symm.trans y), fun x => congrFun
        (DenseRange.equalizer (f := ι) T'.aux_sym_10448.1 (aux_sym_3081.comp (AddMonoidHomClass.isometry_of_norm _ (T'.iso _)).continuous)
          ((AddMonoidHomClass.isometry_of_norm (S₀.a σ) (ι₀.surjective.forall.2 fun x => by
            rw [(M.aux_sym_7594.2.2 σ).2, M.cp.2.1, M.cp.2.1, (aux_sym_9338 σ).1])).continuous.comp aux_sym_3081) (funext fun x => ?_)) x⟩
    · obtain ⟨l, d, x, x', v1, v2⟩ := aux_sym_5404 m g y
      have := congrArg s₀ (show ∑ i, (⟨_, aux_sym_3389 m _ (v1 i).1⟩ : O) * (⟨_, aux_sym_3919 a g.2.1 (aux_sym_3389 m _ (v1 i).2)⟩ - ⟨_, aux_sym_3389 m _ (v1 i).2⟩) = p ^ l from
        Subtype.ext ((map_sum O.subtype _ _).trans (v2.trans (by simp))))
      rw [map_sum, map_pow, map_natCast] at this
      exact pow_ne_zero l aux_decl_444 (this.symm.trans (sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, ← d2 ⟨_, aux_sym_3389 m _ (v1 i).2⟩ ⟨_, aux_sym_3919 a g.2.1 (aux_sym_3389 m _ (v1 i).2)⟩ rfl,
          d3 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨_, (v1 i).2⟩))),
          sub_self, mul_zero]))
    · change f (S.a _ (ι x)) = S₀.a σ (f (ι x))
      erw [(aux_sym_10146 _).2, aux_sym_2730, f1, f1, (M.aux_sym_7594.2.2 σ).2]
      exact congrArg ι₀ (ext s₀ s' k _ g d2 _ _ rfl).symm
  · subst y
    obtain ⟨_, ⟨y, rfl⟩, d⟩ := T'.aux_sym_10448.1.exists_dist_lt x ε0
    rw [dist_eq_norm] at d
    rw [zero_add, ← sub_add_cancel x (ι y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d.le ((c2 y).trans_le (ciSup_le fun g => ?_)))
    have := (f2 _).trans (((T'.iso (κ.symm g) _).trans_lt d).le)
    erw [map_sub, map_sub, z, zero_sub, norm_neg, (aux_sym_10146 _).2, κ.apply_symm_apply, f1, M.cp.2.1] at this
    refine le_of_eq_of_le (congrArg _ ((α g y).2.1.elim fun m v => mul_left_cancel₀ (pow_ne_zero m (aux_decl_444 (p := p))) ?_)) this
    exact Eq.symm ((k _ m v).trans ((y' _).trans (by rw [map_mul, map_pow, map_natCast]; rfl)))

end aux_sym_6671.AuxNs3605.AuxNs152
