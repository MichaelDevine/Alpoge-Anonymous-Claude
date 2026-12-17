import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.J
open Matrix Filter Topology AuxNs2111
variable {p n : ℕ} [Fact p.Prime] {u u' : aux_sym_10408 p} {S : AuxNs2746 p} {ι : ℂ ≃+* S.Λ} {k : S.G →* aux_sym_5908} {b : Finset ℂ} {ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]}
theorem aux_eq_lem_2783 (A B : aux_sym_5046 n ℤ_[p]) : aux_decl_331 (A * B) = aux_decl_331 A * aux_decl_331 B := Matrix.map_mul (f := PadicInt.Coe.ringHom)
theorem aux_eq_lem_6704 : aux_decl_331 (1 : aux_sym_5046 n ℤ_[p]) = 1 := map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix
theorem aux_lem_2838 {R : Subring ℂ} {K : Subfield ℂ} (s : ℂ →+* ℂ) (h : ∀ x ∈ R, s x ∈ K) {a : ℂ} (i : IsAlgebraic R a) :
    IsAlgebraic K (s a) := i.ringHom_of_comp_eq ((s.comp R.subtype).codRestrict K fun x => h x x.2) s
  (fun _ _ e => Subtype.ext (s.injective (congrArg Subtype.val e))) rfl
theorem aux_sym_196 {R : Subring ℂ} {φ ψ : ℂ →+* ℂ} (h : ∀ x ∈ R, φ x = ψ x) {a : ℂ} (i : IsAlgebraic R a) : φ a ∈ Set.range ψ := by
  obtain ⟨f, aux_sym_1305, e⟩ := i
  have z : f.map R.subtype ≠ 0 := (Polynomial.map_ne_zero_iff R.subtype_injective).2 aux_sym_1305
  have : φ a ∈ ((f.map R.subtype).map ψ).roots := (Polynomial.mem_roots (Polynomial.map_ne_zero z)).2 (by
    rw [Polynomial.map_map, show ψ.comp R.subtype = φ.comp R.subtype from RingHom.ext fun x => (h x x.2).symm,
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂]
    exact (congrArg φ e).trans (map_zero φ))
  rw [(IsAlgClosed.splits _).roots_map] at this
  exact (Multiset.mem_map.1 this).imp fun _ h => h.2
theorem pull (s : ℂ →+* ℂ) (τ : aux_sym_5908) (h : ∀ a, τ (s a) ∈ Set.range s) (h' : ∀ a, τ⁻¹ (s a) ∈ Set.range s) :
    ∃ σ : aux_sym_5908, ∀ a, s (σ a) = τ (s a) := by
  choose F e using h
  choose F' e' using h'
  exact ⟨⟨⟨F, F', fun a => s.injective (by rw [e', e]; exact τ.symm_apply_apply _),
    fun a => s.injective (by rw [e, e']; exact τ.apply_symm_apply _)⟩, fun a b => s.injective (by simp only [e, map_mul]),
    fun a b => s.injective (by simp only [e, map_add])⟩, e⟩
theorem aux_lem_26682 {τ : aux_sym_5908} (h : τ ∈ u.G ∅) : τ⁻¹ ∈ u.G ∅ := ⟨fun a => (h.1 _).symm.trans (congrArg _ (τ.apply_symm_apply a)),
  fun a m => (τ.symm_apply_eq).2 (h.2.1 a m).symm, nofun⟩
theorem aux_sym_3310 {σ τ : aux_sym_5908} {z z' : ℤ_[p]ˣ} (h : complexDef_562 σ z) (h' : complexDef_562 τ z') (R : Subring ℂ) (s : R →+* ℂ)
    (m : ∀ (i : ℕ) ζ, ζ ^ p ^ i = 1 → ζ ∈ R) (q : (p : R)  ∉ RingHom.ker s → ∀ a a' : R, σ a = a' → τ (s a) = s a') : z' = z := by
  have hp : p.Prime := Fact.out
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun i => congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (?_ : z'.1.appr i = z.1.appr i))
  have r := Complex.isPrimitiveRoot_exp _ (pow_pos hp.pos i).ne'
  let a : R := ⟨_, m i _ r.pow_eq_one⟩
  haveI : NeZero ((p ^ i : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 (pow_pos hp.pos i).ne'⟩
  have r' : IsPrimitiveRoot (s a) (p ^ i) := Polynomial.isRoot_cyclotomic_iff.1 (by
    rw [← Polynomial.map_cyclotomic _ s]
    exact ((IsPrimitiveRoot.of_map_of_injective (f := R.subtype) r R.subtype_injective).isRoot_cyclotomic (pow_pos hp.pos i)).map)
  refine r'.pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) ?_
  rw [← h' i _ r'.pow_eq_one, ← map_pow]
  exact q (by simp [hp.ne_zero]) a _ (h i _ r.pow_eq_one)
theorem aux_eq_lem_175 (φ : ℚ_[p] →+* ℂ) (h : ∀ c, u.v.ν (φ c) ≤ ‖c‖) (c : ℚ_[p]) : φ c = u.j c :=
  sub_eq_zero.1 (u.v.ν.eq_zero.1 ((le_of_forall_pos_le_add fun ε e => by
    obtain ⟨r, d⟩ := Padic.rat_dense p c (half_pos e)
    have a := h (c - r)
    have a' := (u.hj (r - c)).2
    rw [map_sub, map_ratCast] at a a'
    rw [norm_sub_rev] at a'
    linarith [u.v.ν.sub_le (φ c) r (u.j c)]).antisymm (u.v.ν.nonneg _)))
theorem of_complex_finset_lem_12 {b' : Finset ℂ} [DecidableEq ℂ] (h : u.aux_sym_1701 b) (h' : u.aux_sym_1701 b') : u.aux_sym_1701 (b ∪ b') := fun a m =>
  (Finset.mem_union.1 m).elim (h a) (h' a)
theorem aux_lem_22657 {b' : Finset ℂ} (h : b ⊆ b') {σ : aux_sym_5908} (m : σ ∈ u.G b') : σ ∈ u.G b := ⟨m.1, m.2.1, fun a v => m.2.2 a (h v)⟩
theorem rep (M : aux_sym_6412 u S ι k) (h : u.aux_sym_96 b ρ) : (S.aux_sym_9729 fun g => aux_decl_331 (ρ (k g))) ∧
    ∀ N, (∀ g ∈ N, k g ∈ u.G b) → S.aux_sym_2916 N fun g => aux_decl_331 (ρ (k g)) := by
  classical
  refine ⟨fun ε e => ?_, fun N m => ⟨by beta_reduce; rw [map_one, h.2.1, aux_eq_lem_6704], fun g v g' v' => by
    beta_reduce
    rw [map_mul, h.2.2.1 _ (m g v) _ (m g' v'), aux_eq_lem_2783]⟩⟩
  obtain ⟨b', a, q⟩ := h.2.2.2 ε e
  refine (M.aux_sym_10587.2 _ (of_complex_finset_lem_12 h.1 a)).imp fun N m => ⟨m.1, fun g v i j => ?_⟩
  rw [← aux_eq_lem_6704]
  exact (q _ (aux_lem_22657 Finset.subset_union_left (m.2 g v)) (aux_lem_22657 Finset.subset_union_right (m.2 g v)).2.2 i j).le
theorem aux_sym_8502 (ex : auxDef_10863) {ζ A} (c : CompleteSpace S.Λ) (T : S.aux_sym_6951 ζ A) {ρ : S.G → aux_sym_5046 n ℚ_[p]} (h : S.aux_sym_9729 ρ) {N} (m : N ∈ S.𝒪)
    (h' : S.aux_sym_2916 N ρ) : ∃ Θ, S.AuxNs3605 ρ Θ := by
  obtain ⟨N₁, m₁, q⟩ := h _ (pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) 20)
  obtain ⟨N₂, m₂, l⟩ := (T.aux_sym_9307 N m).2.2.1 N₁ m₁
  obtain ⟨_, e⟩ := ex p S ζ A c T N₂ m₂
  exact (e _ ρ h ⟨h'.1, fun g v g' v' => h'.2 g (l v).1 g' (l v').1⟩ fun g v => q g (l v).2).imp fun _ => And.left
theorem aux_lem_7174 (M : aux_sym_6412 u S ι k) (Q : aux_sym_7951 n ℚ_[p]) (B : aux_sym_5046 n ℂ) :
    ι (ev u.j Q B) = MvPolynomial.aeval (fun i : Fin n × Fin n => B.map ι i.1 i.2) Q :=
  (MvPolynomial.eval₂_comp_left ι.toRingHom _ _ Q).trans (congrArg (MvPolynomial.eval₂ · _ Q) (RingHom.ext fun c => (M.cp.2.2 c).symm))

theorem aux_sym_8331 : auxDef_13302 := fun ex aux_sym_2268 _ co aux_sym_10091 aux_sym_9439 lo _ fl ga ar p n _ h2 => by
  classical
  choose S ι k ζ A M T _ using fun u => fl p u h2
  have : ∀ u (ρ : aux_sym_5908 → aux_sym_5046 n ℤ_[p]), ∃ Θ : aux_sym_5046 n ℂ, ∀ b, u.aux_sym_96 b ρ → (S u).AuxNs3605 (fun g => aux_decl_331 (ρ (k u g))) (Θ.map (ι u)) := fun u ρ => by
    by_cases h : ∃ b, u.aux_sym_96 b ρ
    · obtain ⟨b, h⟩ := h
      obtain ⟨N, m, q⟩ := (M u).aux_sym_10587.2 b h.1
      obtain ⟨Θ, s⟩ := aux_sym_8502 ex (M u).cp.1 (T u) (rep (M u) h).1 m ((rep (M u) h).2 N q)
      exact ⟨Θ.map (ι u).symm, fun _ _ => by simpa [Matrix.map_map, Function.comp_def] using s⟩
    · exact ⟨0, fun b v => absurd ⟨b, v⟩ h⟩
  choose Θ aux_sym_7584 using this
  have inj : ∀ u, Function.Injective fun B : aux_sym_5046 n ℂ => B.map (ι u) := fun u => Matrix.map_injective (ι u).injective
  have un : ∀ u b ρ aux_sym_2771, u.aux_sym_96 b ρ → (S u).AuxNs3605 (fun g => aux_decl_331 (ρ (k u g))) aux_sym_2771 → (Θ u ρ).map (ι u) = aux_sym_2771 := fun u b ρ aux_sym_2771 h s => by
    have := aux_sym_2268 p _ _ _ (M u).cp.1 (T u) _ _ _ _ 1 _ _ (aux_sym_7584 u ρ b h) s
      (((M u).aux_sym_10587.2 b h.1).imp fun N m => ⟨m.1, fun g _ => by rw [one_mul, mul_one]⟩)
    rwa [AuxNs2746.up, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one] at this
  have aux_sym_9338 : ∀ u g, k u g ∈ u.G ∅ := fun u g => (M u).aux_sym_7594.2.1 ▸ ⟨g, rfl⟩
  refine ⟨Θ, fun u b ρ ρ' h r r' e => inj u ?_, fun u u' s b b' ρ ρ' s1 s2 r r' t => inj u' ?_, fun u b ρ r ε e => ?_,
    fun u b ρ Q r q N => ?_, fun u b ρ w r q => inj u ?_, fun u e O s₀ ρ ρ₀ Q a r aux_sym_783 s1 r₀ t₀ q => ?_⟩
  · have := aux_sym_2268 p _ _ _ (M u).cp.1 (T u) _ _ _ _ h _ _ (aux_sym_7584 u ρ b r) (aux_sym_7584 u ρ' b r')
      (((M u).aux_sym_10587.2 b r.1).imp fun N m => ⟨m.1, fun g v => e _ (m.2 g v)⟩)
    rw [show (S u).up h = (h.map u.j).map (ι u) from Matrix.ext fun i j => (M u).cp.2.2 _] at this
    exact (Matrix.map_mul (f := ι u)).trans (this.trans (Matrix.map_mul (f := ι u)).symm)
  · let f : (S u).Λ →ₐ[ℚ_[p]] (S u').Λ := ⟨(ι u').toRingHom.comp (s.comp (ι u).symm.toRingHom), fun c => by
      change ι u' (s ((ι u).symm _)) = _
      rw [(M u).cp.2.2, (M u').cp.2.2, RingEquiv.symm_apply_apply]
      exact congrArg _ (aux_eq_lem_175 (s.comp u.j) (fun c => ((s1 _).trans (u.hj c).2).le) c)⟩
    have aux_sym_4494 : ∀ a, f (ι u a) = ι u' (s a) := fun a => congrArg (fun x => ι u' (s x)) ((ι u).symm_apply_apply a)
    have st : ∀ τ ∈ u'.G ∅, ∀ a, τ (s a) ∈ Set.range s := fun τ m a => by
      have z := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      choose c c1 c2 using fun i : ℕ => u.den a (2⁻¹ ^ i) (by positivity)
      choose d hd using fun i => aux_sym_196 (R := u.K.toSubring) (φ := τ.toRingHom.comp s) (ψ := s) (fun x v => m.2.1 _ (s2 x v)) (c1 i)
      have t1 : Tendsto (fun i => u'.v.ν (τ (s a) - s (d i))) atTop (𝓝 0) := squeeze_zero (fun _ => u'.v.ν.nonneg _) (fun i => by
        rw [show s (d i) = τ (s (c i)) from hd i, ← map_sub, ← map_sub, m.1, s1]; exact (c2 i).le) z
      have t2 := ((tendsto_add_atTop_iff_nat 1).2 t1).add t1
      rw [add_zero] at t2
      obtain ⟨x, hx, -⟩ := u.aux_sym_7045 d (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun i => by
        rw [← s1, map_sub]; exact (u'.v.ν.sub_le _ (τ (s a)) _).trans_eq (by rw [u'.v.ν.map_sub])) t2)
      have aux_sym_9222 := t1.add hx
      rw [add_zero] at aux_sym_9222
      exact ⟨x, (sub_eq_zero.1 (u'.v.ν.eq_zero.1 ((ge_of_tendsto' aux_sym_9222 fun i =>
        (u'.v.ν.sub_le _ (s (d i)) _).trans_eq (by rw [← map_sub s, s1])).antisymm (u'.v.ν.nonneg _)))).symm⟩
    refine (un u' b' ρ' _ r' (aux_sym_10091 p _ _ f _ _ _ _ ((ι u).surjective.forall.2 fun a => by
      rw [aux_sym_4494, (M u).cp.2.1, (M u').cp.2.1, s1]) (fun N m => ?_) (aux_sym_7584 u ρ b r))).trans (Matrix.ext fun i j => aux_sym_4494 _)
    obtain ⟨b₁, a₁, q⟩ := (M u).aux_sym_10587.1 N m
    refine ((M u').aux_sym_10587.2 (b' ∪ (b ∪ b₁).image s) (of_complex_finset_lem_12 r'.1 (Finset.forall_mem_image.2 fun a v =>
      aux_lem_2838 (R := u.K.toSubring) s s2 (of_complex_finset_lem_12 r.1 a₁ a v)))).imp fun N' m' => ⟨m'.1, fun σ v => ?_⟩
    obtain ⟨τ, e⟩ := pull s _ (st _ (aux_sym_9338 u' σ)) (st _ (aux_lem_26682 (aux_sym_9338 u' σ)))
    have w : τ ∈ u.G (b ∪ b₁) := ⟨fun a => by rw [← s1, e, (aux_sym_9338 u' σ).1, s1], fun a y => s.injective ((e a).trans
      ((aux_sym_9338 u' σ).2.1 _ (s2 a y))), fun a y => s.injective ((e a).trans ((m'.2 σ v).2.2 _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ y))))⟩
    obtain ⟨g, rfl⟩ := (M u).aux_sym_7594.2.1.ge (aux_lem_22657 (Finset.empty_subset _) w)
    have e' : ∀ a a' : (⊤ : Subring ℂ), k u g a = a' → k u' σ (s a) = s a' := fun a a' y => by rw [← e, y]
    exact ⟨g, (q g).2 (aux_lem_22657 Finset.subset_union_right w), congrArg aux_decl_331 (t _ (aux_lem_22657 Finset.subset_union_left w) _
      (aux_lem_22657 Finset.subset_union_left (m'.2 σ v)) e'), aux_sym_3310 ((M u).aux_sym_7594.2.2 g).1 ((M u').aux_sym_7594.2.2 σ).1 ⊤ (s.comp (Subring.subtype ⊤))
      (fun _ _ _ => trivial) fun _ => e', (ι u).surjective.forall.2 fun a => by
        rw [((M u).aux_sym_7594.2.2 g).2, aux_sym_4494, aux_sym_4494, ((M u').aux_sym_7594.2.2 σ).2, e]⟩
  · obtain ⟨N, m, q⟩ := (M u).aux_sym_10587.2 b r.1
    obtain ⟨δ, d0, c⟩ := co p _ _ _ (M u).cp.1 (T u) _ _ N m _ _ (rep (M u) r).1 ((rep (M u) r).2 N q) (aux_sym_7584 u ρ b r) (half_pos e)
    refine ⟨δ, d0, fun ρ' r' h i j => lt_of_le_of_lt ?_ (half_lt_self e)⟩
    rw [← (M u).cp.2.1, Matrix.sub_apply, map_sub]
    exact c _ _ (rep (M u) r').1 ((rep (M u) r').2 N q) (aux_sym_7584 u ρ' b r') (fun g v i j => (h _ (q g v) i j).le) i j
  · obtain ⟨N', m, q'⟩ := (M u).aux_sym_10587.2 b r.1
    have := map_dvd (Polynomial.mapRingHom (ι u).symm.toRingHom) (lo p _ _ _ (M u).cp.1 (T u) _ _ N' m _ Q (rep (M u) r).1
      ((rep (M u) r).2 N' q') (aux_sym_7584 u ρ b r) (fun g v => q _ (q' g v)) N)
    rw [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, ← Polynomial.coe_mapRingHom, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left] at this
    refine this.trans (dvd_of_eq (congrArg₂ (MvPolynomial.eval₂ · · Q) (RingHom.ext fun c => by simp [(M u).cp.2.2]) (funext fun i => ?_)))
    have e : ∀ l : ℕ, (Θ u ρ).map (ι u) ^ l = (Θ u ρ ^ l).map (ι u) := fun l => (map_pow (ι u).toRingHom.mapMatrix _ l).symm
    simp only [Function.comp_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, e, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, (M u).cp.2.2, ← map_mul (ι u), map_inv₀, map_natCast, map_mul, map_pow, Polynomial.coe_mapRingHom,
      Polynomial.map_X, Polynomial.map_C]
    exact congrArg (_ * Polynomial.C ·) ((ι u).symm_apply_apply _)
  · refine (un u b ρ _ r (aux_sym_9439 p _ _ _ (M u).cp.1 (T u) _ _ w (((M u).aux_sym_10587.2 b r.1).imp fun N m => ⟨m.1, fun g v => ?_⟩))).trans ?_
    · rw [q _ (m.2 g v) _ ((M u).aux_sym_7594.2.2 g).1, AuxNs2746.z, sub_add_cancel]
      exact (diagonal_map (map_zero (PadicInt.Coe.ringHom (p := p)))).trans <| congrArg diagonal (funext fun i => (congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom)
        _ _)).trans (Units.val_zpow_eq_zpow_val _ _))
    · simp [diagonal_map]
  choose aux_sym_638 aux_sym_1417 using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  have ht : aux_sym_9152 u e fun j => aux_sym_638^[j] (e .X) := ⟨rfl, fun j => by beta_reduce; rw [Function.iterate_succ_apply', aux_sym_1417]⟩
  generalize (fun j => aux_sym_638^[j] (e .X)) = t at ht
  have aux_sym_5862 : ∀ j, t j ^ p ^ j = e .X := fun j => j.rec (by rw [pow_zero, pow_one, ht.1]) fun j ih => by rw [pow_succ', pow_mul, ht.2, ih]
  obtain ⟨u', s, g1, g2⟩ := ga p u e t O h2 a ht
  obtain ⟨R, l, ⟨ζ', A', T'⟩, cp, aux_sym_5923, aux_sym_1771, pt⟩ := ar p u e t O h2 a ht n ρ u' s ⟨r, aux_sym_783⟩ g1 g2
  have aux_sym_6360 : ∀ g, l g ∈ aux_sym_5986 u e t := fun g => aux_sym_5923 ▸ ⟨g, rfl⟩
  obtain ⟨N₀, m₀, -⟩ := aux_sym_1771 1 one_pos
  obtain ⟨Ψ, h_step_35557⟩ := aux_sym_8502 ex cp T' aux_sym_1771 m₀ ⟨by beta_reduce; rw [map_one, r.1, aux_eq_lem_6704], fun g _ g' _ => by
    beta_reduce; rw [map_mul, r.2.1 _ (aux_sym_6360 g).1 _ (aux_sym_6360 g').1, aux_eq_lem_2783]⟩
  obtain ⟨f₀, n₀, b₀, -⟩ := pt u _ _ _ s₀ (M u) fun x v => v.elim (fun ⟨f, y⟩ => s1 f x y.symm ▸ Subtype.prop _) fun ⟨j, y⟩ => by
    rw [pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos j).ne' |>.1 ((map_pow s₀ x _).symm.trans
      ((s1 .X (x ^ p ^ j) (by rw [SubmonoidClass.coe_pow, ← y, aux_sym_5862])).trans (by simp)))]
    exact zero_mem _
  obtain ⟨f₁, n₁, b₁, z⟩ := pt u' _ _ _ (s.comp O.subtype) (M u') fun x v => v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ (g1 f).1 : s x ∈ _))
    fun ⟨j, y⟩ => (congrArg s y ▸ (u'.hW _).2 ⟨g2 j, (pow_le_one_iff_of_nonneg (u'.v.ν.nonneg _)
      (pow_pos (Fact.out : p.Prime).pos j).ne').1 (by rw [← map_pow, ← map_pow, aux_sym_5862]; exact ((u'.hW _).1 (g1 _).1).2)⟩ : s x ∈ _)
  refine (ι u).injective ?_
  rw [aux_lem_7174 (M u), map_zero, un u _ _ _ r₀ (aux_sym_10091 p _ _ f₀ _ _ _ _ n₀ (fun N m => (b₀ N m).imp fun N' m' => ⟨m'.1, fun σ v =>
    (m'.2 σ v).imp fun g c => ⟨c.1, congrArg aux_decl_331 (t₀ _ (aux_sym_6360 g).1 _ (aux_sym_9338 u σ) c.2.2.1), c.2.1, c.2.2.2⟩⟩) h_step_35557)]
  refine (MvPolynomial.comp_aeval_apply (fun i : Fin n × Fin n => Ψ i.1 i.2) f₀ Q).symm.trans ?_
  refine (congrArg f₀ (z rfl (fun _ => rfl) _ fun g₀ => ?_)).trans (map_zero f₀)
  let s' := s.comp (l g₀).toRingHom
  have aux_sym_3644 : ∀ f, s' (e f) = s (e f) := fun f => congrArg s ((aux_sym_6360 g₀).1 f)
  have sk : ∀ x ∈ e.range, s' x ∈ u'.K := fun _ ⟨f, y⟩ => y ▸ aux_sym_3644 f ▸ ((u'.hW _).1 (g1 f).1).1
  have st : ∀ τ ∈ u'.G ∅, ∀ x, τ (s' x) ∈ Set.range s' := fun τ m x =>
    aux_sym_196 (φ := τ.toRingHom.comp s') (fun y v => m.2.1 _ (sk y v)) (a.alg x)
  choose! F hF using fun τ m => pull s' τ (st τ m) (st _ (aux_lem_26682 m))
  have aux_sym_6710 : ∀ τ ∈ u'.G ∅, ∀ σ : aux_sym_5908, (∀ x, s' (σ x) = τ (s' x)) → F τ = σ := fun τ m σ y =>
    RingEquiv.ext fun x => s'.injective ((hF τ m x).trans (y x).symm)
  have h_step_11980 : ∀ τ ∈ u'.G ∅, F τ ∈ aux_sym_6963 e := fun τ m f => s'.injective ((hF τ m _).trans (m.2.1 _ (sk _ ⟨f, rfl⟩)))
  have r' : u'.aux_sym_96 ∅ fun τ => ρ (F τ) := ⟨nofun, by beta_reduce; rw [aux_sym_6710 1 (map_one (k u') ▸ aux_sym_9338 u' 1) 1 fun _ => rfl, r.1], fun σ v τ w => by
    beta_reduce
    rw [← r.2.1 _ (h_step_11980 σ v) _ (h_step_11980 τ w), aux_sym_6710 (σ * τ) ⟨fun x => (v.1 _).trans (w.1 x), fun x y => (congrArg σ (w.2.1 x y)).trans (v.2.1 x y),
      nofun⟩ (F σ * F τ) fun x => (hF σ v _).trans (congrArg σ (hF τ w x))], fun ε y => by
    obtain ⟨b, -, c⟩ := r.2.2 ε y
    exact ⟨b.image s', Finset.forall_mem_image.2 fun x _ => aux_lem_2838 s' sk (a.alg x), fun σ v w => c _ (h_step_11980 σ v) fun x y =>
      s'.injective ((hF σ v x).trans (w _ (Finset.mem_image_of_mem _ y)))⟩⟩
  have := congrArg (ι u') (q u' s' _ (fun f => (aux_sym_3644 f).symm ▸ g1 f) r' fun σ _ τ w y =>
    congrArg ρ (aux_sym_6710 τ w σ fun x => (y ⟨x, trivial⟩ ⟨_, trivial⟩ rfl).symm))
  rw [aux_lem_7174 (M u'), map_zero, un u' _ _ _ r' (aux_sym_10091 p _ _ (f₁.comp (R.a g₀).toAlgHom) _ _ _ _ (fun x => (n₁ _).trans_eq (T'.iso g₀ x))
    (fun N m => (b₁ N m).imp fun N' m' => ⟨m'.1, fun σ v => ?_⟩) h_step_35557)] at this
  · exact (MvPolynomial.comp_aeval_apply (fun i : Fin n × Fin n => Ψ i.1 i.2) (f₁.comp (R.a g₀).toAlgHom) Q).trans this
  obtain ⟨g, c1, c2, aux_sym_10146, aux_sym_10046⟩ := m'.2 σ v
  have aux_sym_4544 : ∀ x, s (l g x) = k u' σ (s x) := fun x => by
    obtain ⟨⟨_, d, rfl⟩, d0, i⟩ := (a.alg x).exists_integral_multiple
    have := aux_sym_10146 ⟨e d * x, (a.int _).2 i⟩ ⟨_, (a.int _).2 (i.map (⟨(l g).toRingHom, fun ⟨_, f, y⟩ => y ▸ (aux_sym_6360 g).1 f⟩ : ℂ →ₐ[e.range] ℂ))⟩ rfl
    change k u' σ (s (e d * x)) = s (l g (e d * x)) at this
    rw [map_mul, map_mul, map_mul, map_mul, (aux_sym_6360 g).1, (aux_sym_9338 u' σ).2.1 _ ((u'.hW _).1 (g1 d).1).1] at this
    exact (mul_left_cancel₀ ((map_ne_zero s).2 fun y => d0 (Subtype.ext y)) this).symm
  refine ⟨g₀⁻¹ * g * g₀, (T'.aux_sym_9307 N m).1.conj_mem' _ c1 _, congrArg (fun σ => aux_decl_331 (ρ σ)) (aux_sym_6710 _ (aux_sym_9338 u' σ) _ fun x => ?_),
    by rw [c2, map_mul, map_mul, map_inv, inv_mul_cancel_comm], fun x => ?_⟩
  · change s ((l g₀ * l _) x) = _
    rw [← map_mul, mul_assoc, mul_inv_cancel_left, map_mul]
    exact aux_sym_4544 _
  · change f₁ ((R.a g₀ * R.a _) x) = _
    rw [← map_mul, mul_assoc, mul_inv_cancel_left, map_mul]
    exact aux_sym_10046 _

end aux_sym_6671.AuxNs3605.J
