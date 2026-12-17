import Proofs.Padic.PadicIdealLocalizationEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs3605.AuxNs152
open AuxNs2111 Finset aux_sym_3900
variable {p : ℕ} [Fact p.Prime] {u u' : aux_sym_10408 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem aux_decl_142 (F : ℕ → Subfield ℂ) (aux_sym_1403 : Monotone F) (al : ∀ j (x : ℂ), IsAlgebraic (F j) x) [Algebra.IsAlgebraic ↥(⨆ j, F j) ℂ]
    (b : Finset ℂ) : ∀ᶠ j in Filter.atTop, ∀ z ∈ Subfield.closure (F j ∪ b : Set ℂ), z ∈ ⨆ j, F j → z ∈ F j := by
  have q : ∀ c : ↥(⨆ j, F j), ∀ᶠ j in Filter.atTop, c.1 ∈ F j := fun c =>
    ((Subfield.mem_iSup_of_directed aux_sym_1403.directed_le).1 c.2).elim fun i h => (Filter.eventually_ge_atTop i).mono fun j l => aux_sym_1403 l h
  have le := le_iSup F
  generalize ⨆ j, F j = K at *
  let L := IntermediateField.adjoin K (b : Set ℂ)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let v := Module.finBasis K L
  have q' : ∀ z : L, ∀ᶠ j in Filter.atTop, ∀ i, (v.repr z i).1 ∈ F j := fun z => Filter.eventually_all.2 fun i => q _
  filter_upwards [q' 1, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => q' (v i * v k),
    Filter.eventually_all.2 fun x : b => q' ⟨x, IntermediateField.subset_adjoin _ _ x.2⟩] with j h1 h2 h3 z m m'
  let A : Subalgebra (F j) ℂ :=
    { carrier := {z | ∃ y : L, y.1 = z ∧ ∀ i, (v.repr y i).1 ∈ F j}
      add_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y + y', a ▸ a' ▸ rfl, fun i => by rw [map_add]; exact add_mem (c i) (c' i)⟩
      mul_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y * y', a ▸ a' ▸ rfl, fun l => by
        rw [← v.sum_repr y, ← v.sum_repr y', sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
          AddSubmonoidClass.coe_finset_sum]
        exact sum_mem fun i _ => sum_mem fun k _ => mul_mem (mul_mem (c i) (c' k)) (h2 i k l)⟩
      algebraMap_mem' := fun c => ⟨(⟨c, le j c.2⟩ : K) • 1, mul_one _, fun i => by rw [map_smul]; exact mul_mem c.2 (h1 i)⟩ }
  obtain ⟨y, a, c⟩ := (Subfield.closure_le (t := (A.toIntermediateField fun x h =>
    A.inv_mem_of_algebraic (x := ⟨x, h⟩) (al j x)).toSubfield)).2 (by
      rintro x (h | h)
      exacts [A.algebraMap_mem ⟨x, h⟩, ⟨_, rfl, h3 ⟨x, h⟩⟩]) m
  obtain rfl : y = (⟨z, m'⟩ : K) • 1 := Subtype.ext (a.trans (mul_one z).symm)
  obtain ⟨i, w⟩ := Finsupp.ne_iff.1 (v.repr.map_ne_zero_iff.2 (one_ne_zero (α := L)))
  have := c i
  rw [map_smul] at this
  exact mul_div_cancel_right₀ z (fun y => w (Subtype.ext y) : (v.repr 1 i).1 ≠ 0) ▸ div_mem this (h1 i)
def aux_sym_81 {G : Type} [Group G] (k : G →* aux_sym_5908) (S : Subring ℂ) (h : ∀ g, ∀ x ∈ S, k g x ∈ S) : G →* S ≃+* S :=
  .mk' (fun g => ⟨⟨fun x => ⟨_, h g _ x.2⟩, fun x => ⟨_, h g⁻¹ _ x.2⟩, fun x => Subtype.ext (show k g⁻¹ (k g x) = x by
    rw [map_inv]; exact (k g).symm_apply_apply _), fun x => Subtype.ext (show k g (k g⁻¹ x) = x by
      rw [map_inv]; exact (k g).apply_symm_apply _)⟩,
    fun _ _ => Subtype.ext (map_mul _ _ _), fun _ _ => Subtype.ext (map_add _ _ _)⟩) fun g g' =>
    RingEquiv.ext fun x => Subtype.ext (congrArg (· x.1) (map_mul k g g'))
def aux_sym_9820 (p j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ))
theorem aux_lem_21202 (j : ℕ) : IsPrimitiveRoot (aux_sym_9820 p j) (p ^ j) := Complex.isPrimitiveRoot_exp _ (pp j).ne'
theorem aux_eq_lem_5110 (j : ℕ) : aux_sym_9820 p (j + 1) ^ p = aux_sym_9820 p j := by
  have := aux_decl_444 (p := p)
  rw [aux_sym_9820, aux_sym_9820, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp; ring
theorem aux_sym_4076 (σ : aux_sym_5908) : complexDef_562 σ (cyclotomicCharacter ℂ p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pp i).ne'⟩
  exact (cyclotomicCharacter.spec p σ ζ h).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem padic_complex_iff_lem {σ : aux_sym_5908} {j : ℕ} : PadicInt.toZModPow j (cyclotomicCharacter ℂ p σ).1 = 1 ↔ σ (aux_sym_9820 p j) = aux_sym_9820 p j := by
  have o := aux_sym_4076 (p := p) 1 j _ (aux_lem_21202 j).pow_eq_one
  rw [map_one] at o
  rw [aux_sym_4076 σ j _ (aux_lem_21202 j).pow_eq_one, ← map_one (PadicInt.toZModPow (p := p) j)]
  exact ⟨fun h => (congrArg _ ((ZMod.val_cast_of_lt (PadicInt.appr_lt _ j)).symm.trans ((congrArg ZMod.val h).trans
    (ZMod.val_cast_of_lt (PadicInt.appr_lt _ j))))).trans o.symm, fun h => congrArg (Nat.cast : ℕ → ZMod (p ^ j))
      ((aux_lem_21202 j).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (h.trans o))⟩
variable (u e t) in
def aux_sym_4881 : Subgroup aux_sym_5908 where
  carrier := aux_sym_5986 u e t
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {a _} h h' => ⟨fun f => (congrArg a (h'.1 f)).trans (h.1 f), fun f => (congrArg a (h'.2 f)).trans (h.2 f)⟩
  inv_mem' := fun {a} h => ⟨fun f => a.symm_apply_eq.2 (h.1 f).symm, fun f => a.symm_apply_eq.2 (h.2 f).symm⟩
variable (u e t) in
def aux_sym_822 : aux_sym_4881 u e t →* ℤ_[p]ˣ := (cyclotomicCharacter ℂ p).comp (aux_sym_4881 u e t).subtype
theorem aux_iff_lem_1290 {g : aux_sym_4881 u e t} : g ∈ (aux_sym_822 u e t).ker ↔ ∀ j, g.1 (aux_sym_9820 p j) = aux_sym_9820 p j :=
  (Units.ext_iff.trans PadicInt.ext_of_toZModPow.symm).trans (forall_congr' fun j => by rw [← padic_complex_iff_lem, Units.val_one, map_one]; rfl)
abbrev aux_sym_5196 (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ) (j : ℕ) : Subfield ℂ := Subfield.closure (e.range ∪ {t j, aux_sym_9820 p j} : Set ℂ)
theorem aux_mono_lem_72 (h : aux_sym_9152 u e t) : Monotone (aux_sym_5196 e t) := monotone_nat_of_le_succ fun j => Subfield.closure_le.2 (by
  rintro _ (v | rfl | rfl)
  exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _,
    aux_eq_lem_5110 (p := p) j ▸ pow_mem (Subfield.subset_closure (.inr (.inr rfl))) _])
theorem eq_of_subfield_complex_lem_5 {j : ℕ} {b : Finset ℂ} {g : aux_sym_4881 u e t} (h : g.1 (aux_sym_9820 p j) = aux_sym_9820 p j) (h' : ∀ a ∈ b, g.1 a = a) {x : ℂ}
    (m : x ∈ Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ)) : g.1 x = x :=
  (Subfield.closure_le (t := g.1.toRingHom.eqLocusField (RingHom.id ℂ))).2 (Set.union_subset (Subfield.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [g.2.1 f, g.2.2 j, h])) h') m
theorem subfield_complex_mem_of_finset_lem (a : AuxNs4853 u e O) (h : aux_sym_9152 u e t) (b : Finset ℂ) {x : ℂ} (f : ∀ g ∈ (aux_sym_822 u e t).ker, (∀ a ∈ b, g.1 a = a) → g.1 x = x) :
    ∀ᶠ j in Filter.atTop, x ∈ Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ) := by
  have aux_sym_1403 : Monotone fun j => Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ) := fun _ _ l =>
    Subfield.closure_mono (Set.union_subset_union_left _ (aux_mono_lem_72 h l))
  obtain ⟨_, q⟩ := aux_decl_66 a _ aux_sym_1403 fun f => Subfield.subset_closure (.inl (Subfield.subset_closure (.inl ⟨f, rfl⟩)))
  generalize (⨆ j, Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ)) = F at *
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    have k : ∀ j, ∀ z ∈ (e.range ∪ {t j, aux_sym_9820 p j} : Set ℂ), σ z = z := fun j z m =>
      σ.commutes ⟨z, (q _).2 ⟨j, Subfield.subset_closure (.inl (Subfield.subset_closure m))⟩⟩
    f ⟨σ.toRingEquiv, fun f => k 0 _ (.inl ⟨f, rfl⟩), fun j => k j _ (.inr (.inl rfl))⟩ (aux_iff_lem_1290.2 fun j => k j _ (.inr (.inr rfl)))
      fun z m => σ.commutes ⟨z, (q _).2 ⟨0, Subfield.subset_closure (.inr m)⟩⟩
  exact ((q _).1 y.2).elim fun i m => (Filter.eventually_ge_atTop i).mono fun j l => aux_sym_1403 l m
theorem aux_sym_3641 (a : AuxNs4853 u e O) {u₀ : aux_sym_10408 p} (s₀ : O →+* ℂ) (h : ∀ x : O, x.1 ∈ e.range → s₀ x ∈ u₀.W) (x : O) : u₀.v.ν (s₀ x) ≤ 1 := by
  have l : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  obtain ⟨f, m, z⟩ := (a.int _).1 x.2
  exact mem_of_ring_hom_complex_lem_25 (s₀.comp (Subring.inclusion l)) (fun r => ((u₀.hW _).1 (h _ r.2)).2) ⟨f, m, by
    rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ _ x f = 0 from Subtype.ext ((Polynomial.hom_eval₂ f _ O.subtype x).trans z),
      map_zero]⟩
theorem aux_sym_842 (a : AuxNs4853 u e O) (g : AuxNs789 u e u' s) {x : ℂ} (m : x ∈ O) : u'.v.ν (s x) ≤ 1 :=
  aux_sym_3641 a (s.comp O.subtype) (fun _ ⟨f, y⟩ => (congrArg s y ▸ (g f).1 :)) ⟨x, m⟩

open Classical in
theorem aux_decl_33 (aux_sym_1009 : aux_sym_5720) (fr : auxDef_595) (sp : auxDef_13919) (h2 : 2 < p) (a : AuxNs4853 u e O) (h : aux_sym_9152 u e t) (g1 : AuxNs789 u e u' s) (g2 : ∀ j, s (t j) ∈ u'.K)
    (N : Subgroup (aux_sym_4881 u e t)) [N.Normal] [N.FiniteIndex] (b : Finset ℂ) (aux_sym_8407 : ∀ σ ∈ aux_sym_5986 u e t, ∀ x ∈ b, σ x ∈ b)
    (aux_sym_3389 : ∀ x ∈ b, x ∈ O) (aux_sym_6691 : ∀ g ∈ N, ∀ x ∈ b, g.1 x = x) (aux_sym_5404 : ∀ g ∈ (aux_sym_822 u e t).ker, g ∉ N → ∃ (m k : ℕ) (x y : Fin k → ℂ),
      (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m) :
    ∃ (j n : ℕ) (x y : Fin (n + 1) → ℂ), (∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ AuxNs231 p O ∧ w ∈ Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ) ∧
      ∀ g ∈ (aux_sym_822 u e t).ker, u'.v.ν (s (g.1 w)) ≤ p) ∧ (∀ g ∈ (aux_sym_822 u e t).ker, ∑ i, x i * g.1 (y i) = if g ∈ N then 1 else 0) ∧
      ∑ᶠ c : (aux_sym_822 u e t).ker ⧸ N.subgroupOf (aux_sym_822 u e t).ker, c.out.1.1 (y 0) = 1 := by
  have aux_sym_1323 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize hH : (aux_sym_822 u e t).ker = H at aux_sym_5404 ⊢
  have kf : ∀ g : H, ∀ j, g.1.1 (aux_sym_9820 p j) = aux_sym_9820 p j := fun g => aux_iff_lem_1290.1 (hH ▸ g.2)
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  have on : ∀ c : H ⧸ N.subgroupOf H, c ≠ 1 → c.out.1 ∉ N := fun c z m => z (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  obtain ⟨r, aux_sym_6612, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ #({1}ᶜ : Finset (H ⧸ N.subgroupOf H)) := by
    obtain ⟨r, l, m⟩ := ((((continuous_pow #({1}ᶜ : Finset (H ⧸ N.subgroupOf H))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
      (inv_lt_one_of_one_lt₀ aux_sym_1323)).and (lt_mem_nhds one_pos)).exists_lt
    exact ⟨r, m.2, l, m.1⟩
  choose! z z0 aux_sym_7014 aux_sym_619 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => sp p u e t O h2 a h u' s b r g1 g2 r1 aux_sym_8407 _ c.out.1.2
    (MonoidHom.mem_ker.1 (hH ▸ c.out.2 : c.out.1 ∈ (aux_sym_822 u e t).ker) ▸ aux_sym_4076 (p := p) c.out.1.1) (by
      obtain ⟨m, k, x, y, v, q⟩ := aux_sym_5404 _ c.out.2 (on c w)
      by_contra! f
      exact pow_ne_zero m aux_decl_444 (q.symm.trans (sum_eq_zero fun i _ => by rw [f _ (v i).2, sub_self, mul_zero])))
  obtain ⟨_, -⟩ := aux_decl_66 a _ (aux_mono_lem_72 h) fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := ((aux_decl_142 _ (aux_mono_lem_72 h) (fun j x => J.aux_lem_2838 (RingHom.id ℂ) (fun _ m => Subfield.subset_closure (.inl m)) (a.alg x))
    b).and (Filter.eventually_all.2 fun c : {c : H ⧸ N.subgroupOf H // c ≠ 1} => subfield_complex_mem_of_finset_lem a h b (x := z c) fun g v w =>
      aux_sym_7014 c c.2 _ g.2 (MonoidHom.mem_ker.1 v ▸ aux_sym_4076 (p := p) g.1) w)).exists
  obtain ⟨O', _, _, _, e', i', r'⟩ := aux_sym_1009 p u e t O h2 a h j _ (aux_lem_21202 j).pow_eq_one
  have le : e.range ≤ e'.range := fun x v => r'.ge (Subring.subset_closure (.inl v))
  obtain ⟨n, x, x0, li, aux_sym_7584⟩ := (fr O' e' b i' fun x v => (of_subring_complex_lem_5 le ((a.int _).1 (aux_sym_3389 x v))).isAlgebraic).2
  have aux_sym_8154 : e'.range ≤ O := r'.trans_le (le_of_complex_lem_65 a h j (aux_lem_21202 j).pow_eq_one)
  have aux_sym_8801 : ∀ y ∈ e'.range, y ∈ Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ) ∧ ∀ g : H, g.1.1 y = y := fun y v =>
    have w := Subfield.subring_closure_le _ (r'.le v)
    ⟨Subfield.subset_closure (.inl w), fun g => eq_of_subfield_complex_lem_5 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w))⟩
  let S := O ⊓ (Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ)).toSubring
  replace aux_sym_7584 : ∀ y, y ∈ Submodule.span e'.range (Set.range x) ↔ y ∈ S := fun y => (aux_sym_7584 y).trans
    ⟨fun v => ⟨mem_of_complex_lem_59 a (of_subring_complex_lem_5 aux_sym_8154 v.2), Subfield.closure_le.2 (Set.union_subset (fun y v => (aux_sym_8801 y v).1) fun _ v =>
      Subfield.subset_closure (.inr v)) v.1⟩, fun v => ⟨Subfield.closure_le.2 (Set.union_subset (Subfield.closure_le.2 fun y v =>
        Subfield.subset_closure (.inl (r'.ge (Subring.subset_closure v)))) fun _ v => Subfield.subset_closure (.inr v)) v.2,
      of_subring_complex_lem_5 le ((a.int _).1 v.1)⟩⟩
  let α : H ⧸ N.subgroupOf H →* S ≃+* S := QuotientGroup.lift _ (aux_sym_81 ((aux_sym_4881 u e t).subtype.comp H.subtype) S fun g y v =>
    ⟨aux_sym_3919 a g.1.2.1 v.1, (Subfield.closure_le (t := Subfield.comap g.1.1.toRingHom
      (Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ)))).2 (Set.union_subset (fun y w =>
      (congrArg (· ∈ Subfield.closure (aux_sym_5196 e t j ∪ b : Set ℂ)) (eq_of_subfield_complex_lem_5 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w)))).mpr (Subfield.subset_closure (.inl w)))
      fun y w => Subfield.subset_closure (.inr (aux_sym_8407 _ g.1.2 y w))) v.2⟩) fun g v =>
    RingEquiv.ext fun y => Subtype.ext (eq_of_subfield_complex_lem_5 (kf g j) (aux_sym_6691 _ v) y.2.2)
  have h_step_17806 : ∀ (g : H) y, (α g y).1 = g.1.1 y := fun _ _ => rfl
  have h_step_17987 : ∀ c y, (α c y).1 = c.out.1.1 y := fun c y => by rw [← h_step_17806, QuotientGroup.out_eq']
  have bs : ∀ y ∈ b, y ∈ S := fun y v => ⟨aux_sym_3389 y v, Subfield.subset_closure (.inr v)⟩
  choose! m k aux_sym_4166 aux_sym_6666 v1 v2 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => aux_sym_5404 _ c.out.2 (on c w)
  have : ∀ c, c ≠ 1 → ∃ d ∈ Ideal.span (Set.range fun y => α c y - y), r < u'.v.ν (s d.1) := fun c w =>
    ⟨_, Ideal.subset_span ⟨⟨z c, z0 c w, aux_sym_4350 ⟨c, w⟩⟩, rfl⟩, (aux_sym_619 c w).trans_eq (congrArg (fun y => u'.v.ν (s (y - _))) (h_step_17987 c ⟨z c, z0 c w, aux_sym_4350 ⟨c, w⟩⟩).symm)⟩
  choose! d d1 d2 using this
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ := aux_decl_343 α (fun i => ⟨x i, (aux_sym_7584 _).1 (Submodule.subset_span ⟨i, rfl⟩)⟩) (Subtype.ext x0) (fun c f q i =>
    Subtype.ext (congrArg (fun z : e'.range => z.1) (Fintype.linearIndependent_iff.1 li (fun i => ⟨c i, r'.ge (aux_lem_415 aux_sym_1009 fr h2 a h j
      (aux_lem_21202 j).pow_eq_one (c i).2.1 (aux_sym_7167 _ (c i).2.2 ((subfield_complex_mem_of_finset_lem a h ∅ fun g v _ => congrArg Subtype.val
        (f i (⟨g, hH ▸ v⟩ : H))).exists.elim fun l w => le_iSup (aux_sym_5196 e t) l (by simpa using w))))⟩)
      ((sum_congr rfl fun i _ => mul_comm _ _).trans ((map_sum S.subtype _ _).symm.trans (congrArg Subtype.val q))) i))) (fun y => by
    obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((aux_sym_7584 y).2 y.2)
    exact ⟨fun i => ⟨c i, aux_sym_8154 (c i).2, (aux_sym_8801 _ (c i).2).1⟩, fun i g => Subtype.ext ((h_step_17987 g _).trans ((aux_sym_8801 _ (c i).2).2 _)),
      Subtype.ext ((map_sum S.subtype _ _).trans ((sum_congr rfl fun i _ => mul_comm _ _).trans q)).symm⟩) (fun c => p ^ m c) d (fun c w => ⟨by
    rw [show (p : S) ^ m c = ∑ i, ⟨_, bs _ (v1 c w i).1⟩ * (α c ⟨_, bs _ (v1 c w i).2⟩ - ⟨_, bs _ (v1 c w i).2⟩) from
      Subtype.ext (by simp [h_step_17987, v2 c w])]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), d1 c w⟩) fun c g => by simp
  rw [prod_pow_eq_pow_sum] at aux_sym_2778 y2 h_step_28263
  generalize ∑ c ∈ {1}ᶜ, m c = M at aux_sym_2778 y2 h_step_28263
  have pm := pow_ne_zero M (aux_decl_444 (p := p))
  refine ⟨j, n, x, fun i => (Y i).1 / p ^ M, ?_, fun g v => ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · have := (aux_sym_7584 _).1 (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨le_of_subring_complex_lem_3 this.1, this.2, fun g _ => (aux_sym_842 a g1 (aux_sym_3919 a g.2.1 this.1)).trans aux_sym_1323.le⟩
    refine ⟨⟨M, (mul_div_cancel₀ _ pm).symm ▸ (Y i).2.1⟩, div_mem (Y i).2.2 (pow_mem (natCast_mem _ p) M), fun g v => ?_⟩
    obtain ⟨Z, q⟩ := h_step_28263 (⟨g, v⟩ : H) i
    have l := aux_sym_842 a g1 Z.2.1
    rw [show Z.1 = (∏ c ∈ {1}ᶜ, (d c).1) * g.1 ((Y i).1 / p ^ M) by
      rw [map_div₀, map_pow, map_natCast, ← mul_div_assoc, eq_div_iff pm, mul_comm]
      simpa [h_step_17806] using congrArg Subtype.val q.symm, map_mul, map_mul, map_prod, map_prod] at l
    rw [← inv_mul_le_one₀ (one_pos.trans aux_sym_1323)]
    refine (mul_le_mul_of_nonneg_right (r2.trans ?_) (u'.v.ν.nonneg _)).trans l
    rw [← prod_const]
    gcongr with c w
    exact (d2 c (by simpa using w)).le
  · have := congrArg Subtype.val (aux_sym_2778 (⟨g, v⟩ : H))
    simp only [map_div₀, map_pow, map_natCast, ← mul_div_assoc, ← sum_div, div_eq_iff pm]
    simpa [h_step_17806, apply_ite Subtype.val, Subgroup.mem_subgroupOf] using this
  · simp only [finsum_eq_sum_of_fintype, map_div₀, map_pow, map_natCast, ← sum_div, div_eq_iff pm]
    simpa [h_step_17987] using congrArg Subtype.val y2

end aux_sym_6671.AuxNs3605.AuxNs152
