import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixSubfield7

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.AuxNs2628
open aux_sym_6671 AuxNs6218 Filter Topology MvPolynomial Matrix Metric
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 mvpolyComplexCoeffDef_14 AuxNs400 aux_decl_367 aux_sym_138)
open aux_sym_2832 (co aux_sym_10858 DetComplexDerivStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {h_step_43110 : Finset (Finset (aux_sym_9078.aux_sym_6119 g M))} {l : B.L r} {x z : B.P r}
theorem _root_.AuxNs5269.aux_lem_31783 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (q : AuxNs5269.finrankSubfieldComplexDef aux_sym_6518) (aux_sym_822 : AuxNs5269.auxDef_7684 aux_sym_6518) (aux_sym_10673 : AuxNs5269.auxDef_9456 aux_sym_6518) : AuxNs5269.subfieldComplexDef_13 aux_sym_6518 := fun g =>
  AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (AuxNs893.AuxNs873.aux_decl_400 (q g) (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_822 g) (aux_sym_10673 g))))
  fun M _ ⟨⟨c, h_step_43110, hg⟩, q, aux_sym_822, aux_sym_10673⟩ r 𝔲 𝒟 aux_sym_9946 B κ _ θ 𝒯 s l x n => by
  have b := a.b.aux_sym_9596 g r M c h_step_43110 hg
  obtain ⟨⟨h_step_6179, aux_sym_1403⟩, q, -⟩ := q r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := AuxNs1671.L.aux_eq_lem_16618 a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (aux_sym_5046 B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (aux_sym_5527 B.E.n) := Units.val_injective.countable
  refine aux_sym_8621 a.G a.k aux_sym_1403 hW (fun η : B.E.aux_sym_5807 3 => {z | z.1 ∈ aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 z ∈ aux_sym_47 η.1 '' B.E.aux_sym_179 (AuxNs1671.L.aux_sym_4565 l) (B.aux_decl_311 x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, aux_sym_9222⟩ := aux_sym_6671.aux_sym_122.aux_sym_79 y.lv y.aux_sym_6849 (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 p ∈ aux_sym_47 η.1 '' B.E.aux_sym_179 (AuxNs1671.L.aux_sym_4565 l) (B.aux_decl_311 x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, aux_sym_8753, -⟩ := (a.l.fld_256 g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.aux_sym_5791 _ _ _ t1).1 _ p2
    have aux_sym_10535 : aux_sym_5787 (B := B) (l.1, (AuxNs1671.L.aux_sym_4565 l).map (aux_sym_5088 η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, aux_sym_5420, -⟩, -⟩ := aux_sym_1247 g r B _ p aux_sym_10535
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨aux_sym_8753.ge h.1, (aux_sym_6671.aux_sym_122.aux_eq_lem_15017 p2.2).ge (t2.le h.2)⟩, fun w hw => complex_analytic_lem_111 a y s (aux_sym_5420 w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 aux_sym_10535).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (AuxNs1671.L.aux_eq_lem_13396 a aux_sym_10535.1.2.1).le.trans ((add_le_add (AuxNs1671.L.aux_eq_lem_8529 a n.1 p1).le
      ((AuxNs1671.L.aux_le_lem_2017 inf_le_left).trans (v2.trans aux_sym_9222).le)).trans (AuxNs1671.L.aux_eq_lem_13396 a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := aux_sym_10673 r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (aux_sym_2838 (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← aux_sym_2832.aux_lem_5346 p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (aux_sym_2832.aux_sym_324 _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have aux_sym_874 : aux_sym_5591 (aux_sym_2838 (co M) θ ((T', z.2) : B.P r)) (aux_sym_2838 (co M) θ z) :=
    aux_lem_2304 (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, aux_sym_6589, e⟩ := aux_subset_lem_180 (((q ⊤).1 _).1 (aux_sym_822 r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s _ ((y.aux_sym_1389 B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, aux_sym_6671.aux_sym_122.subset_of_subgroup_lem_4 _ _ (w' w hw)⟩)
    (aux_mem_lem_138 hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (aux_lem_7253 aux_sym_874))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, aux_sym_6589, e.symm⟩, aux_sym_874⟩
theorem _root_.AuxNs5269.aux_lem_11204 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (y : AuxStruct44) (aux_sym_4537 : AuxNs5269.auxDef_4306 aux_sym_6518) : AuxNs5269.aux_decl_490 aux_sym_6518 := fun t l1 aux_sym_1247 q lc aux_sym_3501 g =>
  AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_4537 g) (AuxNs893.AuxNs873.aux_decl_400 (q g) (aux_sym_3501 g))))
  fun M m0 ⟨⟨c, h_step_43110, hg⟩, aux_sym_4537, q, aux_sym_3501⟩ r 𝔲 𝒟 aux_sym_9946 B κ _ θ 𝒯 s l x n u => by
  have b := a.b.aux_sym_9596 g r M c h_step_43110 hg
  obtain ⟨⟨h_step_4764, aux_sym_6072⟩, -⟩ := aux_sym_4537 r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s
  obtain ⟨⟨h_step_6179, aux_sym_1403⟩, q, -⟩ := q r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := aux_sym_3501 r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, aux_sym_3836, z, -, im, aux_sym_5420, inj, -⟩, -⟩ := aux_sym_1247 g r B l x n
  obtain ⟨-, hW, aux_sym_3055, -⟩ := ((l1 g r B).2 l x).2 n
  have aux_sym_6682 : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have h_step_29963 : AuxNs6218.aux_sym_1032 M (aux_sym_179 l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := aux_le_lem_4742 a y t aux_sym_9946 u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := aux_sym_84 a.G a.k aux_sym_1403 hW op aux_sym_3836 z im
    (fun w hw => complex_analytic_lem_111 a y s (aux_sym_5420 w hw) ((op.eventually_mem hw).mono fun w u => aux_sym_6682 ⟨w, u, rfl⟩))
    (fun w hw => aux_sym_8220 a y b s op aux_sym_6682 aux_sym_5420 hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := aux_sym_8427 y b s m0 aux_sym_9946 hp h0
      obtain ⟨q, hq, q0, e⟩ := aux_sym_205 (aux_sym_1588 a y t lc m0 aux_sym_9946 n s1 s2) (fun _ h => aux_sym_1403.ne _ (s1 h.2))
        (fun c => (continuous_lem_101 a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := aux_mem_lem_1600 a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨aux_subset_lem_64 (Set.singleton_subset_iff.2 hz) o, k⟩, (aux_decl_321 b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := aux_mem_lem_1600 a hW hq.1
      exact ⟨w, hw, aux_lem_29024 ((aux_decl_321 b s (hW hw) (s1 hq.2)).2 o) (aux_lem_28525 q0 h0 e)⟩
  obtain ⟨aux_sym_8367, fl, -⟩ := F K₀ c₀ r₀
  have e : aux_sym_364 (B.X r) (aux_sym_2838 (co M) θ) (aux_sym_179 l x) = AuxNs6218.aux_sym_1032 M (aux_sym_179 l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact aux_subset_lem_64 (Set.singleton_subset_iff.2 hw) ((aux_decl_321 b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := aux_mem_lem_1600 a hW hp
      exact aux_mem_lem_138 ⟨hW hw, fun _ _ h => h w hw⟩ (h_step_29963 hp) ((aux_decl_321 b s (hW hw) (h_step_29963 hp)).2 o)
  rw [e] at aux_sym_8367
  have un : ∀ (l' : B.L r) p, aux_sym_2832.aux_decl_215 g 𝔲 ≤ l'.1 → aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) p ⊆ aux_sym_179 l' p := fun _ _ h _ v =>
    ⟨aux_sym_2832.aux_subset_lem_45 h _ v.1, AuxNs1671.L.aux_subset_lem_45 bot_le v.2⟩
  have h_step_36247 : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) (AuxNs6218.aux_sym_1032 M (aux_sym_179 l x)) := ⟨((q ⊤).1 _).2 ⟨aux_sym_8367.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := aux_le_lem_4742 a y t aux_sym_9946 u' v (aux_sym_3055 w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (aux_sym_3055 w hw).2.1.le hw', rfl⟩⟩, aux_sym_8367.2.1,
    fun Y Z h h' => aux_sym_8367.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨h_step_36247, ?_⟩
  obtain ⟨S, cS, d⟩ := subfield_complex_eq_lem a.G a.k aux_sym_6072 h_step_36247
  obtain ⟨-, -, p, hp, sub, aux_sym_5381⟩ := F _ (aux_sym_4293 (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (aux_sym_1403.ne z (hW hz)) (aux_sym_1403.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (aux_mem_lem_2483 hp)
    (Set.Subset.trans (e.ge.trans (aux_subset_lem_180 (aux_sym_2832.of_complex_lem_416 (Set.subset_univ _) (aux_sym_2832.aux_lem_14958 _ _ _ _)) sub))
      (aux_sym_2832.aux_lem_18486 (((q _).1 _).1 (aux_sym_2832.aux_lem_14958 _ _ _ _)).1 (aux_sym_2832.mem_of_complex_lem_189 _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (aux_sym_3055 p hp).2.1.le).trans sub)).symm.trans aux_sym_5381)
theorem _root_.AuxNs5269.aux_lem_24581 {aux_sym_6518 : ℕ} (a : AuxStruct182) (y : AuxStruct44) (t : auxDef_6380) (l1 : finrankDef_40) (aux_sym_4537 : AuxNs5269.auxDef_4306 aux_sym_6518) (al : AuxNs5269.auxDef_11638 aux_sym_6518) : AuxNs5269.iUnionDef_5 aux_sym_6518 := fun g =>
  AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_4537 g) (al g)) fun M _ ⟨aux_sym_4537, al⟩ r 𝔲 𝒟 aux_sym_9946 B κ _ θ 𝒯 s => by
  obtain ⟨⟨h_step_4764, aux_sym_1403⟩, -⟩ := aux_sym_4537 r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s
  have aux_sym_8367 : ∀ S, aux_sym_10315 M 𝔲 S → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 aux_sym_9946 B κ θ 𝒯 s l x n u).1
  refine ⟨⟨aux_sym_8367, fun W w => ?_⟩, fun W 𝒞 w => aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 w⟩
  have aux_sym_4220 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, aux_sym_8799⟩, aux_sym_3⟩ := (a.G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1.wf {S | aux_sym_10315 M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (aux_sym_4220 h₁).1).1.aux_sym_9307 a.l, AuxNs1671.L.aux_lem_4089 (aux_sym_4220 h₁), fun _ _ _ _ => trivial, fun _ _ => aux_sym_6671.L.aux_lem_29828⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (aux_sym_4220 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => aux_mem_lem_2483 ⟨(p2 _ (aux_sym_4220 h₁).1).2.1.ge (aux_sym_4220 h).1, AuxNs1671.L.aux_lem_4089 (aux_sym_4220 h), aux_sym_6671.L.aux_lem_29828⟩⟩ fun S h => (aux_sym_8367 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, aux_sym_8799⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_step_45506⟩
  have : Countable (aux_sym_5046 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (aux_sym_5527 B.D.n) := Units.val_injective.countable
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (aux_sym_9078.aux_sym_6975 (g + r) → aux_sym_9078.aux_sym_6975 (g + r) → ℤ))
  have : Countable (aux_sym_9078.aux_sym_5458 (g + r)) := Subtype.countable
  have aux_sym_8729 := (((l1 g r B).2 l x).2 n).2.1
  have aux_sym_5471 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M, (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z).Nonempty →
      aux_sym_10315 M 𝔲 (AuxNs6218.aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, aux_sym_10153⟩ := aux_le_lem_4742 a y t aux_sym_9946 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := AuxNs1671.L.aux_sym_8084 a a1 aux_sym_8407
    exact ⟨_, v, c1, le_inf u (aux_sym_10153 _ u'), by rw [c2, a2, aux_sym_6691, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 w ((Set.to_countable
    {p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M | (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z).Nonempty}).image
      fun p => AuxNs6218.aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_8367 _ (key p hp)).1) fun v aux_sym_6589 => by
    obtain ⟨p, hp, o, o'⟩ := aux_mem_lem_1600 a aux_sym_8729 (aux_sym_8799 aux_sym_6589)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := aux_lem_19605 a aux_sym_5471 (aux_subset_lem_64 (Set.singleton_subset_iff.2 (h_step_45506 aux_sym_6589)) o)
    have m : p ∈ aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (aux_sym_3 ⟨key p hp, c⟩ (aux_subset_lem_64 Set.inter_subset_left)) ((aux_subset_lem_64 ?_).trans (aux_lem_19605 a aux_sym_5471))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end AuxNs1671.AuxNs2628
end
