import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def AuxNs4199 (cls : AuxNs2220) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : AuxNs462 g r M 𝔲) 𝔮 T₀, aux_sym_7570 𝔮 T₀ → aux_decl_215 g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀)) → aux_sym_5355 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)) q, (∀ m, p m ∈ aux_sym_10858 g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀)) → D.AuxNs6770 F.aux_sym_4014 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 q) ≤ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 (p m))

theorem aux_mem_lem_2757 (l : aux_sym_3875) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : aux_decl_215 g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, auxDef_2505 A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.aux_sym_1008 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.aux_sym_1008 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.aux_sym_1008 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem finrank_eq_lem_67 (G : AuxStruct184) (l : aux_sym_3875) {M : ℕ} {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (ha : D.aux_sym_9507) {T : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) : D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 T) = (aux_sym_5355 (aux_sym_2974 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.aux_sym_7125 T := by
  have e : D.aux_sym_7125 T = D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 T) := rfl
  rw [AuxNs462.aux_eq_lem_8918 G ha.1 F.aux_sym_4014 hT, ← AuxNs462.finrank_eq_lem_9 l ha hT, e]; push_cast; ring

theorem aux_sym_302 (G : AuxStruct184) (l : aux_sym_3875) {cls : AuxNs2220} (st : AuxNs99 cls) {M n : ℕ} (alg : ∀ 𝔲 (D : AuxNs462 g r M 𝔲), D.aux_sym_9507)
    (ih : AuxNs4199 cls g r M n) {𝔲 aux_sym_2540 : Sub r} {D : AuxNs462 g r M 𝔲} {D₁ : AuxNs462 g r M aux_sym_2540} {𝔮 h_step_41492 𝔟 h_step_15204 : Lie (g + r)}
    {T₀ q q' : aux_sym_3628 (g + r)} (h₀ : aux_sym_7570 𝔮 T₀) (hn : aux_sym_5355 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : h_step_41492 ≤ 𝔮)
    (s : AuxNs386 h_step_41492 𝔟 h_step_15204 aux_sym_2540) (hu : aux_decl_215 g 𝔲 ≤ 𝔟) (hc : cls g r M aux_sym_2540 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀))) (hq : aux_sym_7570 h_step_41492 q)
    (hb : Module.finrank ℚ 𝔲 < aux_sym_5355 𝔟 q) (w : q' ∈ aux_sym_179 𝔟 q) (aux_sym_6480 : aux_sym_7570 h_step_15204 q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → aux_sym_3628 (g + r)}
    (lim : D₁.AuxNs6770 F.aux_sym_4014 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ aux_sym_179 𝔟 (a m) ∧ a m ∈ aux_sym_10858 g r ∧ aux_sym_7570 h_step_15204 (a' m) ∧
      D₁.aux_sym_7125 (a' m) = 0 ∧ aux_sym_5355 𝔟 q + D₁.aux_sym_7125 q' + D.aux_sym_7125 (a m) ≤ aux_sym_5355 (𝔟 ⊓ aux_sym_2974 𝔲 (a m)) (a m) + D.aux_sym_7125 q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 q) ≤ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 (a m)) := by
  obtain ⟨a'', h1, h2⟩ := eventually_filter_exists_lem_3 (P := fun x => aux_sym_7570 h_step_15204 x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.AuxNs6770 F.aux_sym_4014 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨mem_of_complex_lem_189 _ _ (h1 m).1, mem_of_complex_lem_189 _ _ (h1 m).1⟩)
  obtain ⟨m1, aux_sym_1112, -⟩ := l.fld_1646 g r _ _ _ 𝔲 aux_sym_2540 q q' s hu hq w aux_sym_6480
  have e1 := h₀.aux_eq_lem_13396 l (hq.up le h₀.2.1)
  have e2 := aux_le_lem_2017 le q
  have aux_sym_7858 := aux_le_lem_2017 (inf_le_left : 𝔟 ⊓ aux_sym_2974 𝔲 q ≤ 𝔟) q
  have := ih aux_sym_2540 D₁ h_step_15204 q' aux_sym_6480 (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (aux_subset_lem_64 _ fun T h => h₀.aux_lem_26489.2
      ((aux_sym_6480.aux_lem_26489.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => aux_mem_lem_2483 _ (aux_sym_6480.aux_lem_26489.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := h
  have am : aux_sym_7570 h_step_41492 (a m) := ⟨aux_sym_9368, hq.2.1, by
    simpa using (aux_sym_13 h_step_41492).sub_mem (aux_lem_27600 s.le.2.2.1 aux_sym_9616.2.2) (aux_lem_27600 s.le.1 x1.2)⟩
  obtain ⟨aux_sym_9946, -⟩ := l.fld_1646 g r _ _ _ 𝔲 aux_sym_2540 _ _ s hu am x1 aux_sym_9616
  rw [e, finrank_eq_lem_67 G l (alg _ _) aux_sym_6480.1, finrank_eq_lem_67 G l (alg _ _) aux_sym_9616.1] at hm
  rw [finrank_eq_lem_67 G l (alg _ _) hq.1, finrank_eq_lem_67 G l (alg _ _) aux_sym_9368]
  omega

theorem aux_lem_17013 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10150 : subfieldComplexEventuallyDef) (wz : auxDef_2668) (aux_sym_6407 : auxDef_13518) : auxDef_3543 := by
  intro cls st ar g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (b.fld_134 g) (AuxNs1460.aux_decl_400 (b.fld_2600 g) (AuxNs1460.aux_decl_400 (b.fld_2453 g) (AuxNs1460.aux_decl_400 (wz g) (AuxNs1460.aux_decl_400 (aux_sym_6407 g)
    (AuxNs1460.aux_decl_400 (b.fld_295 g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, aux_sym_6407, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : AuxNs462 g r M 𝔲), D.aux_sym_9507 := al r
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)) => aux_sym_10150 g r M c 𝒯 hg F.aux_sym_4014 𝒰 p inferInstance le_rfl
  have h_step_43764 : ∀ 𝔲 (D : AuxNs462 g r M 𝔲), ∀ T ∈ aux_sym_10858 g r, D.aux_sym_7125 T = aux_sym_332 F.aux_sym_4014 (D.θ T) := fun 𝔲 D T hT =>
    (((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.1 F.aux_sym_4014).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, AuxNs4199 cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.fld_1691 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := aux_le_lem_2017 hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, aux_sym_7570 (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → aux_decl_215 g 𝔲 ≤ 𝔟 → ∃ h_step_15204 aux_sym_2540, AuxNs386 (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_step_15204 aux_sym_2540 ∧
          cls g r M aux_sym_2540 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀)) ∧ Nonempty (AuxNs462 g r M aux_sym_2540) := fun 𝔟 T hT h1 h2 => by
        have aux_sym_6784 := hT.up inf_le_left h₀.2.1
        obtain ⟨h_step_15204, aux_sym_2540, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left aux_sym_6784 (by rw [h₀.aux_eq_lem_15017 aux_sym_6784])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨h_step_15204, aux_sym_2540, s, c', mu r aux_sym_2540 (aux_mem_lem_2757 l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → aux_sym_3628 (g + r)) q, (∀ m, p m ∈ aux_sym_10858 g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀) ∧ 0 < D.aux_sym_7125 (p m)) → D.AuxNs6770 F.aux_sym_4014 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 q) ≤ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.aux_sym_7125 (p m) = z)
          (Set.finite_Iic (D.aux_sym_7125 q))).1 (hl.mono fun m h => ⟨_, D.aux_lem_17863 G (aux_lem_18486 (aux_lem_14958 _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := eventually_filter_exists_lem_3 (P := fun x => aux_sym_7570 𝔮 x ∧ D.aux_sym_7125 x = z)
          (Q := fun m x => D.aux_decl_367 F.aux_sym_4014 x = D.aux_decl_367 F.aux_sym_4014 (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, aux_sym_3994⟩ := h
            have : D.aux_decl_367 F.aux_sym_4014 (p m) = D.aux_decl_367 F.aux_sym_4014 T := by rw [e]; exact eq_of_complex_lem_786 _ (D.aux_lem_21341 G l hγ hT.1)
            exact ⟨T, ⟨h₀.aux_lem_26489.1 hT, by rw [← aux_sym_3994]; unfold AuxNs462.aux_sym_7125; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨h_step_15204, aux_sym_2540, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ aux_sym_5404 aux_sym_6691 aux_sym_8407
        obtain ⟨a, a', q', w, aux_sym_6480, lim', aux_sym_6025⟩ := aux_sym_4226 h_step_15204 aux_sym_2540 D₁ s
        have aux_sym_8312 : D.AuxNs6770 F.aux_sym_4014 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact mem_of_complex_lem_189 _ _ (h1 m).1.1, by rw [h]; exact mem_of_complex_lem_189 _ _ (hp m)⟩)
        have := aux_sym_302 G l st alg ih (D := D) h₀ hn inf_le_left s aux_sym_8407 c' aux_sym_5404 aux_sym_7089 w aux_sym_6480 lim' (a := a) (aux_sym_6025.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.aux_sym_7125 (a m) = z := by rw [← (h1 m).2]; unfold AuxNs462.aux_sym_7125; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [aux_sym_9087.aux_eq_lem_3253 aux_sym_8312]
        filter_upwards [this, aux_sym_6025, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.aux_sym_7125 (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := AuxNs462.of_scheme_lem_475 G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.aux_sym_1043 _)
      have aux_sym_8658 : D.aux_decl_367 F.aux_sym_4014 q ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀) := aux_lem_18486 cS (lim.aux_sym_208 cS ev)
      have aux_sym_3199 := G.f.fld_1557 _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.AuxNs156 (D.aux_decl_367 F.aux_sym_4014 q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := eventually_filter_exists_lem_3 (P := fun x => x ∈ D.aux_decl_367 F.aux_sym_4014 q ∧ 0 < D.aux_sym_7125 x)
          (Q := fun m x => p m ∈ D.aux_decl_367 F.aux_sym_4014 x ∧ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 x) ≤ D.aux_sym_4047 (D.aux_decl_367 F.aux_sym_4014 (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩, h0⟩ := hm
            obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_3199.1 W F.aux_sym_4014 aux_sym_3055 complex_lem_71
            have e : D.aux_sym_3558 W ≤ D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 x) := D.aux_lem_17863 G aux_sym_9368
            have aux_sym_6595 : D.aux_sym_3558 (D.aux_sym_251 x) ≤ D.aux_sym_3558 (D.aux_sym_251 (p m)) + D.aux_sym_3558 W := h_step_39768 x x1
            have e0 : D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨aux_sym_9490 x1, lt_of_lt_of_le aux_sym_4648 e⟩, aux_sym_9368 aux_sym_2416, ?_⟩
            rw [AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 (aux_sym_9490 x1).1, AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨aux_sym_8658 (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, aux_sym_9222⟩ := complex_subset_lem_6 (D.aux_sym_3806 G) (aux_lem_14958 (aux_sym_10858 g r) D.θ F.aux_sym_4014 q) F.aux_sym_4014.zero_mem
      obtain ⟨E, aux_sym_10280, E2, aux_sym_2639⟩ := subfield_complex_le_lem (t1.insert _) (Set.insert_subset (aux_mem_lem_50 hM) t2)
      have aux_sym_3048 : F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ E) (D.aux_decl_367 F.aux_sym_4014 q) :=
        of_complex_lem_416 ((Set.subset_insert _ _).trans E2) aux_sym_9222
      have h_step_6189 := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ aux_sym_10280 h_step_6189 aux_sym_3048 ((st _ _ _ _ _ hc D.symm).1 _ aux_sym_8658)
      have aux_sym_560 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.aux_sym_4014 := h.mono fun m h0 =>
        (iff_of_subfield_complex_lem_3 k.hRK (D.aux_sym_82 (hp m))).1 (by rw [← h_step_43764 _ _ _ (hp m)]; omega)
      have aux_sym_7320 := G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.AuxNs39 (aux_sym_10858 g r) D.θ σ (p m) p' →
        ∀ d, F.AuxNs823 E d (D.θ p') → D.AuxStruct232 (D.aux_sym_251 p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.fld_952 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (aux_sym_6407 r 𝔲 D) E (complex_lem_71.mono aux_sym_2639).to_subtype h_step_6189 _ aux_sym_3048 c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.aux_sym_251 (p m)) fin).1 (by
          filter_upwards [hl, aux_sym_560, hj, hx] with m x1 aux_sym_9368 aux_sym_9616 aux_sym_647
          exact ⟨_, ⟨p m, x1, fun c₀ i => of_subfield_complex_lem_7 E (aux_sym_9368 c₀ i), aux_sym_9616, rfl, aux_sym_647⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have aux_sym_8567 : D.aux_sym_1043 S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have aux_sym_6561 : q ∈ S := lim.aux_sym_208 (AuxNs462.of_scheme_lem_475 G hs aux_sym_8567) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.aux_sym_3558 (D.aux_sym_251 q) ≤ D.aux_sym_3558 S := D.aux_lem_17863 G ((hs.least q lim.1).2 ⟨aux_sym_8567, aux_sym_6561⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 lim.1, AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 (hp m), ← e]
        omega
      obtain ⟨𝒩, h_step_2036, h_step_34408⟩ := aux_lem_10257 G l hg aux_sym_9404 h₀ c₁
      have aux_sym_2598 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ h_step_31483 ∈ 𝒩, ∃ x, (aux_sym_7570 𝔮 x ∧ aux_sym_5787 h_step_31483 x ∧ aux_decl_215 g 𝔲 ≤ h_step_31483 ∧
          aux_sym_179 h_step_31483 x ⊆ aux_sym_179 (aux_sym_2974 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < aux_sym_5355 h_step_31483 x ∧ D.aux_sym_7125 x = 0 ∧ x ∈ D.aux_decl_367 F.aux_sym_4014 q) ∧
          D.aux_decl_367 E x = D.aux_decl_367 E (p m) ∧ D.aux_sym_3558 (D.aux_sym_251 x) = D.aux_sym_3558 (D.aux_sym_251 (p m)) := by
        filter_upwards [hl, aux_sym_560, hj, hx] with m x1 aux_sym_9368 aux_sym_9616 aux_sym_647
        simp only [not_forall] at aux_sym_647
        obtain ⟨σ, hσ, p', c1, d, hd, aux_sym_6833⟩ := aux_sym_647
        obtain ⟨d1, d2⟩ := (aux_sym_7320.2.2 σ (hσ _ h_step_6189)).2 _ _ c1
        obtain ⟨d3, aux_sym_5663⟩ := d2 E hσ
        obtain ⟨aux_sym_6133, aux_sym_7310⟩ := aux_sym_5663 _ aux_sym_3048
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := (hA d p' (aux_sym_6133.1 x1) hd fun j => aux_sym_9616 (aux_sym_7310 j)).resolve_left aux_sym_6833
        obtain ⟨e1, e2⟩ := (aux_sym_7320.2.2 σ' (hσ' _ h_step_6189)).2 _ _ c2
        obtain ⟨aux_sym_7858, aux_sym_755⟩ := e2 E hσ'
        have v'' := (aux_sym_755 _ aux_sym_3048).1.1 (aux_sym_6133.1 x1)
        obtain ⟨h_step_31483, m', γ, hγ, g1, g2, aux_sym_8244, aux_sym_10718⟩ := h_step_34408 p'' (aux_sym_8658 v'') 𝔫 n1 aux_sym_9878
        have h_step_29008 := aux_sym_9218 l hγ
        have par := D.aux_lem_21341 G l hγ n1.1
        obtain ⟨h_step_48435, h_step_37545⟩ := aux_exists_lem_379 G γ 𝔫
        obtain ⟨t1, -, t2, aux_sym_9222⟩ := (aux_lem_4573 G l h_step_29008 h_step_37545).2.2 _ n1.1
        obtain ⟨-, -, aux_sym_8421, aux_sym_9739⟩ := (aux_lem_4573 G l h_step_29008 (aux_lem_30314 G l h_step_29008 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.aux_decl_367 F.aux_sym_4014 (aux_sym_47 γ.1 p'') = D.aux_decl_367 F.aux_sym_4014 p'' := eq_of_complex_lem_786 _ par
        refine ⟨h_step_31483, m', _, ⟨g1, g2, aux_sym_10718 𝔲 aux_sym_6544, by rw [aux_sym_8244, ← aux_sym_8421]; exact Set.image_mono aux_sym_1186, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (aux_le_lem_9442 l (t1 n1) g2 (by rw [aux_sym_8244, t2])).trans (aux_le_lem_2017 inf_le_right _)
          omega
        · have : D.aux_sym_7125 p'' = 0 := by
            rw [h_step_43764 _ _ _ n1.1]; exact (iff_of_subfield_complex_lem_3 k.hRK (D.aux_sym_82 n1.1)).2 (mem_of_ring_hom_complex_lem_3 c2 (mem_of_ring_hom_complex_lem_3 c1 aux_sym_9368))
          rw [← this]; unfold AuxNs462.aux_sym_7125; rw [lq]
        · have y : aux_sym_47 γ.1 p'' ∈ D.aux_decl_367 F.aux_sym_4014 p'' := by rw [← lq]; exact mem_of_complex_lem_189 _ _ g1.1
          exact aux_lem_18486 (aux_lem_14958 _ _ _ _) v'' y
        · exact (eq_of_complex_lem_786 _ par).trans (aux_sym_7858.trans d3)
        · have a1 := AuxNs462.finrank_eq_lem_9 l (alg 𝔲 D) g1.1
          have a2 := AuxNs462.finrank_eq_lem_9 l (alg 𝔲 D) n1.1
          have a3 : D.aux_sym_3558 (D.aux_sym_251 p'') = D.aux_sym_3558 (D.aux_sym_251 (p m)) := e1.trans d1
          omega
      obtain ⟨h_step_31483, -, aux_sym_4472⟩ := (Ultrafilter.eventually_exists_mem_iff h_step_2036).1 aux_sym_2598
      obtain ⟨a, h1, h2⟩ := eventually_filter_exists_lem_3 aux_sym_4472
      have nb : ∀ m, aux_sym_5787 (h_step_31483 ⊓ 𝔮) (a m) := fun m => ((l.fld_256 g r h_step_31483 _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.aux_sym_9307 l)).1
      have a1 : ∀ m, aux_sym_7570 (𝔮 ⊓ (h_step_31483 ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.aux_lem_23197 l (nb m)
      have ub : aux_decl_215 g 𝔲 ≤ h_step_31483 ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨h_step_15204, aux_sym_2540, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' h_step_52310 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', h_step_24518, c₀, h_step_49064, n0, h_step_50395, h_step_52586⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (h_step_52310 m).1
      obtain ⟨-, 𝒬, aux_sym_4884, aux_sym_6486⟩ := pr r _ _ h_step_15204 aux_sym_2540 _ _ s (a1 0) (w' 0) (h_step_52310 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, aux_sym_1252⟩ := (aux_sym_6486 q₁ hq₁ q₁' h_step_24518).1 fun P hP => by
        obtain ⟨o, e, he⟩ := aux_sym_4884 P hP
        have := (of_subfield_complex_lem_10 h_step_52586 P o).2 (Eventually.of_forall fun m => by
          have z := (aux_sym_6486 _ (a1 m).1 _ (h_step_52310 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [aux_sym_324]; exact a1 m,
            by rw [aux_sym_324]; exact h_step_52310 m, by rw [aux_sym_324, aux_sym_324]; exact w' m⟩ P hP
          exact (eval_eq_of_mvpoly_complex_lem_21 he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((eval_eq_of_mvpoly_complex_lem_21 he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 h_step_50395)))
      have L1 : D.AuxNs6770 F.aux_sym_4014 𝒰 a (aux_sym_47 γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (h_step_52586.comp Sum.inl)).aux_sym_187 r1.1 (D.aux_lem_21341 G l hγ hq₁)
      have L2 : D₁.AuxNs6770 F.aux_sym_4014 𝒰 a' (aux_sym_47 γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (h_step_52310 m).1).2 aux_sym_2540 D₁).1 q₁' h_step_24518 h_step_49064 h_step_50395 (h_step_52586.comp Sum.inr)).aux_sym_187 r2.1 (D₁.aux_lem_21341 G l hγ' h_step_24518)
      have aux_sym_9268 : ∀ x x', aux_sym_7570 (𝔮 ⊓ (h_step_31483 ⊓ 𝔮).normalizer) x → x' ∈ aux_sym_179 (h_step_31483 ⊓ 𝔮) x → aux_sym_7570 h_step_15204 x' → D₁.aux_sym_7125 x' ≤ D.aux_sym_7125 x :=
        fun x x' aux_sym_2778 y2 h_step_28263 => by
          rw [h_step_43764 _ _ _ aux_sym_2778.1, h_step_43764 _ _ _ h_step_28263.1]
          exact aux_le_lem_6591 k.hRK (D.aux_sym_82 aux_sym_2778.1) (D₁.aux_sym_82 h_step_28263.1) ((pr r _ _ h_step_15204 aux_sym_2540 _ _ s aux_sym_2778 y2 h_step_28263).1 𝔲 D D₁ ub)
      have aux_sym_3328 : ∀ m, aux_sym_5355 (h_step_31483 ⊓ 𝔮) (aux_sym_47 γ.1 q₁) = aux_sym_5355 (h_step_31483 ⊓ 𝔮) (a m) := fun m => by
        have aux_sym_2778 := (l.fld_1646 g r _ _ _ 𝔲 aux_sym_2540 _ _ s ub r1 aux_sym_1252 r2).2.1
        have y2 := (l.fld_1646 g r _ _ _ 𝔲 aux_sym_2540 _ _ s ub (a1 m) (w' m) (h_step_52310 m)).2.1
        have h_step_28263 := r1.aux_eq_lem_13396 l (a1 m)
        have aux_sym_9215 := r2.aux_eq_lem_13396 l (h_step_52310 m)
        omega
      have h_step_14069 : ∀ m, aux_sym_5355 h_step_31483 (a m) ≤ aux_sym_5355 (h_step_31483 ⊓ 𝔮 ⊓ aux_sym_2974 𝔲 (a m)) (a m) := fun m =>
        (aux_le_lem_9442 l (h1 m).2.1 ((((l.fld_1691 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.aux_sym_9307 l) (h1 m).2.2.2.1).trans
          (aux_le_lem_2017 (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.aux_le_lem_7911 l) hu))) inf_le_right) _)
      have key := aux_sym_302 G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have aux_sym_2778 := h_step_14069 0
          have y2 := aux_le_lem_2017 (inf_le_left : h_step_31483 ⊓ 𝔮 ⊓ aux_sym_2974 𝔲 (a 0) ≤ _) (a 0)
          have h_step_28263 := (h1 0).2.2.2.2.1
          have aux_sym_9215 := aux_sym_3328 0
          omega) aux_sym_1252 r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, h_step_52310 m, by
          have aux_sym_2778 := aux_sym_9268 _ _ (a1 m) (w' m) (h_step_52310 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have aux_sym_2778 := aux_sym_9268 _ _ r1 aux_sym_1252 r2
          have y2 := aux_sym_3328 m
          have h_step_28263 := h_step_14069 m
          have aux_sym_9215 := aux_le_lem_2017 (inf_le_left : h_step_31483 ⊓ 𝔮 ≤ h_step_31483) (a m)
          have h_step_20990 := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.aux_decl_367 F.aux_sym_4014 (aux_sym_47 γ.1 q₁) ⊆ D.aux_decl_367 F.aux_sym_4014 q := aux_lem_18486 (aux_lem_14958 _ _ _ _)
        (L1.aux_sym_208 (aux_lem_14958 _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have aux_sym_6583 : D.AuxNs6770 E 𝒰 a q := (lim.aux_decl_44 aux_sym_2639).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact mem_of_complex_lem_189 _ _ (a1 m).1, by rw [y.1]; exact mem_of_complex_lem_189 _ _ (hp m)⟩)
      have h_step_43461 : q ∈ D.aux_decl_367 E (aux_sym_47 γ.1 q₁) := by rw [aux_sym_6583.aux_eq_lem_3253 (L1.aux_decl_44 aux_sym_2639)]; exact mem_of_complex_lem_189 _ _ lim.1
      have aux_sym_1726 := le_of_subfield_complex_lem_3 k.hRK (D.aux_sym_82 lim.1) h_step_43461
      have aux_sym_3392 : ∀ T ∈ aux_sym_10858 g r, D.aux_sym_7125 T = aux_sym_332 E (D.θ T) := fun T hT => by
        rw [h_step_43764 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.aux_sym_82 hT) (D.aux_sym_82 hT)).2.2.2 F.aux_sym_4014 aux_sym_2639).2 fun t ht => of_subfield_complex_lem_7 E ht
      have eq : D.aux_decl_367 F.aux_sym_4014 (aux_sym_47 γ.1 q₁) = D.aux_decl_367 F.aux_sym_4014 q := by
        by_contra aux_sym_8036
        have dq := (b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).1
        have : D.aux_sym_7125 (aux_sym_47 γ.1 q₁) < D.aux_sym_7125 q := ((G.f.fld_1254 _ _ _ (D.aux_sym_3806 G)).2.2.2.2 _
          (aux_sym_3199.2 dq F.aux_sym_4014 inferInstance _ r1.1).1).2 _ (aux_sym_3199.2 dq F.aux_sym_4014 inferInstance _ lim.1).1 (sub.ssubset_of_ne aux_sym_8036)
        rw [aux_sym_3392 _ r1.1, aux_sym_3392 _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.aux_sym_3558 (D.aux_decl_367 F.aux_sym_4014 (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 (a1 m).1] at x
      rw [AuxNs462.aux_eq_lem_8918 G hs F.aux_sym_4014 (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (aux_sym_5355 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end aux_sym_2832
