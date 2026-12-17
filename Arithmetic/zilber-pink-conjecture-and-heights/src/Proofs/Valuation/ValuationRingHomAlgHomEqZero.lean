import Proofs.Derivation.DerivationMvpolyIdealEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823
open aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6570 (aux_sym_10649)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : aux_sym_5908 T} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T} {𝓗 : Set T.G}

theorem sum_eq_zero_of_card_lem (G : AuxStruct77 m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ) ∧ T.aux_sym_235 j (y i))
    (n : aux_sym_9982 m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.aux_sym_235 k (c i).1) ∧ (∃ i, c i ∉ m.aux_sym_251 V ⊤) ∧
      ∀ s Φ, aux_sym_5800 s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (aux_mem_lem_208 g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← aux_eq_lem_12397, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, aux_eq_lem_12397,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], aux_lem_8148 (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => aux_lem_25856 fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.aux_sym_2867, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem AuxNs2423.le (G : AuxStruct77 m V p) (b : aux_sym_5800 s g Φ) (h : AuxNs2423 m V p Φ w) : p ^ T.n ≤ aux_sym_9982 m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := sum_eq_zero_of_card_lem G μ (fun i => ⟨aux_mem_lem_466 inf_le_left (m.aux_mem_lem_2490 (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem aux_sym_8888 (G : AuxStruct77 m V p) (n : aux_sym_9982 m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.aux_sym_235 d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.aux_sym_235 d' (μ' i)) (b : u ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ))
    (b' : u' ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ)) (l : T.aux_sym_235 e u) (l' : T.aux_sym_235 e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.aux_sym_235 k (c i).1) ∧ (∀ i, T.aux_sym_235 k (c' i).1) ∧ ((∀ i, c i ∈ m.aux_sym_251 V ⊤) → ¬ ∀ i, c' i ∈ m.aux_sym_251 V ⊤) ∧ ∀ s Φ, aux_sym_5800 s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := sum_eq_zero_of_card_lem G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(aux_sym_4831 _).mul_mem (aux_mem_lem_466 inf_le_left (m.aux_mem_lem_2490 (a i).1)) b, aux_lem_10103 (a i).2 l⟩,
      ⟨(aux_sym_4831 _).mul_mem (aux_mem_lem_466 inf_le_left (m.aux_mem_lem_2490 (a' i).1)) b', q ▸ aux_lem_10103 (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem sum_lem_179 (u : m.AuxNs417 V w) (v : m.AuxNs417 V (aux_sym_6869 Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.aux_sym_251 V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (aux_iff_lem_1353.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (aux_iff_lem_1143.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem aux_sym_105 (G : AuxStruct77 m V p) (n : aux_sym_9982 m m g⁻¹ < 2 * p ^ T.n) (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s' g Φ') (h : AuxNs2423 m V p Φ w) (h' : AuxNs2423 m V p Φ' w')
    (a : f ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ)) (l : T.aux_sym_235 j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := aux_eq_lem_9173 G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.aux_sym_303 (a := aux_sym_5491 m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (aux_sym_4831 _).pow_mem (aux_mem_lem_466 (H := m.Γ) (A := m.Γ ⊓ aux_sym_4629 g m.Γ) inf_le_left (m.aux_sym_961 i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := aux_sym_8888 G n r r' ((aux_sym_4831 _).mul_mem a (t d')) (t (d + j)) (aux_lem_10103 l (aux_lem_20373 i d')) (aux_lem_20373 i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (aux_sym_2275 u' i) d')) (sum_lem_179 u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine aux_sym_9905 o fun o => q (h e c d1 ?_) s1
  have := aux_sym_6681 (pow_mem (aux_sym_2275 u i) (d + j)) ((sum_lem_179 u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem aux_sym_4293 (h : aux_sym_10649 m.Γ 𝓗 N) (a : g ∈ 𝓗) : aux_sym_9982 m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ aux_sym_9982 m m g⁻¹ + aux_sym_9982 m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, aux_sym_2031 m.Γ (aux_sym_4629 β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem AuxNs2423.aux_sym_192 (h : AuxNs2423 m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : AuxNs2423 m V p Φ' (aux_sym_6869 (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨aux_lem_16829 u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [aux_iff_lem_1353, aux_iff_lem_1143, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.aux_mem_lem_2490 (r _).1 γ a] using aux_iff_lem_1143.1 y
theorem aux_lem_361 (G : AuxStruct77 m V p) (B : aux_sym_10649 m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s' β Φ') (h : AuxNs2423 m V p Φ w)
    (h' : AuxNs2423 m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ), T.aux_sym_235 j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (aux_sym_4293 B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => aux_sym_105 G (aux_sym_4293 B a).1 b (aux_lem_5125 b' g) h (h'.aux_sym_192 k fun f r => ?_) c d o (aux_iff_lem_1143.2 y)⟩
  rw [AlgEquiv.trans_apply, ← aux_eq_lem_12397, ← aux_eq_lem_7260 b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.aux_mem_lem_2490 r _ l]
theorem alg_hom_complex_lt_lem (G : AuxStruct77 m V p) (u : m.AuxNs417 V w) (h : w.valuation (T.ι f) < 1) : ∃ c : aux_sym_4014, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap aux_sym_4014 T.R c⁻¹ * f) ∈ w ∧ f = algebraMap aux_sym_4014 T.R c * (algebraMap aux_sym_4014 T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.alg_hom_complex_iff_lem_2 c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap aux_sym_4014 T.R)) c, inv_mul_eq_div]; exact aux_sym_3308 e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem aux_sym_2950.aux_decl_456 (G : AuxStruct77 m V p) (n : aux_sym_9982 m m g⁻¹ < 2 * p ^ T.n) (b : aux_sym_5800 s g Φ) (F : aux_sym_2950 m V p Φ w) (h : AuxNs2423 m V p Φ w) :
    AuxNs998 m V w (m.Γ ⊓ aux_sym_4629 g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := aux_eq_lem_9173 G u
  have z' := F.aux_sym_10895 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := aux_eq_lem_9955 _
  have aux_sym_5336 : ∀ j, ∀ f ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ), T.aux_sym_235 j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_1801 G inf_le_left u c o l
    have aux_sym_6595 := aux_decl_215 (aux_sym_7921 u (aux_sym_7891 a e1)) fun y => (k t e e1 e2 y).ne aux_sym_7858
    have aux_sym_8197 := aux_sym_7921 u (aux_sym_7891 a aux_sym_755)
    have h_step_33036 := k _ _ aux_sym_755 (aux_lem_10103 e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, aux_eq_lem_12579 aux_sym_6595, aux_eq_lem_12579 aux_sym_7858] at aux_sym_8197 h_step_33036
    exact (eι f).symm ▸ ⟨aux_mem_lem_1675 aux_sym_6595 aux_sym_8197, fun y => aux_decl_215 (aux_mem_lem_1675 aux_sym_6595 aux_sym_8197) fun q => (h_step_33036 q).ne y⟩
  have aux_sym_5555 := fun l => aux_sym_5336 1 _ (aux_sym_10978 b (m.aux_sym_961 l)) ((aux_lem_25852 b).2 (m.aux_sym_7014 l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, aux_sym_4537⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have aux_sym_2765 : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (aux_sym_4613 q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (aux_sym_2765 _ _ q.2.1 t.2.2) (aux_sym_2765 _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨aux_mem_lem_1675 t (mul_comm y D ▸ e.1), o, by
    rw [← aux_eq_lem_12579 t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (aux_sym_2765 _ _ o q.2.2)⟩
  have aux_sym_8085 : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.aux_mem_lem_2490 q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have aux_sym_7635 := (aux_iff_lem_1376.1 z').2.2
  have aux_sym_4725 : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (aux_iff_lem_1376.1 ((aux_sym_5555 i).2 z')).2.2
  have h_step_31193 : ∀ f ∈ m.A V ⊤, aux_sym_8248 (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.aux_sym_4136 (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, eq_of_ring_hom_lem_186 _ _ (alg_hom_lem_50 c)]; simpa using aux_sym_8085 _ (m.aux_sym_3826 q)) fun l => by
      rw [Subring.mem_comap, eq_of_ring_hom_lem_186 _ _ (m.aux_sym_7014 l), pow_one]
      exact ⟨mul_mem (F.mem l) aux_sym_7635, map_mul E _ _ ▸ mul_mem (aux_sym_5555 l).1 aux_sym_4725, aux_sym_4537 l⟩
  have key : ∀ j, ∀ f ∈ T.aux_sym_35 (m.Γ ⊓ aux_sym_4629 g m.Γ), T.aux_sym_235 j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := aux_sym_8888 G n r r c ((aux_sym_4831 _).pow_mem (aux_mem_lem_466 inf_le_left (m.aux_sym_961 i)) j) t (aux_lem_20373 i j) rfl
    replace y := y s Φ b
    have aux_sym_10448 : ∀ c : _ → m.A V ⊤, (∀ a, T.aux_sym_235 e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (h_step_31193 _ (c a).2) (aux_sym_8085 _ (r a).1) using 1
      rw [eq_of_ring_hom_lem_186 _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (aux_sym_10448 c d1) ?_ _ (aux_sym_5336 j f ‹_› t o).1 ?_
    · rw [map_mul, aux_decl_215 (sum_lem_179 u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using aux_sym_6681 o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (aux_sym_8085 _ (pow_mem (m.aux_mem_lem_1810 V i) j)) (aux_sym_10448 c' d2))
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := alg_hom_complex_lt_lem G u (F.fr l i)
  have y := (mul_mem (key _ _ ((aux_sym_4831 _).mul_mem ((aux_sym_4831 _).algebraMap_mem _) (aux_mem_lem_2463 b l i).2) (alg_hom_lem_10 _ (aux_mem_lem_2463 b l i).1) c2)
    (can _ (key 1 _ (aux_sym_10978 b (m.aux_sym_961 i)) ((aux_lem_25852 b).2 (m.aux_sym_7014 i)) (F.mem i)) z' _ aux_sym_4725 (by
      rw [inv_mul_cancel₀ (aux_iff_lem_1376.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap aux_sym_4014 T.R c⁻¹ * aux_decl_314 p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap aux_sym_4014 T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (aux_iff_lem_1376.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← aux_sym_10146]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.aux_mem_lem_2490 (pow_mem (m.aux_mem_lem_1810 (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← aux_eq_lem_12579 (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.alg_hom_complex_iff_lem_2 c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.aux_sym_4076
  refine m.aux_sym_10556 (x := x) (aux_mem_lem_208 g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.aux_sym_2867 γ f x)
  obtain ⟨e, t⟩ := G.aux_mem_lem_1027 hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [aux_sym_4924 ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => aux_injective_lem_259 ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.aux_sym_7997.1 (aux_sym_6412.coeff_mem_lem_5 t k)).1 (coeff_lem_24 _ k) (aux_sym_7921 u (aux_sym_6412.coeff_mem_lem_5 t k))).2.2

end aux_sym_6671.aux_sym_9823
