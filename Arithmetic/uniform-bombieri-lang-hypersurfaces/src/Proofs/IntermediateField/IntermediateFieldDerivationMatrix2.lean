import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.General.AuxLemmas26

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
theorem AuxNs15.aux_sym_5923 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { aux_sym_7755 aux_sym_7787 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem AuxStruct153.aux_sym_53 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : AuxStruct153 z D) : aux_sym_2504 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.aux_decl_321⟩
theorem option_eq_of_derivation_lem_2 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : AuxStruct153 y D) :
    aux_decl_357 (D ·) (Option.elim · 1 y) = 1 := by
  rw [aux_decl_357, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem aux_eq_lem_9957 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (aux_sym_251 Ω g).map (ι i).toLinearMap := by
  simp only [aux_sym_251, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : aux_sym_7879 aux_sym_7787) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def AuxNs4330 [aux_sym_9773 (W Ω p) (W R p)] (C : aux_sym_5292 (W R p) →+ aux_sym_5292 (W R p)) (J : ℕ) (F : ℕ → Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = aux_sym_2528 _ _ E ∧ ∀ a, n a ≤ ρ ∧ aux_sym_2528 _ _ E ≤ F a ∧ F a ≤ aux_sym_2528 _ _ V ∧ AuxNs3403 p (aux_sym_4713 _ ∘ y) C (F a ^ (J - n a) * aux_sym_2528 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def aux_sym_6157 (G : Set R) : Prop := ∃ (_ : aux_sym_9773 (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ AuxNs4330 W y ρ E V K p C J F n ∧ G = aux_decl_159 W V p (F ρ)
end
theorem aux_lem_7857 : auxDef_11459 := by
  intro aux_sym_7649 _ pow model cert init fin aux_sym_1457 aux_sym_1116 aux_sym_8575 aux_sym_1297 aux_sym_412 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW
  have := aux_sym_7755 aux_sym_7787 Ω
  obtain ⟨M, x, θ, e, N, aux_sym_5355⟩ := model Ω R aux_sym_10730.fg κ y D aux_sym_10730 gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos aux_sym_5355.pos (Nat.succ_pos _))
  have aux_sym_1771 := (cert Ω R aux_sym_10730.fg κ y D aux_sym_10730 M x θ e N aux_sym_5355).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ AuxStruct77 D m (fun _ => 1) g := ⟨_, fun _ => aux_iff_lem_279⟩
  have aux_sym_3082 : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R aux_sym_10730.fg κ y D aux_sym_10730 Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (aux_lem_12050 μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have aux_sym_10732 := h_step_24963.trans aux_sym_10730.fg
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_24963 τ t tb).1
  obtain ⟨D', f', -⟩ := (aux_sym_7649 aux_sym_7787 R aux_sym_10732 _ _ (alg_hom_lem_93 tb aux_sym_10730.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, aux_sym_3558, d0, aux_sym_7216⟩ := aux_sym_1457 Ω R aux_sym_10730.fg κ y D aux_sym_10730 M x θ e N aux_sym_5355 τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.aux_sym_363 f' c).1 a).symm⟩) aux_sym_3082 (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have aux_sym_4889 : ∀ i ≤ ρ, (K i).FG := fun i h => (aux_lem_9380 _ x θ _ _).of_le (hK i h)
  have aux_sym_9845 := aux_sym_8575 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW m m1 (e * l) ρ V K aux_sym_3082 hV fun i h => ⟨aux_sym_4889 i h, fun g p => wt i ▸ aux_sym_1771 _ _ (sd i h) g (hK i h p)⟩
  have ld := aux_sym_1116 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW M x θ e N l (K 0) aux_sym_5355 m hm d aux_sym_3558 d0 aux_sym_7216
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init aux_sym_7787 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt M x θ e N aux_sym_5355 (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose h_step_55577 aux_sym_9925 h_step_28072 aux_sym_8570 aux_sym_9204 _ hK' using fun i : Fin (ρ + 1) =>
    init aux_sym_7787 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt M x θ e N aux_sym_5355 _ _ (sd i i.is_le) _ (hK i i.is_le)
  have aux_sym_6202 : aux_sym_5458 Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ aux_sym_1771 _ 1 (by omega) g p)
  have h_step_15380 : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ aux_sym_5458 Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J aux_sym_5952 using fun o : Option κ => aux_sym_5355.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [aux_sym_5458, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ aux_sym_9497 Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext aux_sym_5952)).trans (option_eq_of_derivation_lem_2 aux_sym_10730)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ aux_sym_251 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize aux_sym_5458 Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ aux_sym_6202 h_step_15380
  have ev := aux_sym_1297 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW m m1 (e * l) ρ E V K D' f' aux_sym_3082 ρV aux_sym_6202 ch aux_sym_9845 ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (aux_sym_9925 i))).fin_param
  have aux_sym_517 := pow_ne_zero (Fintype.card κ + 2) aux_sym_5355.ne
  have x1 := h_step_15380 1 (aux_sym_5355.mem (.inl rfl))
  have := h_step_24963.aux_sym_5923
  have := aux_sym_10732.aux_sym_5923
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, aux_sym_6157 W t y m (e * l) ρ E V K p G) → aux_sym_6157 W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, aux_sym_6157 W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨aux_sym_6202 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨aux_sym_6202 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG aux_sym_8248 using key
  have ex : ∀ᶠ p in aux_sym_8188, p % m = 1 → aux_sym_6157 W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (AuxNs5267.aux_sym_9203.aux_sym_6199 W hW Ω R).1, (AuxNs5267.aux_sym_9203.aux_sym_6199 W hW aux_sym_7787 R).1, (AuxNs5267.aux_sym_9203.aux_sym_6815 W hW R R).2 _ _ D' f'.aux_sym_53, AuxNs5267.aux_sym_9203.aux_sym_3759.prime_eventually_lem,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp aux_sym_6360 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p (aux_sym_5292 (W aux_sym_7787 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (aux_sym_6360.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact aux_sym_8248 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, aux_sym_3082, fun z => aux_sym_517 (by simpa [z] using x1), aux_sym_6202, top_unique (aux_sym_5355.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, h_step_15380 a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ aux_sym_517]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have aux_sym_9858 := aux_sym_412 Ω R τ κ t y D h_step_24963 tb aux_sym_10730 aux_sym_3431 gt W hW I L ι aux_sym_9569 V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, aux_sym_8606 aux_sym_7787 t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule aux_sym_7787 L, U.FG ∧ span Ω U = ∏ i, (aux_sym_251 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, aux_sym_8606 aux_sym_7787 t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (aux_eq_lem_9957 ι g), fun f q => aux_iff_lem_545.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => aux_iff_lem_545.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι aux_sym_9569)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule aux_sym_7787 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, aux_sym_8606 aux_sym_7787 t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (aux_sym_9925 i)) _).trans subset_union_right) (q L ι aux_sym_9569)
      exact ⟨U, fun _ => ⟨aux_sym_4889 i h, u1, by rw [aux_sym_8753, aux_sym_9204], c, wt i ▸ aux_sym_10939⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_step_11735 using this
  have it : ∀ a, ∃ M : Submodule aux_sym_7787 L, M.FG ∧ (∀ g ∈ M, aux_sym_8606 aux_sym_7787 t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      aux_sym_9184 W t y m (e * l) fun p _ C J => ∀ F n, AuxNs4330 W y ρ E V K p C J F n → AuxNs4273 W ι p (aux_decl_159 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono aux_sym_6202) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(aux_sym_9858 M₀ aux_sym_3082 a1).1 E aux_sym_6202 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, aux_sym_8753, aux_sym_10939⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (aux_sym_9858 M aux_sym_3082 u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) aux_sym_9845 h_step_11735 aux_sym_8753
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [aux_sym_10939, v3] with p h h' _ C j J c1 c2 aux_sym_10146 F n q
      exact h' C j J c1 c2 aux_sym_10146 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 aux_sym_10146 F n q)
  obtain ⟨M, u1, aux_sym_8753, aux_sym_10939⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(aux_sym_8753 g q).1.mono (by omega) subset_rfl, (aux_sym_8753 g q).2⟩, ?_⟩
  filter_upwards [aux_sym_10939, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, aux_sym_10146, q, h_step_37178⟩ := h' pm
  change AuxNs4273 W ι p (G p) M
  rw [h_step_37178, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 aux_sym_10146 F n q
end aux_sym_9017
