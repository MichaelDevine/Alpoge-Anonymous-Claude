import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank5
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix2
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule6

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2641
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
theorem aux_lem_19974 : aux_sym_9017.auxDef_5133 := by
  intro aux_sym_7649 aux_sym_9394 fin aux_sym_7975 aux_sym_3015 aux_sym_6939 aux_sym_2668 aux_sym_8712 aux_sym_10915 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_24963 tb aux_sym_10730 aux_sym_3431 sys W hW
  have := aux_sym_7755 aux_sym_7787 Ω
  obtain ⟨m₀, m0, n, s, s0, hs, aux_sym_7356⟩ := aux_sym_5256 aux_sym_7975 aux_sym_10730 sys.aux_sym_7269
  obtain ⟨M, a, c, x, θ, yx, top, aux_sym_517, a0, c0, hx, ld⟩ := aux_sym_6939 Ω R τ κ t y D μ h_step_24963 tb aux_sym_10730 aux_sym_3431 sys W hW m₀ m0 n s s0 (fun i => (hs i).2) aux_sym_7356
  obtain ⟨h_step_15634, wK⟩ := aux_sym_7837 aux_sym_7975 aux_sym_10730 aux_sym_9394 m0 hs hx yx
  replace h_step_15634 := h_step_15634 a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld h_step_15634 m1
  obtain ⟨aux_sym_8270, x', hx'⟩ := sys.fin
  obtain ⟨V, aux_sym_3082, hV⟩ := submodule_iff_lem_8 aux_sym_7975 aux_sym_10730 fin hx' m
  have aux_sym_10732 := h_step_24963.trans aux_sym_10730.fg
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_24963 τ t tb).1
  obtain ⟨D', f', -⟩ := (aux_sym_7649 aux_sym_7787 R aux_sym_10732 _ _ (alg_hom_lem_93 tb aux_sym_10730.tb)).1
  obtain ⟨c', d, d0, hc⟩ := aux_sym_3015 Ω R M x θ aux_sym_517 (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.aux_sym_363 f' c).1 a).symm⟩) aux_sym_3082
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, aux_sym_7216⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) aux_sym_7216
  have aux_sym_6643 : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have h_step_11927 : ∀ i ≤ ρ, ∀ g ∈ K i, aux_sym_1905 D μ.aux_sym_62 (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ derivationDef_50 D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (aux_sym_6643 i) g (hK i h p)
  generalize m₀ * c * q = N at ld aux_sym_6643 h_step_11927
  have aux_sym_4889 : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((aux_lem_12050 x).pow _)).of_le (hK i h)
  have aux_sym_9845 := aux_sym_2668 Ω R τ κ t y D μ h_step_24963 tb aux_sym_10730 aux_sym_3431 sys W hW m m1 N ρ V K aux_sym_3082 hV fun i h => ⟨aux_sym_4889 i h, fun g p => (h_step_11927 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, aux_sym_1905 D μ.aux_sym_62 w (fun _ => 1) g ∧ derivationDef_50 D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), aux_sym_251 Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, auxDef_3532 aux_sym_7787 Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, algHomDef_37 aux_sym_7787 μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.aux_sym_10605 w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (aux_lem_12050 s)).mul ((aux_lem_12050 x).pow _)) h_step_15634
  choose h_step_55577 aux_sym_9925 h_step_28072 aux_sym_8570 aux_sym_9204 hK' using fun i : Fin (ρ + 1) => init _ (aux_sym_6643 i) _ (aux_sym_4889 i i.is_le) (h_step_11927 i i.is_le)
  have h_step_15380 : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ aux_sym_251 Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ aux_sym_251 Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a = E at ld s₀ h_step_15634 h_step_15380
  have aux_sym_6202 : E ≤ V := fun g p => (hV g).2 (h_step_15634 g p).1
  have aux_sym_5432 : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (h_step_15380 _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a aux_sym_517))
  have aux_sym_10280 : auxDef_3098 Ω (E : Set R) := top_unique (aux_sym_7356.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, h_step_15380 g p, _, h_step_15380 g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a aux_sym_517)).symm⟩))
  have ev := aux_sym_8712 Ω R τ κ t y D μ h_step_24963 tb aux_sym_10730 aux_sym_3431 sys W hW m m1 N ρ E V K D' f' aux_sym_3082 ρV aux_sym_6202 ch aux_sym_9845 ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (aux_sym_9925 i))).fin_param
  have := h_step_24963.aux_sym_5923
  have := aux_sym_10732.aux_sym_5923
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, aux_sym_6157 W t y m N ρ E V K p G) → aux_sym_6157 W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, aux_sym_6157 W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨aux_sym_6202 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨aux_sym_6202 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG aux_sym_8248 using key
  have ex : ∀ᶠ p in aux_sym_8188, p % m = 1 → aux_sym_6157 W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (AuxNs5267.aux_sym_9203.aux_sym_6199 W hW Ω R).1, (AuxNs5267.aux_sym_9203.aux_sym_6199 W hW aux_sym_7787 R).1, (AuxNs5267.aux_sym_9203.aux_sym_6815 W hW R R).2 _ _ D' f'.aux_sym_53, AuxNs5267.aux_sym_9203.aux_sym_3759.prime_eventually_lem,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp aux_sym_6360 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p (aux_sym_5292 (W aux_sym_7787 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (aux_sym_6360.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact aux_sym_8248 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, aux_sym_3082, aux_sym_5432, aux_sym_6202, aux_sym_10280, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have aux_sym_9858 := aux_sym_10915 Ω R τ κ t y D μ h_step_24963 tb aux_sym_10730 aux_sym_3431 sys W hW I L ι aux_sym_9569 V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, algHomDef_37 aux_sym_7787 μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule aux_sym_7787 L, U.FG ∧ span Ω U = ∏ i, (aux_sym_251 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, algHomDef_37 aux_sym_7787 μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (aux_eq_lem_9957 ι g), fun f q => aux_lem_33223 aux_sym_7975 (forall_mem_range.2 fun J => aux_lem_9216 (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι aux_sym_9569)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule aux_sym_7787 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, algHomDef_37 aux_sym_7787 μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (aux_sym_9925 i)) _).trans subset_union_right) (q L ι aux_sym_9569)
      exact ⟨U, fun _ => ⟨aux_sym_4889 i h, u1, by rw [aux_sym_8753, aux_sym_9204], c, aux_sym_10939⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 h_step_11735 using this
  have it : ∀ a, ∃ M : Submodule aux_sym_7787 L, M.FG ∧ (∀ g ∈ M, algHomDef_37 aux_sym_7787 μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      aux_sym_9184 W t y m N fun p _ C J => ∀ F n, AuxNs4330 W y ρ E V K p C J F n → AuxNs4273 W ι p (aux_decl_159 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨aux_lem_9216 (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono aux_sym_6202) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(aux_sym_9858 M₀ aux_sym_3082 a1).1 E aux_sym_6202 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, aux_sym_8753, aux_sym_10939⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (aux_sym_9858 M aux_sym_3082 u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) aux_sym_9845 h_step_11735 aux_sym_8753
      refine ⟨M', v1, fun g q => ⟨aux_lem_9216 (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [aux_sym_10939, v3] with p h h' _ C j J c1 c2 aux_sym_10146 F n q
      exact h' C j J c1 c2 aux_sym_10146 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 aux_sym_10146 F n q)
  obtain ⟨M, u1, aux_sym_8753, aux_sym_10939⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨aux_lem_9216 (aux_sym_8753 g q).1 (by omega) subset_rfl, (aux_sym_8753 g q).2⟩, ?_⟩
  filter_upwards [aux_sym_10939, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, aux_sym_10146, q, h_step_37178⟩ := h' pm
  rw [h_step_37178, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 aux_sym_10146 F n q
end aux_sym_9017.AuxNs2641
