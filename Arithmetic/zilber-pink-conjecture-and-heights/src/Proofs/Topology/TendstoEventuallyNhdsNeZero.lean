module
public import Proofs.Measure.MeasurePolyFilter6
import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1795
open AuxStruct315
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}
private theorem aux_ne_zero_lem_515 (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [aux_sym_283]

theorem aux_eq_lem_11362 (𝔟 : AuxNs4727 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [AuxNs4727.at]
  rw [𝔟.aux_eq_lem_13029 Λ _ (aux_ne_zero_lem_515 _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [aux_sym_283, AuxNs1460.aux_sym_196, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem aux_lem_9801 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.aux_lem_3952 Λ).2.1.2 h.1, fun s => by rw [aux_eq_lem_11362]; exact h.2 s⟩

theorem aux_sym_10489 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, aux_sym_7087 Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, h_step_815⟩ := ih; exact ⟨_, aux_lem_9801 h_step_815⟩

theorem aux_exists_lem_287 (x y : aux_sym_8690 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, aux_sym_7087 Λ x.1 f 𝔞 ε ∧ aux_sym_7087 Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨h_step_20713, ha'⟩, ⟨h_step_20252, hb'⟩⟩ :=
    And.intro (aux_sym_10489 ha (le_max_left f g)) (aux_sym_10489 hb (le_max_right f g))
  exact ⟨_, h_step_20713, h_step_20252, ha', hb'⟩

theorem aux_eq_lem_13133 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.aux_sym_332 := 𝔟.aux_sym_5305 (aux_ne_zero_lem_515 _)
theorem aux_sym_4922 (x : aux_sym_8690 Λ M) (s : OnePoint K) : val (x.1 s) = x.aux_sym_332 := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((aux_le_lem_3476 (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((aux_le_lem_3476 (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [aux_eq_lem_13133] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem aux_lem_29095 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : aux_sym_8690 Λ M, ∀ s, aux_decl_247 (g s) (c.1 s) ≤ ε) :
    auxDef_10640 Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, h_step_1602⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, h_step_1602.1, fun s => (aux_le_lem_7107 _ (c.1 s) _).trans (by linarith [hc s, h_step_1602.2 s])⟩
theorem le_of_tendsto_nhds_lem_4 (c : ℕ → aux_sym_8690 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, aux_decl_247 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : aux_sym_8690 Λ M, ∀ n s, aux_decl_247 (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => aux_lem_21994 (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, aux_decl_247 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (aux_le_lem_7107 (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [aux_eq_lem_10867 (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, aux_lem_29095 fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a b a' b' : L) :
    aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  linarith [aux_le_lem_4938 a b a' b', aux_le_lem_7355 (a ⊔ a') (b ⊔ b')]
theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a b a' b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  linarith [aux_le_lem_4938 a b a' b', aux_le_lem_7355 (a ⊓ a') (b ⊓ b')]

theorem tendsto_lem_4 (f : ℕ) : Tendsto (Λ.aux_sym_196 f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem tendsto_nhds_lem_94 {𝔞 𝔟 : AuxNs4727 M} (ha : 𝔞.AuxNs586) (hb : 𝔟.AuxNs586) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.aux_decl_208 𝔟).aux_sym_332) :=
  (AuxNs4727.tendsto_nhds_lem_5 ha hb).comp (tendsto_lem_4 f)

theorem le_of_eventually_lem_9 (x y : aux_sym_8690 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := aux_exists_lem_287 x y (show 0 < ε / 4 by positivity)
  have aux_sym_3679 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (aux_le_lem_3476 _ _).trans ((aux_le_lem_6183 _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.aux_decl_208 𝔟).aux_sym_332 := ge_of_tendsto (tendsto_nhds_lem_94 (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (aux_sym_3679 t)).2])
  have hs : (𝔞.aux_decl_208 𝔟).aux_sym_332 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := AuxNs4727.aux_le_lem_9253 𝔞 𝔟 (aux_ne_zero_lem_515 _)
  linarith [(abs_le.1 (aux_sym_3679 s)).1]

theorem le_of_eventually_lem_3 (x y : aux_sym_8690 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.aux_sym_332 - val (x.1 t ⊓ y.1 t) := fun t => by rw [AuxStruct315.rel, aux_sym_4922]
  have := le_of_eventually_lem_9 x y (c := x.aux_sym_332 - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem le_of_eventually_lem_2 (x y : aux_sym_8690 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, aux_decl_247 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : aux_decl_247 (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, aux_decl_247 (x.1 t) (y.1 t) = x.aux_sym_332 + y.aux_sym_332 - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [aux_eq_lem_1684, aux_sym_4922, aux_sym_4922]
  have := le_of_eventually_lem_9 x y (c := (x.aux_sym_332 + y.aux_sym_332 - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem le_of_tendsto_nhds_lem_21 {x y : aux_sym_8690 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  aux_le_lem_4638 (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    le_of_eventually_lem_3 x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem aux_lem_9777 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : aux_sym_8690 Λ M, ∀ᶠ s in cofinite, aux_decl_247 (c.1 s) (g s) ≤ ε) :
    ∃ c : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := le_of_tendsto_nhds_lem_4 c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact le_of_eventually_lem_2 _ _ (((hc m).and (hc n)).mono fun t ht =>
      (aux_le_lem_7107 _ (g t) _).trans (by rw [aux_eq_lem_10867 (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (aux_le_lem_7355 _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : aux_decl_247 (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [aux_le_lem_7107 (b.1 s) ((c n).1 s) (g s)]

end AuxNs1795
end aux_sym_10033
end aux_sym_4249
