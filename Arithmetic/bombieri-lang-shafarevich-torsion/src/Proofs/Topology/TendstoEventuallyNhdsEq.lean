module

public import Proofs.Measure.MeasurePolyFilter4
import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1795
open AuxStruct315
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_11362 (𝔟 : AuxNs4727 M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [AuxNs4727.at, AuxNs4727.at, AuxNs4727.aux_eq_lem_13029 _ _ _ (aux_ne_zero_lem_515 _), ← AuxNs1460.aux_eq_lem_15365, AuxNs1460.aux_eq_lem_14833]

theorem aux_sym_10489 {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, aux_sym_7087 Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.aux_lem_3952 Λ).2.1.2 hc.1, fun s => (aux_eq_lem_11362 𝔠 _).symm ▸ hc.2 s⟩

theorem aux_exists_lem_287 (x y : aux_sym_8690 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, aux_sym_7087 Λ x.1 f 𝔞 ε ∧ aux_sym_7087 Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨h_step_20713, ha'⟩ := aux_sym_10489 ha (le_max_left f g)
  obtain ⟨h_step_20252, hb'⟩ := aux_sym_10489 hb (le_max_right f g)
  exact ⟨_, h_step_20713, h_step_20252, ha', hb'⟩

theorem aux_eq_lem_13133 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.aux_sym_332 := 𝔟.aux_sym_5305 (aux_ne_zero_lem_515 _)

theorem aux_sym_4922 (x : aux_sym_8690 Λ M) (s : OnePoint K) : val (x.1 s) = x.aux_sym_332 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((aux_le_lem_3476 _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((aux_le_lem_3476 _ _).trans (hb.2 OnePoint.infty))
  rw [aux_eq_lem_13133] at h₁ h₂
  rw [aux_sym_8690.aux_sym_332, ← aux_sym_3844.aux_eq_lem_4150, abs_le]
  constructor <;> linarith

theorem aux_lem_29095 {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : aux_sym_8690 Λ M, ∀ s, aux_decl_247 (g s) (c.1 s) ≤ ε) :
    auxDef_10640 Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [aux_le_lem_7107 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem le_of_tendsto_nhds_lem_4 (c : ℕ → aux_sym_8690 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, aux_decl_247 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : aux_sym_8690 Λ M, ∀ n s, aux_decl_247 (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => aux_decl_247 ((c n).1 s) b) atTop (𝓝 0) := fun s => aux_lem_21994 _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have aux_sym_3679 : ∀ n s, aux_decl_247 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [aux_le_lem_7107 (b s) ((c m).1 s) ((c n).1 s), aux_eq_lem_10867 (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, aux_lem_29095 fun ε hε => ?_⟩, aux_sym_3679⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (aux_sym_3679 n s).trans hn.le⟩

theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a b a' b' : L) :
    aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  linarith [aux_le_lem_4938 a b a' b', aux_le_lem_7355 (a ⊔ a') (b ⊔ b')]

theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a b a' b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  linarith [aux_le_lem_4938 a b a' b', aux_le_lem_7355 (a ⊓ a') (b ⊓ b')]

theorem tendsto_lem_4 (f : ℕ) : Tendsto (Λ.aux_sym_196 f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_nhds_lem_94 {𝔞 𝔟 : AuxNs4727 M} (ha : 𝔞.AuxNs586) (hb : 𝔟.AuxNs586) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.aux_decl_208 𝔟).aux_sym_332) :=
  (AuxNs4727.tendsto_nhds_lem_5 ha hb).comp (tendsto_lem_4 f)

theorem le_of_eventually_lem_9 (x y : aux_sym_8690 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := aux_exists_lem_287 x y (ε := ε / 4) (by positivity)
  have aux_sym_3679 : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [aux_le_lem_3476 (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      aux_le_lem_6183 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.aux_decl_208 𝔟).aux_sym_332 :=
    ge_of_tendsto (tendsto_nhds_lem_94 (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (aux_sym_3679 t)).2])
  have h₂ : (𝔞.aux_decl_208 𝔟).aux_sym_332 ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := AuxNs4727.aux_le_lem_9253 𝔞 𝔟 (aux_ne_zero_lem_515 _)
  linarith [(abs_le.1 (aux_sym_3679 s)).1]

theorem le_of_eventually_lem_3 (x y : aux_sym_8690 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, aux_sym_4922, sub_le_comm] at h ⊢
  exact le_of_eventually_lem_9 x y h s

theorem le_of_eventually_lem_2 (x y : aux_sym_8690 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, aux_decl_247 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : aux_decl_247 (x.1 s) (y.1 s) ≤ ε := by
  simp only [aux_eq_lem_1684, aux_sym_4922] at h ⊢
  linarith [le_of_eventually_lem_9 x y (c := (x.aux_sym_332 + y.aux_sym_332 - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem le_of_tendsto_nhds_lem_21 {x y : aux_sym_8690 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  aux_le_lem_4638 (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    le_of_eventually_lem_3 x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem aux_lem_9777 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : aux_sym_8690 Λ M, ∀ᶠ s in cofinite, aux_decl_247 (c.1 s) (g s) ≤ ε) :
    ∃ c : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := le_of_tendsto_nhds_lem_4 c lim fun m n => le_of_eventually_lem_2 _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [aux_le_lem_7107 ((c m).1 s) (g s) ((c n).1 s), aux_eq_lem_10867 (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (aux_le_lem_7355 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [aux_le_lem_7107 (b.1 s) ((c n).1 s) (g s), hb n s]

end AuxNs1795
end aux_sym_10033
end aux_sym_4249
