import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix42
import Proofs.IntermediateField.IntermediateFieldMvpolyFilterLe

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open AuxNs6225.aux_sym_170 (aux_sym_7835)
open scoped Classical

namespace AuxNs5350

structure aux_sym_5591 where
  S : AuxNs38
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, aux_sym_5460 (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def aux_sym_5591.aux_sym_110 (π : aux_sym_5591) : ℕ × ℝ × AuxNs4607 :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, aux_decl_401 π.ε)

instance : AuxNs32 aux_sym_5591 := ⟨fun π => sz π.aux_sym_110⟩

def aux_sym_5591.aux_decl_302 (π : aux_sym_5591) : ℝ := π.ε / (Nat.card (aux_sym_311 π.S π.n) * (π.A₀ + 1) + 1)

theorem aux_lem_14486 : AuxNs5212 aux_sym_5591.S ∧ AuxNs5212 aux_sym_5591.n ∧ AuxNs5212 aux_sym_5591.J ∧ AuxNs5212 aux_sym_5591.a ∧ AuxNs5212 aux_sym_5591.n' ∧ AuxNs5212 fun π : aux_sym_5591 => π.aux_decl_302⁻¹ := by
  have k : AuxNs5212 aux_sym_5591.aux_sym_110 := AuxNs5212.id' (α := aux_sym_5591)
  have t {f : aux_sym_5591 → ℕ} (h : ∀ π : aux_sym_5591, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : AuxNs5212 f := k.aux_decl_90.aux_sym_224 h
  have L : AuxNs5212 fun π : aux_sym_5591 => π.S.L := t fun _ => by omega
  have L₁ : AuxNs5212 fun π : aux_sym_5591 => π.S.L₁ := t fun _ => by omega
  have m : AuxNs5212 fun π : aux_sym_5591 => π.S.m := t fun _ => by omega
  have L' : AuxNs5212 fun π : aux_sym_5591 => π.S.L' := AuxNs5212.aux_sym_224 (by fun_prop) fun π => π.le.2.2.2
  have M : AuxNs5212 fun π : aux_sym_5591 => π.S.M := AuxNs5212.aux_sym_224 (by fun_prop) fun π => π.le'.1
  have M' : AuxNs5212 fun π : aux_sym_5591 => π.S.M' := AuxNs5212.aux_sym_224 (by fun_prop) fun π => π.le'.2.1
  have M₁ : AuxNs5212 fun π : aux_sym_5591 => π.S.M₁ := AuxNs5212.aux_sym_224 (by fun_prop) fun π => π.le'.2.2
  have n : AuxNs5212 aux_sym_5591.n := t fun _ => by omega
  have S : AuxNs5212 aux_sym_5591.S := ((((((k.aux_decl_90.add L).add L).add L').add M).add M').add M₁).aux_lem_20965 fun π => by
    have := π.le
    rw [aux_eq_lem_1084, aux_lem_7592, aux_sym_5591.aux_sym_110]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.aux_sym_224 fun π => π.le.2.2.1, ?_⟩
  simp only [aux_sym_5591.aux_decl_302, inv_div]
  exact (((aux_lem_29679 S n).2.aux_decl_221.aux_lem_9962 (k.snd.aux_decl_90.aux_lem_30031 (.const 1))).aux_lem_30031 (.const 1)).aux_lem_10263 k.snd.snd

theorem aux_lem_554 {k : Type} [Field k] {S : AuxNs38} (z : aux_sym_25 k S) : z.auxDef_76 (⊤ : Subfield k) := by
  simp [aux_sym_25.auxDef_76, AuxNs204.auxDef_76]

theorem aux_decl_300 (ol : AuxStruct3) (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (aux_sym_4077 : AuxNs324) (gt : auxDef_581) (aux_sym_741 : AuxNs339) (aux_sym_1771 : aux_sym_4585.subfieldDef_13)
    (aux_sym_3431 : aux_sym_4585.AuxStruct92) : ∃ B : ℕ → ℕ, AuxNs5212 B ∧ ∀ π : aux_sym_5591, 0 < π.aux_decl_302 → aux_sym_4585.linearMapDef_91 π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : aux_sym_7787 →+* ℂ) (c : aux_sym_311 π.S π.n → aux_sym_7787) (z : aux_sym_25 aux_sym_7787 π.S), AuxNs297 π.p (σ ∘ Sum.elim c (aux_sym_271 z)) →
        AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ i, AuxStruct101 E (c i)) → z.auxDef_76 (algebraMap E aux_sym_7787).fieldRange →
          auxDef_241 T (fun v => z.auxDef_11054 π.J v) ∧
            -(finrank ℚ E * (π.aux_decl_302 * ht c + B (sz π.aux_sym_110))) ≤ T.aux_sym_134 fun v => z.auxDef_11054 π.J v := by
  obtain ⟨S, n, J, a, n', aux_sym_5656⟩ := aux_lem_14486
  obtain ⟨C, aux_sym_2812, hC⟩ := aux_sym_9502.transfer aux_sym_5591 (fun π => aux_sym_311 π.S π.n ⊕ AuxStruct7 π.S) (fun π => aux_sym_311 π.S π.n) (fun _ => .inl)
    (fun π => AuxNs297 π.p) (aux_lem_29679 S n) (of_mvpoly_lem_387 aux_sym_9502 wl S n n' a aux_sym_5591.p aux_sym_5591.hp) (fun π => aux_decl_403 aux_sym_9502 wl aux_sym_741 aux_sym_4077 π.p) _ aux_sym_5591.aux_decl_302
    (gt aux_sym_5591 _ aux_sym_5591.S (fun π => (aux_decl_51 π.S).map .inr) aux_sym_5591.J S J) aux_sym_5656
  obtain ⟨B, aux_sym_1948, -, hB⟩ := aux_sym_2812.bound
  refine ⟨B, aux_sym_1948, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [aux_eq_lem_8752 x _ hx]
    refine aux_sym_3431 _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (aux_sym_1771 ℂ ⊤ _ (aux_sym_10990 (x ∘ .inl) X e f Q).aux_sym_373 π.J (aux_lem_554 _)).1
    have := (ol.term.aux_sym_5298 ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.aux_sym_6199.fld_761.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (aux_sym_4821 hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end AuxNs5350

open AuxNs5350 AuxNs6225.AuxStruct29.aux_sym_4585 in
theorem aux_sym_8504 : auxDef_10303 := by
  intro ol aux_sym_9502 wlo wf wl aux_sym_4077 en li gt
  have ⟨k, aux_sym_4826, v, hp, t, sp⟩ := ol
  have re := aux_sym_7686 k.aux_sym_5632 v.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 k.aux_sym_5632 v.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 v re) (aux_lem_23599 k.aux_sym_5632 v v.aux_sym_8986 (aux_lem_2065 v.poly) re)
  have no := aux_lem_26300 t.aux_sym_6674 aux_sym_6979
  have ce := aux_sym_5773 wlo.1 t aux_sym_6979 (aux_lem_11310 k.aux_sym_5632 t re)
  have aux_sym_5344 := aux_lem_4382 k.aux_sym_5632 re
  have ta := aux_lem_21565 t.aux_sym_6674
  have aux_sym_6786 := aux_lem_28959 v.aux_sym_8556 hp
  have aux_sym_9863 := aux_decl_293 t.aux_sym_6674 aux_sym_6979 no ce aux_sym_5344 aux_sym_6786 (aux_lem_12040 k.aux_sym_5632 v.aux_sym_3699 t.aux_sym_6674)
  have aux_sym_741 := aux_decl_806 wlo.1 sp aux_sym_6979 (aux_lem_11596 k.aux_sym_5632 v.aux_sym_3699) no
  obtain ⟨B, aux_sym_1948, hB⟩ := AuxNs5350.aux_decl_300 ol aux_sym_9502 wl aux_sym_4077 gt aux_sym_741 (aux_lem_12167 t (aux_lem_10065 t) (aux_lem_879 t (aux_lem_10065 t)))
    (aux_sym_3431 k aux_sym_4826 wlo.1 wlo.2.2.1 wf ce aux_sym_5344 ta (aux_lem_28229 k.aux_sym_5632) (aux_lem_17219 k.fld_761 wlo.2.1 t aux_sym_6979))
  refine ⟨fun x => B (sz x), (aux_sym_1948.comp (AuxNs5212.size .id')).aux_decl_221, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f h_step_26873 => ?_⟩
  have h (c : aux_sym_4585.AuxNs230 g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, AuxStruct101 c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, aux_decl_401 ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.aux_sym_3390.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := aux_decl_447 sp en no aux_sym_7787 c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (aux_lem_19692 hN m).1 ((aux_lem_19692 hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * aux_sym_377 c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : aux_sym_5591 := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := aux_sym_2482.swap _ (fun ν w i => ∑ j, aux_sym_7737 (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aux_sym_7737, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := ring_hom_complex_exists_of_mvpoly_lem li (aux_lem_29739 sp) (aux_lem_10553 sp) ta (S := π.S) (c := c.a) (p := p) c.C.aux_sym_3472.1 c.aux_sym_3390
      ⟨coeff_of_mvpoly_lem_24 c.C.aux_sym_3472, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg aux_sym_271 h4.symm⟩
    obtain ⟨h5, aux_sym_10106, h7⟩ := c.aux_sym_9416 hp (aux_lem_10118 hp aux_sym_6786) hA
    set κ : ℝ := Fintype.card (aux_sym_4585.AuxNs5963 g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have h_step_18868 : 0 ≤ κ := by positivity
    have he : π.aux_decl_302 = ε / (κ + 1) := by rw [aux_sym_5591.aux_decl_302, Nat.card_eq_fintype_card]
    obtain ⟨h_step_21241, h_step_256⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have h_step_42554 : π.aux_decl_302 * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have h_step_11541 := mul_le_mul_of_nonneg_left h_step_42554 (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add h_step_256 le_rfl).trans (h2 h_step_21241)
    change _ ≤ _ + _ * (_ + (B (sz π.aux_sym_110) : ℝ) + _)
    linarith
  have aux_sym_2060 : AuxNs146 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim aux_sym_7787 K X m (hf.aux_sym_2928 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, h_step_26873⟩
    rw [Set.finrank, h_step_26873, h3 hm, hf.aux_sym_2928, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := aux_sym_741 aux_sym_7787 K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (aux_lem_19692 hf.card m).1
    ((aux_lem_19692 hf.card m).2 _ hL) f f₁ aux_sym_2060 hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → aux_sym_7787 :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l aux_sym_5944 hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : AuxStruct101 E (a₀ i) := aux_sym_5944 _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.aux_sym_134 y, T.aux_sym_134 l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E aux_sym_7787).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_step_22432
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E aux_sym_7787).fieldRange (fun a ha => aux_sym_5944 a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_step_22432
    subst hD
    have h4 := aux_sym_9863 E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_step_22432
      le_rfl aux_sym_2060 hV (fun a ha => aux_sym_5944 a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end aux_sym_5167.aux_sym_7037
