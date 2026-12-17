import Proofs.NumberField.NumberFieldPlacePoly16
import Proofs.NumberField.NumberFieldPlaceMvpoly82

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

def placeFinrankLogDef : Prop := numberFieldDef_25 fun F _ _ _ => numberFieldDef_25 fun E _ _ _ => ∀ (P : AuxNs72 F) (T : Ext E) (D : AuxNs1162 F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue aux_sym_7787 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * aux_sym_225 (D.fin v) + χ * (P.aux_sym_5212 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.aux_sym_134 y ≤ finrank ℚ E * ((R.sum (fun l k => k * aux_sym_225 l) + χ * aux_decl_142 F) / finrank ℚ F + χ * Real.log n + a)

def placeMatrixFinrankDef_4 : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, numberFieldDef_40 fun F K _ _ _ _ _ _ C =>
  numberFieldDef_25 fun E _ _ _ => ∀ (Y : Frame aux_sym_7787 K) (n₀ n₁ s r : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), AuxStruct101 F ≤ AuxStruct101 E → finrank ℚ F ≤ d →
  aux_sym_2928 aux_sym_7787 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → aux_sym_270 C g n₀ n₁ N₀ Y b e A₀ →
  AuxNs6129 F b u η → numberFieldMatrixDetDef_28 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, AuxNs1701 C Y g l J (R l)) →
  Submodule.span aux_sym_7787 (.range f) = Y.R m 0 → norm_aux C Y m f γ γ' → aux_sym_10069 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2) * aux_decl_142 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + aux_decl_142 F + 1))

theorem aux_lem_12187 (pl : AuxNs1230) (aux_sym_6886 : placeFinrankLogDef_4) : placeFinrankLogDef := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := aux_sym_6886 F E P T D 0 n χ a hn hχ
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * aux_sym_225 (D.fin v))
  have s0 : (Function.support fun l => R l * aux_sym_225 l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have aux_sym_1305 := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (aux_sym_1305.preimage' fun w _ => D.fibre w).subset fun v aux_sym_6589 => right_ne_zero_of_mul ((aux_sym_619 v).symm.trans_ne aux_sym_6589)
  have s1 := D.aux_sym_5018 _ aux_sym_1305
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (aux_sym_2778.union f1).subset (Function.support_add _ _), fun v => by simp [y2, aux_sym_7014],
    fun v => by simp [h_step_28263, aux_sym_619, mul_add, add_comm], ?_⟩
  simp only [Ext.aux_sym_134, Pi.add_apply, aux_sym_7014, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at aux_sym_9215 ⊢
  rw [finsum_add_distrib aux_sym_2778 f1, ← add_assoc]
  simp only [aux_sym_619, s1]
  refine (add_le_add_left aux_sym_9215 _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem aux_lem_358 {V m e aux_sym_1701 aux_sym_4070 ty Y c h_step_51660 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_step_51660 ≤ A) (h1 : e * (V - aux_sym_1701) ≤ aux_sym_4070) (h2 : aux_sym_4070 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_step_51660 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (aux_sym_1701 + m * (m - 1) / 2 * c) + B + t := by
  have aux_sym_8407 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_step_51660 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have aux_sym_6691 : m * (m - 1) / 2 * (Y + c + h_step_51660 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have aux_sym_5404 := mul_le_mul_of_nonneg_left aux_sym_6691 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem aux_lem_16115 (pl : AuxNs1230) (aux_sym_1403 : AuxStruct317) (ch : aux_decl_748) (st : finrankDef_26) (left : finrankDef) (aux_sym_3743 : placeMatrixFinrankDef_3)
    (psum : placeFinrankLogDef) : placeMatrixFinrankDef_4 := by
  intro g d N₀ J hg
  obtain ⟨aux_sym_1633, h_step_35244, h_step_47666⟩ := aux_sym_3743 d N₀ J
  choose AuxStruct76 h_step_24630 h_step_43670 using fun s => aux_sym_1403.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s := Finset.sum_nonneg fun s _ => h_step_24630 s
  refine ⟨aux_sym_1633 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨aux_sym_1701, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨aux_sym_1701 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη aux_sym_4595 hmo h_step_27897
    hR aux_sym_2720 hno
  obtain ⟨h_step_52623, h_step_55425⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ aux_sym_4595
  obtain ⟨P⟩ := pl.aux_sym_5528 F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_step_48060⟩ := h_step_47666 F K n C hd P Y s r g n₀ n₁ b u η _ e R h_step_52623 hmo hgen hg h₀ h₁ hodd
    aux_sym_4595.rat.2 h_step_55425 hR
  obtain ⟨Z, aux_sym_5944⟩ := h_step_27897 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f aux_sym_2720)
  obtain ⟨E', _, _, _, h_step_266, h_step_25909⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_step_266)
  choose ι hι using fun a : F => (hFE.trans h_step_266) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, aux_sym_5826⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_step_266 h_step_52623
    (fun j => aux_sym_2720 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := aux_sym_4595.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := aux_sym_4595.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_step_30850 : 0 ≤ W := aux_sym_989.trans hW
  have x0 : 0 ≤ W + aux_decl_142 F + 1 := by positivity
  have x1 : 0 ≤ aux_sym_1633 * (d * d + 1) * (W + aux_decl_142 F + 1) := by positivity
  have aux_sym_9368 := mul_nonneg hS x0
  have aux_sym_9616 : 0 ≤ (2 * g - 2) * N₀ * (W + aux_decl_142 F + 1) := by positivity
  have hh : aux_sym_1633 * (finrank ℚ F * (finrank ℚ F * W) + ht b + aux_decl_142 F + 1) ≤ η + (aux_sym_1633 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s + (2 * g - 2) * N₀) * (W + aux_decl_142 F + 1) := by
    have aux_sym_2778 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (aux_decl_142 F + 1) := by positivity
    have h_step_28263 : aux_sym_1633 * (finrank ℚ F * (finrank ℚ F * W) + ht b + aux_decl_142 F + 1) ≤ aux_sym_1633 * ((d * d + 1) * (W + aux_decl_142 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h_step_35244
    nlinarith
  have key := aux_sym_5944 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_step_25909
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_step_43670 s F hd b r u η hη h_step_52623.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine aux_lem_358 hE (by exact_mod_cast hm) (h_step_51660 := (2 * g - 2) * N₀) hη ?_ hlt key (aux_sym_5826.trans (le_of_eq (by ring)))
    have : 0 ≤ aux_sym_1633 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' aux_sym_7787).mapMatrix ((c ν w).map ι) = (algebraMap F aux_sym_7787).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' aux_sym_7787).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have aux_sym_2778 : AuxStruct76 s ≤ ∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s :=
      Finset.single_le_sum (fun s _ => h_step_24630 s) (Finset.mem_range.2 (by omega))
    have y2 : AuxStruct76 s * (ht b + aux_decl_142 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), AuxStruct76 s) * (W + aux_decl_142 F + 1) :=
      mul_le_mul aux_sym_2778 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (aux_sym_1403.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have aux_sym_7858 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_step_48060 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.aux_sym_5051 v)
    rw [hyf]
    simpa only [aux_sym_192, Matrix.map_apply, hι] using this


private theorem aux_le_lem_7953 {V M aux_sym_6930 χ L f d aux_sym_8442 η A' W V₀ aux_sym_1633 aux_sym_998 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_step_30459 : 0 ≤ aux_sym_8442) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_step_42474 : W ≤ a * (H + 1)) (h_step_35244 : aux_sym_1633 ≤ aux_sym_998)
    (e1 : aux_sym_8442 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (aux_sym_7858 : ε₂ * (ε₁ + aux_sym_8442) * a ≤ ε / 3) (aux_sym_755 : ε₂ * aux_sym_8442 * d ≤ ε)
    (h : V ≤ M * ((aux_sym_6930 + χ * L) / f + aux_sym_8442 * η) + A' + (V₀ + ε₂ * (H + 1) + aux_sym_1633) + ε₂ * (η + aux_sym_8442 * (W + L + 1))) :
    V ≤ V₀ + M * ((aux_sym_6930 + (χ + ε) * L) / f + ε * H) +
      (M * (aux_sym_8442 * ε₁ * (a + 1)) + A' + ε₂ + aux_sym_998 + ε₂ * (ε₁ + aux_sym_8442) * (a + 1)) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_8407 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have aux_sym_6691 : aux_sym_8442 * η ≤ ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left aux_sym_8407 h_step_30459
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have aux_sym_5404 : M * (aux_sym_8442 * η) ≤ M * (ε / 3 * H + aux_sym_8442 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left aux_sym_6691 aux_sym_7333
  have aux_sym_9087 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have aux_sym_7089 : ε₂ * (η + aux_sym_8442 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + aux_sym_8442) * (a + 1) := by
    have c1 : aux_sym_8442 * (W + 1) ≤ aux_sym_8442 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_step_30459
    have c2 : ε₂ * (η + aux_sym_8442 * (W + 1)) ≤ ε₂ * ((ε₁ + aux_sym_8442) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have aux_sym_10146 := mul_le_mul_of_nonneg_right aux_sym_7858 hH
    have aux_sym_10046 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have aux_sym_4226 : ε₂ * aux_sym_8442 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * aux_sym_8442 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans aux_sym_755
    have c2 : ε₂ * aux_sym_8442 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have aux_sym_3940 : (aux_sym_6930 + (χ + ε) * L) / f = (aux_sym_6930 + χ * L) / f + ε * L / f := by ring
  rw [aux_sym_3940]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem aux_lem_19075 (pl : AuxNs1230) (aux_sym_1403 : mvpolyFinrankFinsetDef) (ch : aux_decl_748) (core : placeMatrixFinrankDef_4) (ar : numberFieldMvpolyDef_4) :
    numberFieldPlaceMatrixDef_25 := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, aux_sym_9696⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨aux_sym_8442, h_step_30459, h_step_20283⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := aux_sym_8442 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + aux_sym_8442) * |A₀| + aux_sym_8442 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => aux_sym_1403 d s ε₁ p1
  obtain ⟨A', hc⟩ := h_step_20283 m hm
  refine ⟨m * (m - 1) / 2 * (aux_sym_8442 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + aux_sym_8442) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, aux_sym_4595, hV, h_step_27897⟩ := aux_sym_9696 F K C hgen
  refine ⟨Y, s, b, V, ⟨aux_sym_4595.branch, ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩, aux_sym_4595.rat.1, aux_sym_4595.card⟩, aux_sym_4595.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli aux_sym_2720 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [aux_sym_2720, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_step_26873, hmo⟩ := hP s F hd b ⟨aux_sym_4595.branch.inj, aux_sym_4595.ne, aux_sym_4595.aux_sym_940⟩
  have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_step_26873.1; omega)
    (by positivity) aux_sym_4595 hmo (h_step_27897 J m hm r p.1 p.2 u h_step_26873 ε₂ p2) hR aux_sym_2720 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_3668 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_35244 : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := aux_sym_4595.card; omega))
  have x1 : 0 ≤ ε₂ * (aux_sym_8442 * d) := by positivity
  have aux_sym_9368 : 0 ≤ ε₂ * ((ε₁ + aux_sym_8442) * |A₀|) := by positivity
  have fin := aux_le_lem_7953 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_30459 hH hε p1 p2 rfl aux_sym_4595.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_step_35244 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end aux_sym_5167.AuxNs6225.AuxNs9
