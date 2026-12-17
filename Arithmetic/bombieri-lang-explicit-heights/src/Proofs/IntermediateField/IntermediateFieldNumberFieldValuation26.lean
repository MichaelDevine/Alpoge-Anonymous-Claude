module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.Valuation.ValuationAlgHomSubringEq
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq42

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

section Val
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold AuxStruct13.val
  rw [dite_eq_left (z.A.mul_mem hx hy), dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

private theorem aux_eq_lem_60 (m : ℤ) : z.val (m : K) = m := by
  unfold AuxStruct13.val
  rw [dite_eq_left (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private theorem aux_lem_319 : z.val (1 : K) = 1 := by simpa using aux_eq_lem_60 z 1

private theorem aux_sym_63 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← aux_lem_585 z hx hx', mul_inv_cancel₀ h0]
  exact aux_lem_319 z

end Val

private theorem aux_le_lem_8665 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (m : ℤ) : w (m : F) ≤ m.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using w.apply_nat_le_self n
  · simpa [AbsoluteValue.map_neg] using w.apply_nat_le_self n

theorem aux_lem_16204 : auxDef_1547 := by
  intro G G' hL hS hR E g α β _ _ a b ha hb H F _ _ z w hz hw
  classical
  have hG := hL.1
  have h_step_32240 := hS.1
  have h_step_21305 : ∀ {i : ℕ}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => Lift.le hL le_rfl hi
  have h_step_11608 : ∀ {i : ℕ} {f : E.K}, i ≤ 99 → aux_sym_9536 (G^[i] g) E.y f → f ∈ z.A :=
    fun hi hf => hz _ (aux_sym_10705 (h_step_21305 hi) hf)
  obtain ⟨k₁, hk₁⟩ : ∃ k, b k ≠ 0 := by
    obtain ⟨k, hk⟩ := H ⊤ (fun _ => trivial) (fun _ => trivial)
    refine ⟨k, fun h0 => ?_⟩
    rw [h0, map_zero, Valuation.map_zero] at hk
    exact absurd hk (not_le.2 zero_lt_one)
  have hinv : ∀ k, aux_sym_9536 (G^[1] g) E.y (b k)⁻¹ := fun k =>
    (h_step_32240 E g (b k) (b k) (hb.2.2 k) (hb.2.2 k)).2.2.2.1
  have h_step_11398 : ∀ k, b k ∈ z.A := fun k => h_step_11608 (i := 0) (by norm_num) (hb.2.2 k)
  have h_step_17612 : ∀ k, (b k)⁻¹ ∈ z.A := fun k => h_step_11608 (by norm_num) (hinv k)
  have h_step_7558 : ∀ k, b k ≠ 0 → z.val (b k) ≠ 0 := fun k hk h0 => by
    have := aux_lem_585 z (h_step_11398 k) (h_step_17612 k)
    rw [mul_inv_cancel₀ hk, h0, zero_mul] at this
    exact one_ne_zero ((aux_lem_319 z).symm.trans this)
  have : Nonempty β := ⟨k₁⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => w (z.val (b k))
  have hb₀ : b k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ k₁
    have h2 : z.val (b k₀) = 0 := by
      rw [h0]; simpa using aux_eq_lem_60 z (K := E.K) 0
    rw [h2, map_zero] at h1
    exact absurd h1 (not_le.2 (w.pos (h_step_7558 k₁ hk₁)))
  have hv₀ := h_step_7558 k₀ hb₀
  have hw₀ : 0 < w (z.val (b k₀)) := w.pos hv₀
  let c : Empty → E.K := fun e => e.elim
  let y : α ⊕ β → E.K := Sum.elim a fun k => b k * (b k₀)⁻¹
  have hq : ∀ k, aux_sym_9536 (G^[2] g) E.y (b k * (b k₀)⁻¹) := fun k => by
    rw [show G^[2] g = G (G^[1] g) from Function.iterate_succ_apply' G 1 g]
    exact (h_step_32240 E (G^[1] g) (b k) (b k₀)⁻¹ (aux_sym_10705 (hG.aux_sym_582 1 g) (hb.2.2 k)) (hinv k₀)).2.1
  have hcard : card E.τ ≤ G^[2] g := hb.1.trans (hG.aux_sym_582 2 g)
  have hFc : E.AuxStruct302 (G^[2] g) c := ⟨hcard, by simp, fun l => l.elim⟩
  have h_step_16711 : E.AuxStruct302 (G^[2] g) y := by
    refine ⟨hcard, ?_, ?_⟩
    · rw [Fintype.card_sum]
      exact hG.up (hG.aux_sym_266 (i := 0) ha.2.1 hb.2.1) (by norm_num)
    · rintro (i | k)
      · exact aux_sym_10705 (hG.aux_sym_582 2 g) (ha.2.2 i)
      · exact hq k
  have hρ : aux_sym_9536 (G^[2] g) E.y (b k₀)⁻¹ := aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) (hinv k₀)
  have hgen : ∀ q : ℚ, (q : E.K) ∈ Algebra.adjoin (gen c) (Set.range y) := fun q => by
    have h1 : (q : E.K) ∈ gen c := by simp
    exact (Algebra.adjoin (gen c) (Set.range y)).algebraMap_mem (⟨(q : E.K), h1⟩ : gen c)
  have hsub : ∀ V : ValuationSubring E.K, (Algebra.adjoin (gen c) (Set.range y) : Set E.K) ⊆ V →
      (b k₀)⁻¹ ∈ V := by
    intro V hV
    by_contra hnot
    obtain ⟨O, hO⟩ := alg_hom_iff_lem_67 V
    obtain ⟨k, hk⟩ := H O (fun q => by
        rw [← map_ratCast (algebraMap E.K (AlgebraicClosure E.K)) q, hO]
        exact hV (hgen q))
      (fun i => (hO _).2 (hV (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)))
    have h_step_2843 : b k ≠ 0 := by
      rintro h0
      rw [h0, map_zero, Valuation.map_zero] at hk
      exact absurd hk (not_le.2 zero_lt_one)
    have hx : algebraMap E.K (AlgebraicClosure E.K) (b k) ≠ 0 := (map_ne_zero _).2 h_step_2843
    rw [Valuation.one_le_val_iff _ hx, ValuationSubring.valuation_le_one_iff, ← map_inv₀, hO] at hk
    have hqV : b k * (b k₀)⁻¹ ∈ V := hV (Algebra.subset_adjoin ⟨Sum.inr k, rfl⟩)
    apply hnot
    have := V.mul_mem _ _ hk hqV
    rwa [← mul_assoc, inv_mul_cancel₀ h_step_2843, one_mul] at this
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (b k₀)⁻¹ := by
    set A := Algebra.adjoin (gen c) (Set.range y)
    have hmem : (b k₀)⁻¹ ∈ ⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring :=
      Subring.mem_iInf.2 fun V => hsub V.1 V.2
    rw [iInf_valuationSubring_superset] at hmem
    obtain ⟨p, hp, hpx⟩ := hmem
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    refine ⟨p.map (Subring.inclusion hle), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨S, h_step_24276, h_step_52683, h_step_43592⟩ := hR E (G^[2] g) Empty (α ⊕ β) c y (b k₀)⁻¹ hFc h_step_16711 hρ hint
  have h_step_35753 : ∀ s ∈ S, aux_sym_9536 (G^[3] g) E.y s := fun s hs => by
    rw [Function.iterate_succ_apply' G 2 g]
    exact h_step_24276.2 s hs
  have hc0 : gen c = ⊥ := by
    show IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have aux_sym_8683 : ∀ s ∈ S, ∃ r : ℚ, algebraMap ℚ E.K r = s := fun s hs =>
    IntermediateField.mem_bot.1 (hc0 ▸ h_step_52683 s hs)
  choose r hr using aux_sym_8683
  have hden : ∀ s (hs : s ∈ S), (r s hs).den ≤ 2 ^ G^[3] g ∧ (r s hs).num.natAbs ≤ 2 ^ (2 * G^[3] g) :=
    fun s hs => aux_sym_5167.V.aux_sym_7037.aux_sym_8946.IntermediateFieldMvpolyNs69.aux_lem_9603 E.indep _ (by rw [hr]; exact h_step_35753 s hs)
  set N := ∏ s ∈ S.attach, (r s.1 s.2).den
  have h_step_7190 : 0 < N := Finset.prod_pos fun s _ => (r s.1 s.2).den_pos
  have hdvd : ∀ s (hs : s ∈ S), (r s hs).den ∣ N := fun s hs =>
    Finset.dvd_prod_of_mem (fun s : S => (r s.1 s.2).den) (Finset.mem_attach _ ⟨s, hs⟩)
  have h2 : 2 ≤ G^[3] g := by have := hG.aux_le_lem_9459 3 g; omega
  have h4 : 2 ^ G^[3] g ≤ G^[4] g := hG.aux_sym_1341 (i := 3) le_rfl
  have hN : N ≤ G^[5] g := by
    have hc : S.attach.card ≤ G^[4] g := by
      rw [Finset.card_attach]
      exact hG.up (i := 3) (by rw [Function.iterate_succ_apply' G 2 g]; exact h_step_24276.1) (by norm_num)
    calc N ≤ (2 ^ G^[3] g) ^ S.attach.card := Finset.prod_le_pow_card _ _ _ fun s _ => (hden s.1 s.2).1
      _ ≤ (G^[4] g) ^ (G^[4] g) :=
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hc).trans (Nat.pow_le_pow_left h4 _)
      _ ≤ G^[5] g := hG.aux_sym_32 le_rfl le_rfl
  set M := N * 2 ^ (2 * G^[3] g) with h_step_20107
  have hM : G (G^[2] g) * M ≤ G' g := by
    have h5 : 2 ^ (2 * G^[3] g) ≤ G^[5] g := hG.aux_sym_1341 (hG.aux_sym_351 (i := 3) h2 le_rfl)
    have aux_sym_10106 : M ≤ G^[6] g := hG.aux_sym_351 hN h5
    rw [← Function.iterate_succ_apply' G 2 g]
    exact h_step_21305 (i := 7) (by norm_num) |>.trans' (hG.aux_sym_351 (hG.up (i := 3) le_rfl (by norm_num)) aux_sym_10106)
  have hSA : ∀ s ∈ S, s ∈ z.A := fun s hs => h_step_11608 (i := 3) (by norm_num) (h_step_35753 s hs)
  have h_step_27226 : ∀ s (hs : s ∈ S), z.val s * (N : F) = (((r s hs).num * (N / (r s hs).den : ℕ) : ℤ) : F) := by
    intro s hs
    have h1 : s * (((r s hs).den : ℤ) : E.K) = ((r s hs).num : E.K) := by
      obtain ⟨q, hq⟩ : ∃ q : ℚ, q = r s hs := ⟨_, rfl⟩
      have hrs := hr s hs
      rw [← hq] at hrs ⊢
      rw [← hrs]
      calc algebraMap ℚ E.K q * ((q.den : ℤ) : E.K) = algebraMap ℚ E.K (q * ((q.den : ℤ) : ℚ)) := by
            rw [map_mul, map_intCast]
        _ = (q.num : E.K) := by rw [Int.cast_natCast, Rat.mul_den_eq_num, map_intCast]
    have h2 := congrArg z.val h1
    rw [aux_lem_585 z (hSA s hs) (intCast_mem _ _), aux_eq_lem_60, aux_eq_lem_60] at h2
    have h3 : (N : F) = (((r s hs).den : ℤ) : F) * ((N / (r s hs).den : ℕ) : F) := by
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' (hdvd s hs)]
    rw [h3, ← mul_assoc, h2, Int.cast_mul, Int.cast_natCast]
  have h_step_35341 : 0 < w (N : F) := w.pos (Nat.cast_ne_zero.2 h_step_7190.ne')
  have hyA : ∀ i, y i ∈ z.A := by
    rintro (i | k)
    · exact h_step_11608 (i := 0) (by norm_num) (ha.2.2 i)
    · exact h_step_11608 (i := 2) (by norm_num) (hq k)
  have hy1 : ∀ i, w (z.val (y i)) ≤ 1 := by
    rintro (i | k)
    · exact hw i
    · show w (z.val (b k * (b k₀)⁻¹)) ≤ 1
      rw [aux_lem_585 z (h_step_11398 k) (h_step_17612 k₀), aux_sym_63 z (h_step_11398 k₀) (h_step_17612 k₀) hb₀, map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hw₀).2 (hk₀ k)
  have h_step_4450 : w (z.val (b k₀)⁻¹) = (w (z.val (b k₀)))⁻¹ := by
    rw [aux_sym_63 z (h_step_11398 k₀) (h_step_17612 k₀) hb₀, map_inv₀]
  have h_step_34918 : ∀ s (hs : s ∈ S), w (z.val s) * w (N : F) = w ((((r s hs).num * (N / (r s hs).den : ℕ) : ℤ)) : F) :=
    fun s hs => by rw [← map_mul, h_step_27226 s hs]
  refine ⟨N, hN.trans (h_step_21305 (by norm_num)), h_step_7190, k₀, ?_⟩
  unfold aux_decl_754
  split_ifs with hna
  ·
    have h_step_29459 : ∀ m : ℤ, w (m : F) ≤ 1 := fun m =>
      hna.apply_intCast_le_one (by simp) w.map_one (fun x => w.map_neg x)
    have h_step_29418 : 1 ≤ 1 / w (N : F) :=
      (one_le_div h_step_35341).2 (by simpa using h_step_29459 N)
    have h_step_29000 : ∀ s ∈ S, w (z.val s) ≤ 1 / w (N : F) := fun s hs =>
      (le_div_iff₀ h_step_35341).2 ((h_step_34918 s hs).trans_le (h_step_29459 _))
    have h := (h_step_43592 F z hSA hyA (h_step_17612 k₀) w _ h_step_29418 h_step_29000 hy1).2 hna
    rw [h_step_4450, inv_eq_one_div, div_le_div_iff₀ hw₀ h_step_35341, one_mul, one_mul] at h
    rw [one_mul]
    exact h
  ·
    have hMN : (N : ℝ) ≤ M := by
      rw [h_step_20107]; exact_mod_cast Nat.le_mul_of_pos_right N (Nat.two_pow_pos _)
    have h_step_29418 : 1 ≤ (M : ℝ) / w (N : F) :=
      (one_le_div h_step_35341).2 ((w.apply_nat_le_self N).trans hMN)
    have h_step_29000 : ∀ s ∈ S, w (z.val s) ≤ (M : ℝ) / w (N : F) := by
      intro s hs
      refine (le_div_iff₀ h_step_35341).2 ((h_step_34918 s hs).trans_le ((aux_le_lem_8665 w _).trans ?_))
      rw [Int.natAbs_mul, Int.natAbs_natCast, h_step_20107, mul_comm N]
      exact_mod_cast Nat.mul_le_mul (hden s hs).2 (Nat.div_le_self _ _)
    have h := (h_step_43592 F z hSA hyA (h_step_17612 k₀) w _ h_step_29418 h_step_29000 hy1).1
    rw [h_step_4450] at h
    have h_step_6722 : (G (G^[2] g) : ℝ) * M ≤ G' g := by exact_mod_cast hM
    calc w (N : F) = (w (z.val (b k₀)))⁻¹ * (w (N : F) * w (z.val (b k₀))) := by field_simp
      _ ≤ (G (G^[2] g) : ℝ) * (M / w (N : F)) * (w (N : F) * w (z.val (b k₀))) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (G (G^[2] g) : ℝ) * M * w (z.val (b k₀)) := by field_simp
      _ ≤ G' g * w (z.val (b k₀)) := mul_le_mul_of_nonneg_right h_step_6722 hw₀.le

end aux_sym_5167.V.AuxNs1934.AuxNs228
