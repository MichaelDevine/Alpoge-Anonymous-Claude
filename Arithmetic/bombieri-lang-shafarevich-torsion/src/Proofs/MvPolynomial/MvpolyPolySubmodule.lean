module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe2
public import Proofs.MvPolynomial.MvpolyIdealLocalization4
public import Proofs.MvPolynomial.MvpolyPolySubmodule19
public import Proofs.MvPolynomial.MvpolyPolyIdeal14
public import Proofs.MvPolynomial.MvpolyIdealLocalizationLt
public import Proofs.MvPolynomial.MvpolyMatrixDetLe15
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 a P) (hab : a ≤ b) :
    aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 a q)
    (hab : a ≤ b) : AuxNs4315 b q :=
  ⟨h.1.trans hab, fun k => aux_sym_6714 (h.2 k) hab⟩

private theorem mvpoly_lem_83 {σ : Type} (b : ℕ) : aux_sym_388 b (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

private theorem mvpoly_lem_226 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : aux_sym_388 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem aux_lem_18725 {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : auxDef_11311 s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : auxDef_11311 S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, aux_sym_6714 hb hsS, hz⟩

private def aux_sym_287 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem aux_lem_2403 {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (aux_sym_287 f m j) := by
  unfold aux_sym_287
  split_ifs
  exacts [hf _, h0]

private theorem aux_subset_lem_21 {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (aux_sym_287 f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [aux_sym_287]⟩

private theorem ideal_eq_lem_50 {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (aux_sym_287 f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact aux_lem_2403 (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (aux_subset_lem_21 f hnm)

private theorem mem_of_ideal_lem_4 {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem aux_lem_6623 {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem aux_lem_29766 : auxDef_12898 := by
  intro G G' hL hT h_step_14264 g M s P h_step_52168 hP
  have hG : aux_sym_8606 G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := h_step_52168.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have h_step_34781 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have h_step_16018 : card (aux_sym_10374 g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, h_step_16059, hn₂⟩ := h_step_14264 g M s P h_step_52168 hP
  obtain ⟨c, hc, hcs, W, h_step_21476, hW, D, h_step_39816, hD⟩ := mvpoly_alg_hom_le_lem_2 hG hT hP h_step_52168
  obtain ⟨r, ch, hr, h_step_24646, h_step_54433, hch, h_step_55311, h_step_16211, k₁, k₂, hk₁, hk₂⟩ :=
    mvpoly_alg_hom_ne_zero_lem_14 P n₂ h_step_16059.2.1 h_step_16059.2.2.2.1 hn₂ σ₀ h_step_16059.1 h_step_16059.2.2.1
  obtain ⟨f₀, hf₀, h_step_41357, h_step_28234⟩ := mvpoly_poly_mem_lem hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.aux_sym_1341 (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.aux_sym_351 h2g h2g
  have aux_sym_2752 : card (aux_sym_10374 g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.aux_sym_351 h2g h2g
  have ht : card (aux_sym_10374 g 2 → aux_sym_10374 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.aux_sym_32 (hG.up (i := 0) h_step_16018 (by norm_num)) aux_sym_2752
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.aux_sym_582 1 s)
  have h_step_22058 : G s + 1 ≤ G^[3] s := hG.up (hG.aux_sym_266 (i := 1) le_rfl h1) (by norm_num)
  have h_step_49207 : 4 ^ g + card (aux_sym_10374 g 2 → aux_sym_10374 g M) * (G s + 1) ≤ G^[5] s :=
    hG.aux_sym_266 (hG.up h4 (by norm_num)) (hG.aux_sym_351 ht h_step_22058)
  set B := G^[5] s with h_step_18648
  have hsB : s ≤ B := hG.aux_sym_582 5 s
  have h2B : G^[2] s ≤ B := hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_9734 : ∀ f, aux_sym_388 B (W f) := fun f => aux_sym_6714 (h_step_21476 f).2 h2B
  have h_step_35767 : ∀ E, aux_sym_388 B (D E) := fun E => aux_sym_6714 (h_step_39816 E).2 h2B
  have h_step_42998 : ∀ k, aux_sym_388 B (ch k) := fun k => aux_sym_6714 (h_step_24646 k) h_step_49207
  set f := aux_sym_287 f₀ B with h_step_21895
  have hf : ∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.aux_sym_257 e :=
    aux_lem_2403 (p := fun F => F ∈ P.aux_decl_323 ∧ aux_sym_388 B F ∧ ∃ e, F.IsWeightedHomogeneous P.aux_sym_257 e)
      ⟨Ideal.zero_mem _, mvpoly_lem_83 B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, aux_sym_6714 (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have h_step_32556 : ∀ F ∈ P.aux_decl_323, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [h_step_21895, ideal_eq_lem_50 f₀ h2B]
    exact mem_of_ideal_lem_4 h2B (h_step_41357 F hF)
  obtain ⟨N₁, hN₁, h_step_22728, h_step_3470⟩ :=
    ideal_lt_of_mvpoly_alg_hom_lem_2 hG hT hP hsB h_step_52168 hc W hW h_step_9734 D hD h_step_35767 ch hch h_step_42998
  obtain ⟨Nf, h_step_53245, h_step_48345, h_step_23817⟩ := mvpoly_poly_eq_zero_of_alg_hom_lem_3 hG hT hP hsB h_step_52168 h_step_16059 hc W hW h_step_9734 D hD h_step_35767 ch hch
    h_step_42998 k₁ k₂ hk₁ hk₂ (h_step_54433 k₁) (h_step_54433 k₂)
  have h_step_8369 : G^[7] B = G^[12] s := by rw [h_step_18648, ← Function.iterate_add_apply]
  have h_step_7205 : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.aux_sym_3857 (by norm_num) le_rfl)
  have h_step_109 : G^[3] (G^[7] B) ≤ G' s := by
    rw [h_step_8369, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, aux_sym_7565, eqn, Δ, hm, h_step_32307, h_step_33472, h_step_19501, h_step_26873, hcd, h_step_3448, h_step_56079⟩ :=
    mvpoly_matrix_le_of_alg_hom_lem hG hT hP hsB le_rfl h_step_109 h_step_52168 f hf h_step_32556 hc W hW h_step_9734 D hD h_step_35767 ch hch h_step_42998
      (fun f => (h_step_21476 f).1) (fun E => (h_step_39816 E).1) h_step_54433
  have het := mvpoly_ideal_lem_5 hG hT hP hsB h_step_52168 hc W hW h_step_9734 D hD h_step_35767 ch hch h_step_42998
    (fun f => (h_step_21476 f).1) (fun E => (h_step_39816 E).1) h_step_54433 (G^[7] B)! h_step_7205
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have h_step_6083 : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have aux_sym_5044 : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [h_step_8369]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.aux_sym_266 le_rfl le_rfl
    have h_step_24143 : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.aux_sym_266 h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le h_step_24143 (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.aux_sym_351 (hG.aux_le_lem_4309 s |>.trans' (by norm_num))
      (hG.up (hG.aux_sym_32 (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.aux_sym_266 ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : AuxNs2301 P :=
    { c := c, aux_sym_5219 := hc, W := W, fld_2844 := fun f => (h_step_21476 f).1, alg_hom_aeval_fld := hW,
      D := D, fld_2192 := fun E => (h_step_39816 E).1, alg_hom_aeval_fld_2 := hD,
      r := r, ch := ch, fld_1805 := h_step_54433, fld_132 := hch, aeval_fld_6 := h_step_55311, aux_sym_4035 := h_step_16211,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, aux_sym_7565 := aux_sym_7565, eqn := eqn, Δ := Δ, aux_sym_4722 := h_step_32307, fld_2181 := h_step_33472, matrix_fld_6 := h_step_19501,
      span := h_step_26873, fld_2894 := hcd, ideal_fld := h_step_3448, etale := het,
      N₁ := N₁, fld_763 := hN₁, aux_sym_3634 := h_step_3470, Nf := Nf, fld_56 := h_step_53245, fibre := h_step_23817 }
  have hd : d.AuxNs302 (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.aux_sym_266 (i := 0) hs h_step_34781) (by norm_num)
    · have heq : (Sum.elim (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) (aux_sym_10183 g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)) (algHomDef_256 M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact aux_lem_18725 hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact aux_lem_6623 dvd_rfl (h_step_22728.trans h_step_7205) (h_step_48345.trans h_step_7205) aux_sym_5044
    · exact ⟨fun f => aux_sym_6714 (h_step_21476 f).2 h_step_6083, fun E => aux_sym_6714 (h_step_39816 E).2 h_step_6083,
        fun k => aux_sym_6714 (h_step_24646 k) (h_step_49207.trans (hL.le (i := 5) le_rfl (by norm_num))),
        mvpoly_lem_226 (le_trans (by omega) hsS) _⟩
    · refine ⟨aux_sym_287 f (G' s), aux_lem_2403 (p := fun F => F ∈ P.aux_decl_323 ∧ aux_sym_388 (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.aux_sym_257 e)
          ⟨Ideal.zero_mem _, mvpoly_lem_83 _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, aux_sym_6714 (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [ideal_eq_lem_50 f hBS]
        exact mem_of_ideal_lem_4 hBS (h_step_32556 F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := h_step_28234 y
        refine ⟨q, hq, of_mvpoly_poly_lem_7 hqb h_step_6083, ?_⟩
        rw [ideal_eq_lem_50 f hBS, h_step_21895, ideal_eq_lem_50 f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨aux_sym_7472, n, Δ', hn, hΔ, hb, aux_sym_6395, aux_sym_2720⟩ := h_step_56079 α
        exact ⟨fun i => aux_subset_lem_21 f hBS (aux_sym_7472 i), n, Δ', hn, hΔ, hb, aux_sym_6395,
          aux_lem_2403 (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) aux_sym_2720⟩
  exact AuxNs2301.aux_exists_lem_575 d hd h_step_52168

end aux_sym_5167.aux_sym_6953.AuxNs5683
