module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934.aux_sym_66 Function
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (AuxNs1230)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have aux_sym_8036 : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [aux_sym_8036]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' := by
  unfold AuxStruct121.AuxNs32 at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

private theorem aux_sym_6680 {X : AuxStruct121} {g g' : ℕ} {J : ℝ} (h : X.aux_sym_7257 g J) (hg : g ≤ g')
    (aux_sym_5952 : 0 ≤ J) : X.aux_sym_7257 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) aux_sym_5952
  unfold AuxStruct121.aux_sym_7257 at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem aux_sym_1765 {X : AuxStruct121} {g g' : ℕ} {Φ : Finset X.K} (h : X.AuxNs2493 g Φ)
    (hg : g ≤ g') : X.AuxNs2493 g' Φ := by
  unfold AuxStruct121.AuxNs2493 AuxNs1384 at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => aux_sym_10705 (h.1.2 x hx) hg⟩, h.2⟩

private theorem aux_sym_6036 {X : AuxStruct121} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.AuxNs670 g v) (hg : g ≤ g') : X.AuxNs670 g' v := by
  unfold AuxStruct121.AuxNs670 at h ⊢
  exact ⟨h.1, h.2.1, fun a i => aux_sym_10705 (h.2.2 a i) hg⟩

private theorem aux_lem_3672 (X : AuxStruct121) {g : ℕ} (hg : 1 ≤ g) : X.AuxNs670 g X.D := by
  unfold AuxStruct121.AuxNs670
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact aux_lem_12297 _ hg
    · exact aux_lem_19447 _ hg

private theorem option_sum_mem_of_finset_lem (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem sum_le_of_option_lem_2 {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have h_step_30459 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have h_step_31712 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have h_step_44184 : (support fun w => B w + g w + e w + p w).Finite :=
    (h_step_31712.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib h_step_31712 hp]
  exact finsum_le_finsum h_step_30459 h_step_44184 h

theorem aux_lem_21203 : AuxNs3379 := by
  intro aux_sym_3526 place G G' hL val volume aux_sym_6266 gate quot X E Φ r g v J h_step_21980 hΦ aux_sym_6589
    ⟨b, t, h_step_42392, ht, aux_sym_1270, hvt⟩
  have hG := hL.1
  have aux_sym_5952 : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', h_step_12022, -⟩ := h_step_21980.2.2
    exact le_trans (by exact_mod_cast (hG.aux_sym_3857 le_rfl hg').trans (hL.2 g')) h_step_12022.1
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) aux_sym_5952
  have h_step_22545 : g ≤ G g := (hG.aux_sym_117 g).le
  have h_step_38850 : G g ≤ G (G g) := (hG.aux_sym_117 _).le
  have h_step_15266 : X.aux_decl_607 G (G (G g)) J :=
    aux_sym_3526 G G' X g (G (G g)) 2 J hG (h_step_22545.trans h_step_38850) le_rfl
      (fun b _ => (hG.aux_sym_3857 (by norm_num) le_rfl).trans (hL.2 b)) h_step_21980
  have h_step_6422 := (val X (G (G g)) J).1 h_step_15266
  have h_step_53935 : X.AuxNs1374 (G g) (G (G g)) J := by
    unfold AuxStruct121.AuxNs1374 at h_step_6422 ⊢
    exact ⟨aux_sym_7553 h_step_21980.1 h_step_22545, aux_sym_6680 h_step_21980.2.1 h_step_22545 h_step_35628, h_step_6422.2.2.1, h_step_6422.2.2.2⟩
  have h_step_33630 : 1 ≤ G g := le_trans (by omega) (hG.aux_le_lem_2123 g)
  obtain ⟨D, h_step_13557, h_step_39949⟩ := (aux_sym_6266 X g h_step_21980.1).2 b t aux_sym_1270 ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J h_step_53935 (aux_sym_1765 hΦ h_step_22545) h_step_42392 ht
    (fun k => aux_sym_10705 (aux_sym_1270 k) h_step_22545) h_step_13557 h_step_39949 (aux_sym_6036 aux_sym_6589 h_step_22545) hvt
  choose τ h_step_31128 hτ h_step_13443 using hloc
  obtain ⟨h_step_30989, h_step_40372⟩ := gate X b (G (G g)) t D J τ h_step_15266 ht
    (fun k => aux_sym_10705 (aux_sym_1270 k) (h_step_22545.trans h_step_38850)) h_step_13557 fun w => ⟨h_step_31128 w, hτ w⟩
  have h_step_30061 := aux_sym_1765 hΦ h_step_22545
  have h_step_44010 := volume X E Φ (G g) (Fin X.s) X.D J h_step_53935 h_step_30061 (aux_lem_3672 X h_step_33630)
  have h_step_24510 := volume X E Φ (G g) (Fin r) v J h_step_53935 h_step_30061 (aux_sym_6036 aux_sym_6589 h_step_22545)
  obtain ⟨h_step_40857, h_step_38629, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, h_step_32019⟩ := option_sum_mem_of_finset_lem (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, h_step_51637⟩ := option_sum_mem_of_finset_lem 0 E fun q => Real.log (q : ℕ)
  have aux_sym_2202 : ∀ w, Real.log (X.finsetOptionDef_6 E Φ X.D w) + Real.log (aux_sym_5179 w Δ) ≤
      Real.log (X.finsetOptionDef_6 E Φ v w) + logDef_105 X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := h_step_13443 w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := sum_le_of_option_lem_2 aux_sym_2202 h_step_44010.2.1 h_step_24510.2.1 h_step_40857 h_step_30989 he hp
  rw [h_step_32019, h_step_51637, h_step_38629, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.aux_sym_266 a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.aux_sym_351 (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.aux_sym_351 d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have aux_sym_3331 : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) aux_sym_5952
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left h_step_35628 (by positivity) aux_sym_3331
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold AuxStruct121.aux_sym_5624 AuxStruct121.aux_sym_10069
  rw [aux_sym_127]
  linarith

end aux_sym_5167.V.AuxNs1934.AuxNs5464
