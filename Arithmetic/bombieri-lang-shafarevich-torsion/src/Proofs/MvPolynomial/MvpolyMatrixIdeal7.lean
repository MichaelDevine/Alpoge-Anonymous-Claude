module
public import Proofs.MvPolynomial.MvpolyPolyMatrix55
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype
open scoped Nat Matrix

private theorem of_mvpoly_lem_82 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem mvpoly_lem_95 {σ : Type} {g : ℕ} : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h

private theorem aux_eq_lem_3961 {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem mem_of_mvpoly_lem_113 {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := aux_eq_lem_3961 (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem mvpoly_ne_zero_lem_37 {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, aux_sym_1546 ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      mem_of_mvpoly_lem_113 _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem mvpoly_eq_of_matrix_lem_2 {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (aux_sym_1546 ℚ) *ᵥ x = 0 → ∃ z, B.map (aux_sym_1546 ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (aux_sym_1546 ℚ) *ᵥ (aux_sym_1546 ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := mvpoly_ne_zero_lem_37 z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : aux_sym_1546 ℚ ∘ z' = n • z := funext hz'
  change aux_sym_1546 ℚ ((B *ᵥ z') i) = aux_sym_1546 ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace AuxNs400
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : AuxNs400 g w) [Fintype ι] [DecidableEq ι]

theorem eq_of_mvpoly_lem_64 (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.aux_decl_412 (fun β => n • a β) = n • M.aux_decl_412 a := by
  simp only [aux_decl_412, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end AuxNs400

private theorem eq_zero_of_card_lem_2 {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section AuxNs896
variable {G : ℕ → ℕ} (h : aux_sym_8606 G) {i j b x y : ℕ}
include h

private theorem aux_lem_10809 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.aux_sym_266 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem aux_lem_16789 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.aux_sym_351 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem aux_le_lem_1567 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.aux_sym_32 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end AuxNs896

theorem aux_sym_5921 : auxDef_5113 := by
  intro G G' hL h_step_8352 h_step_33883 E g ι _ w hw
  classical
  obtain ⟨h_step_10102, h_step_54099, -⟩ := h_step_8352
  have hG := hL.1
  obtain ⟨M⟩ := h_step_33883 E g ι w hw
  have aux_sym_6738 : G g ≤ G^[1] g := le_rfl
  have aux_sym_8442 : card ι ≤ G^[1] g := hw.2.1.trans (hG.aux_sym_117 g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.aux_le_lem_2123 g; simp only [Function.iterate_one]; omega
  have aux_sym_10764 : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : auxDef_3319 (G g) (card ι) ≤ G^[30] g := by
    have tt := aux_lem_10809 hG (aux_lem_16789 hG A2 aux_sym_6738) A1
    exact hG.up (aux_lem_10809 hG (aux_lem_10809 hG (aux_lem_10809 hG aux_sym_6738 (aux_lem_10809 hG (aux_lem_10809 hG (aux_lem_16789 hG
      (aux_lem_16789 hG aux_sym_8442 aux_sym_6738) aux_sym_6738) aux_sym_6738) A1)) (aux_lem_10809 hG (aux_le_lem_1567 hG (aux_lem_10809 hG aux_sym_6738 A1) aux_sym_8442)
      (aux_lem_10809 hG (aux_lem_16789 hG (aux_lem_16789 hG aux_sym_8442 aux_sym_6738) aux_sym_6738) A1))) (aux_lem_10809 hG aux_sym_6738 (aux_lem_10809 hG
      (aux_lem_16789 hG (aux_lem_16789 hG aux_sym_8442 aux_sym_6738) tt) (aux_lem_16789 hG aux_sym_8442 (aux_lem_16789 hG aux_sym_6738 (aux_lem_10809 hG tt tt))))))
      (by norm_num)
  set g1 := auxDef_3319 (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.aux_le_lem_6 hS
  have aux_sym_4104 : G (G g1) ≤ G^[32] g := hG.aux_le_lem_6 hB1
  obtain ⟨m, B, hBs, hAB, h_step_20196⟩ := h_step_10102 g1 (Fin M.dim) _ _ M.aux_sym_2690 M.aux_lem_7639
  have hT := h_step_54099 (G g1) _ _ _ B hBs
  have aux_sym_5181 := mvpoly_eq_of_matrix_lem_2 M.aux_sym_2690 B (G (G g1))! (fun x hx => h_step_20196 ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.aux_sym_2690 *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let aux_sym_1281 : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.mvpolyAevalEvalDef_4 fun j => M.aux_decl_412 fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have h_step_40890 : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact aux_sym_10764 (hG.up (aux_lem_10809 hG aux_sym_8442 (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, aux_sym_706, hf1⟩ := eq_zero_of_card_lem_2 aux_sym_1281 h_step_40890
  have h_step_27057 : ∀ a, aux_sym_1281 a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases aux_sym_706 k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, mvpoly_lem_95⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.aux_sym_5503 l, of_mvpoly_lem_82 (aux_sym_10764 ?_) (M.aux_lem_5588 l)⟩
        exact hG.up (aux_lem_10809 hG (aux_lem_10809 hG (aux_lem_10809 hG aux_sym_6738 (aux_lem_16789 hG aux_sym_6738 aux_sym_6738))
          (aux_lem_16789 hG aux_sym_6738 (aux_lem_10809 hG aux_sym_6738 A1))) (aux_lem_10809 hG aux_sym_6738 A1)) (by norm_num)
      · change M.aux_decl_412 (fun β => B (.inl β) j) ∈ aux_decl_31 w ∧
          aux_sym_388 (G' g) (M.aux_decl_412 fun β => B (.inl β) j)
        refine ⟨M.mem_of_mvpoly_card_lem (fun r => B r j) (hcol j), of_mvpoly_lem_82 (aux_sym_10764 ?_)
          (M.card_of_mvpoly_lem_3 (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (aux_lem_10809 hG (aux_lem_10809 hG (aux_lem_10809 hG hB1 (aux_lem_16789 hG hB1 aux_sym_6738))
          (aux_lem_16789 hG aux_sym_8442 (aux_lem_16789 hG aux_sym_6738 (aux_lem_10809 hG aux_sym_6738 A1)))) (aux_le_lem_1567 hG (aux_lem_10809 hG aux_sym_6738 A1) aux_sym_8442))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.mvpoly_ideal_mem_lem_2 F
    have aux_sym_5952 : Ideal.span (Set.range M.mvpolyAevalEvalDef_4) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h_step_27057 (.inl l))
    have hJ' : Ideal.span (Set.range M.mvpolyAevalEvalDef_4) ≤ aux_decl_31 w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.aux_sym_5503 l)
    have ha : M.aux_decl_412 a ∈ aux_decl_31 w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.mvpoly_card_eq_zero_lem a ha
    obtain ⟨e, z, hz⟩ := aux_sym_5181 _ hs
    set N := (G (G g1))!
    have aux_sym_4200 : (N ^ e) • M.aux_decl_412 a ∈ Ideal.span (Set.range f) := by
      have h1 : M.aux_decl_412 (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.aux_decl_412 a := by
        rw [← M.eq_of_mvpoly_lem_64]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.aeval_sum_eq_of_mvpoly_lem_11]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_step_27057 (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.aux_decl_412 a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.aux_decl_412 a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem aux_sym_4200 ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (aux_sym_5952 hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (aux_sym_10764 (hG.up aux_sym_4104 (by norm_num)))
    have hlead : M.lead ≤ G' g := aux_sym_10764 (hG.up (M.size.2.1.trans aux_sym_6738) (by norm_num))
    obtain ⟨r2, aux_sym_4352⟩ := Nat.dvd_factorial M.fld_1134 hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have aux_sym_10280 : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← aux_sym_4352]
      rw [pow_add, aux_sym_10280, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end aux_sym_5167.AuxNs2876
