module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom18
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff7
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomMem
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section AuxNs6858
variable {σ : Type}

theorem of_mvpoly_lem_82 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P 0).1 h hP

theorem mvpoly_lem_310 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 m hm

theorem of_mvpoly_lem_243 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem of_mvpoly_lem_17 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem card_sum_mem_of_mvpoly_lem_5 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem of_mvpoly_poly_lem_116 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => of_mvpoly_lem_82 h (hq.2 k)⟩

end AuxNs6858

theorem AuxNs1828.AuxStruct302.mono' {E : AuxNs1828} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.AuxStruct302 g w) (h : g ≤ g') : E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => aux_sym_10705 h (hw.2.2 l)⟩

theorem mvpoly_poly_eq_zero_of_card_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hInt : AuxNs32.Integral G)
    (h_step_20468 : AuxNs32.Quot G) (E : AuxNs1828) (s r : ℕ) (u : Fin r → E.K) (hu : E.AuxStruct302 s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, aux_sym_9536 s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ AuxNs4315 (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.AuxStruct302 s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W h_step_52881 h_step_2235 h_step_16388 hWr using hW
  have hs1 : s ≤ G s := (aux_sym_8606.aux_sym_117 hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    aux_ne_zero_lem_1146 (h_step_20468 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((h_step_16388 t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose aux_sym_4055 aux_sym_5581 h_step_56005 h_step_14066 hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ finsetFinsuppDef_8 r (G s)) with hS
  obtain ⟨N, aux_sym_6804, h_step_41110, h_step_55697⟩ := aux_lem_13370 S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) aux_sym_4055 aux_sym_5581 (G (G s))
    (fun t _ => h_step_56005 t) (fun t _ => h_step_14066 t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact h_step_55697 _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h_step_2235 l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (subset_of_mvpoly_lem_6 (h_step_16388 l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => mvpoly_poly_eq_zero_of_alg_hom_lem_2 u (W l) (h_step_52881 l) (x l) (hWr l) N (G s) B h_step_41110
    (h_step_2235 l) (fun k => (h_step_16388 l k).1) (hz l)
  choose P h_step_1237 h_step_48885 hPb h_step_50477 using hP
  have aux_sym_3211 : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := aux_sym_8606.aux_le_lem_2123 hG s; omega
  have h_step_27591 : G s + 1 ≤ G^[2] s := aux_sym_8606.aux_sym_266 hG (i := 1) le_rfl aux_sym_3211
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := aux_sym_8606.aux_sym_32 hG h_step_27591 (hr.trans (aux_sym_8606.aux_sym_582 hG 2 s))
    have aux_sym_7858 : (G s + 1) * (finsetFinsuppDef_8 r (G s)).card ≤ G^[4] s :=
      aux_sym_8606.aux_sym_351 hG (aux_sym_8606.up hG h_step_27591 (by norm_num)) ((card_le_lem_354 r (G s)).trans e2)
    have aux_sym_755 : Fintype.card κ * ((G s + 1) * (finsetFinsuppDef_8 r (G s)).card) ≤ G^[5] s :=
      aux_sym_8606.aux_sym_351 hG (hκ.trans (aux_sym_8606.aux_sym_582 hG 4 s)) aux_sym_7858
    simpa [S, Finset.card_product] using aux_sym_755
  have aux_sym_4132 : B ≤ G^[6] s := aux_sym_8606.aux_sym_351 hG (aux_sym_8606.aux_sym_3857 hG (i := 2) (by norm_num) le_rfl) hcard
  have aux_sym_8366 : 2 ^ B ≤ G^[7] s := aux_sym_8606.aux_sym_1341 hG aux_sym_4132
  have aux_sym_7917 : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := aux_sym_8606.aux_sym_266 hG (hr.trans (aux_sym_8606.aux_sym_582 hG 6 s)) aux_sym_4132
    have e2 : r + B + 1 ≤ G^[8] s := aux_sym_8606.aux_sym_266 hG e1 ((Nat.one_le_two_pow).trans aux_sym_8366)
    have aux_sym_7858 : G s + 1 ≤ G^[8] s := aux_sym_8606.up hG h_step_27591 (by norm_num)
    exact aux_sym_8606.aux_sym_351 hG e2 aux_sym_7858
  refine ⟨N, P, aux_sym_6804, (h_step_41110.trans aux_sym_8366).trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl), fun l =>
    ⟨h_step_1237 l, of_mvpoly_poly_lem_116 aux_sym_7917 (hPb l), h_step_50477 l⟩⟩

theorem aux_lem_4483 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_53547 : AuxNs32.Span G) (h_step_20468 : AuxNs32.Quot G)
    (E : AuxNs1828) (s m : ℕ) (θ x : E.K) (hθ : E.AuxStruct302 s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.AuxStruct302 s E.y) (hx : aux_sym_9536 s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, aux_sym_9536 (G s) E.y (a j) ∧ aux_sym_388 (G (G s)) (p j) ∧ aux_sym_388 (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := h_step_53547 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, AuxNs6360 (G (G s)) E.y (a j) := fun j =>
    h_step_20468 E (G s) E.τ E.y (a j) (AuxNs1828.AuxStruct302.mono' hy (aux_sym_8606.aux_sym_117 hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' aux_sym_2439 hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, aux_sym_2439 j, hpq j⟩⟩

theorem aux_sym_2647 : AuxNs691 := by
  intro G G' hL hS h_step_44574 hPL h_step_32314 E g ι _ w hw
  classical
  obtain ⟨⟨h_step_32240, h_step_50180, h_step_29959, -, h_step_20468, h_step_53547, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : aux_sym_8606 G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have aux_sym_2349 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_sym_8606.aux_sym_3857 hG h le_rfl
  have aux_sym_1786 : ∀ k, g ≤ G^[k] g := fun k => aux_sym_8606.aux_sym_582 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := aux_sym_8606.aux_le_lem_2123 hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.AuxStruct302 s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, h_step_33499, hind, h_step_56130⟩ := h_step_44574 E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with h_step_24134
  have hu : AlgebraicIndependent ℚ u := aux_lem_720 hind
  have hr : r ≤ G g := by simpa using h_step_33499.2.1
  have h_step_34125 : ∀ k, 1 ≤ k → E.AuxStruct302 (G^[k] g) u := fun k hk =>
    AuxNs1828.AuxStruct302.mono' h_step_33499 (by simpa using aux_sym_2349 (i := 1) hk)
  have hw' : ∀ k, E.AuxStruct302 (G^[k] g) w := fun k => AuxNs1828.AuxStruct302.mono' hw (aux_sym_1786 k)
  obtain ⟨N, P, aux_sym_6804, h_step_41110, hP⟩ := mvpoly_poly_eq_zero_of_card_lem_2 hG hInt h_step_20468 E (G g) r u h_step_33499 w
    (hw.2.1.trans (aux_sym_8606.aux_sym_117 hG g).le) (fun l => aux_sym_10705 (aux_sym_8606.aux_sym_117 hG g).le (hw.2.2 l)) h_step_56130
  have h_step_16745 : N ≤ G^[10] g := h_step_41110
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w h_step_33499 (AuxNs1828.AuxStruct302.mono' hw (aux_sym_8606.aux_sym_117 hG g).le)
    fun l => aux_lem_7350 (h_step_56130 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with aux_sym_4395
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with h_step_22209
  have hθ : θ = (N : E.K) * ϑ := by
    rw [h_step_22209, aux_sym_4395, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with h_step_19632
  have h_step_18552 : aeval w prim = θ := by
    simp only [h_step_19632, h_step_22209, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h_step_9598 : aux_sym_388 (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (aux_sym_8606.aux_sym_351 hG h_step_16745 ((hn l).trans (aux_sym_2349 (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine of_mvpoly_lem_82 ?_ (mvpoly_sum_lem_9 _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := aux_sym_8606.aux_sym_266 hG le_rfl (pos 10)
    exact aux_sym_8606.aux_sym_266 hG e1 ((hw.2.1.trans (aux_sym_1786 12)))
  obtain ⟨M, h_step_24035, hM⟩ := aux_lem_393 hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have h_step_10485 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have h_step_16781 : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (h_step_56130 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have h_step_14693 : ∀ j, j ≤ G^[23] g → aux_sym_9536 (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : aux_sym_388 (G^[24] g) (prim ^ j) :=
      of_mvpoly_lem_82 (aux_sym_8606.aux_sym_351 hG hj (aux_sym_2349 (i := 13) (j := 23) (by norm_num)))
        (of_mvpoly_lem_17 h_step_9598 j)
    rw [← it]
    refine (h_step_50180 E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using mvpoly_lem_310 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_step_18552]
  have h_step_21550 : aux_sym_9536 (G^[14] g) E.y θ := by
    rw [← it]
    refine (h_step_50180 E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, h_step_9598, ?_, by simp, ?_⟩
    · simpa using mvpoly_lem_310 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_step_18552]
  obtain ⟨h_step_3014, h_step_7037, h_step_53401, -, h_step_1672⟩ := mvpoly_poly_eq_zero_of_card_lem_2 hG hInt h_step_20468 E (G^[14] g) r u
    (h_step_34125 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => h_step_21550) fun _ => h_step_16781
  have hm : M.natDegree ≤ G^[23] g := by
    refine (poly_le_of_mvpoly_aeval_lem u M θ hM (h_step_7037 ()) (h_step_1672 ()).1 h_step_3014 h_step_53401.ne' (h_step_1672 ()).2.2).trans ?_
    have := (h_step_1672 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have h_step_32633 : ∀ x : E.K, aux_sym_9536 (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      aux_sym_9536 (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine h_step_29959 E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (option_lem_9 hxi)
    · simpa using aux_sym_8606.aux_sym_266 hG (hr.trans (aux_sym_2349 (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (h_step_34125 25 (by norm_num)).2.2 k
  let E' : AuxNs1828 := { K := E.K, τ := Fin r, y := u, indep := hu }
  have h_step_52273 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (aux_sym_2349 (i := 1) (j := 26) (by norm_num))
  have h_step_50535 : E'.AuxStruct302 (G^[26] g) E'.y :=
    ⟨h_step_52273, h_step_52273, fun k => aux_sym_10705 (pos 25) (aux_lem_13324 u k)⟩
  have h_step_45395 : E'.AuxStruct302 (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨h_step_50535.1, by simpa using hm.trans (aux_sym_2349 (i := 23) (j := 26) (by norm_num)), fun j =>
      h_step_32633 _ (h_step_14693 j (by have := j.2; omega)) (h_step_16781.pow _)⟩
  have h_step_33924 : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => submodule_mem_of_intermediate_field_lem u M h_step_24035 θ h_step_10485 N aux_sym_6804.ne' ϑ hθ x hx
  have h_step_3914 : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, h_step_2607, h_step_3172⟩ := aux_lem_4483 hG h_step_53547 h_step_20468 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) h_step_45395 h_step_50535
    (h_step_32633 _ (h_step_14693 M.natDegree hm) (h_step_16781.pow _)) (h_step_33924 _ h_step_3914)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := eq_zero_of_sum_lem_5 u M h_step_24035 θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_step_3172 j).2.2.2.1)
      (fun j => by
        have h := (h_step_3172 j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← h_step_2607, poly_coeff_eq_of_mvpoly_lem_12 u M h_step_24035 θ h_step_10485]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_step_22929 : ∀ j : Fin M.natDegree, aux_sym_388 (G^[29] g) (M.coeff j) := fun j => by
    have h1 : aux_sym_9536 (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (h_step_32240 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (h_step_3172 j).1)
        (by rw [← it]; exact (h_step_3172 j).1)).2.2.1
    rw [← it]
    refine h_step_32314 E' (G^[28] g) (M.coeff j) (h_step_52273.trans (aux_sym_2349 (by norm_num))) ?_
    simpa [E', ha] using h1
  have h_step_19795 : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, aux_sym_388 (G^[28] g) (p j) ∧ aux_sym_388 (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := aux_lem_4483 hG h_step_53547 h_step_20468 E' (G^[26] g) M.natDegree θ (w l) h_step_45395
      h_step_50535 (h_step_32633 _ (aux_sym_10705 (aux_sym_1786 25) (hw.2.2 l)) (h_step_56130 l)) (h_step_33924 _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' h_step_16748 hpq' using h_step_19795
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with h_step_37460
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with h_step_33357
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with h_step_50809
  have h_step_24537 : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [h_step_50809, h_step_24134, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun h_step_24537 p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have h_step_55692 : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact aux_sym_8606.aux_sym_351 hG (hw.2.1.trans (aux_sym_1786 23)) hm
  have hden : aux_sym_388 (G^[29] g) den :=
    of_mvpoly_lem_82 (aux_sym_8606.aux_sym_351 hG (aux_sym_8606.up hG h_step_55692 (by norm_num)) le_rfl)
      (card_sum_mem_of_mvpoly_lem_5 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have h_step_22285 : ∀ l j, aux_sym_388 (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (card_sum_mem_of_mvpoly_lem_5 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        aux_sym_8606.aux_sym_351 hG (((Finset.card_erase_le).trans (by simp)).trans
          (aux_sym_8606.up hG h_step_55692 (by norm_num))) le_rfl
      exact of_mvpoly_lem_82 (aux_sym_8606.aux_sym_266 hG (aux_sym_2349 (by norm_num)) h2)
        (of_mvpoly_lem_243 (hpq' l j).1 h1)
  have hnum : ∀ l, AuxNs4315 (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (aux_sym_2349 (by norm_num)))
    · simp only [h_step_33357, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (card_sum_mem_of_mvpoly_lem_5 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact h_step_22285 l j
            · exact (aux_lem_31905 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine of_mvpoly_lem_82 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact aux_sym_8606.aux_sym_266 hG le_rfl (hm.trans (aux_sym_2349 (by norm_num)))
  have hMb : AuxNs4315 (G^[29] g) M := by
    refine ⟨hm.trans (aux_sym_2349 (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact h_step_22929 ⟨k, hk⟩
    · rw [hk, h_step_24035.coeff_natDegree]
      exact mvpoly_lem_310 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (aux_lem_31905 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, aux_sym_388 (G^[3] g) (base k) := fun k => by
    refine of_mvpoly_lem_82 ?_
      (mvpoly_sum_lem_9 (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact aux_sym_8606.aux_sym_266 hG (aux_sym_8606.aux_sym_266 hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (aux_sym_1786 2))
  have h_step_31794 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨h_step_31794 (i := 1) hr (by norm_num), h_step_31794 h_step_16745 (by norm_num),
      fun k => of_mvpoly_lem_82 (h_step_31794 le_rfl (by norm_num)) (hbase k),
      of_mvpoly_lem_82 (h_step_31794 le_rfl (by norm_num)) h_step_9598,
      fun l => ⟨of_mvpoly_poly_lem_116 (h_step_31794 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        of_mvpoly_poly_lem_116 (h_step_31794 le_rfl (by norm_num)) (hnum l)⟩,
      of_mvpoly_poly_lem_116 (h_step_31794 le_rfl (by norm_num)) hMb,
      of_mvpoly_lem_82 (h_step_31794 le_rfl (by norm_num)) hden⟩,
    ?_, aux_sym_6804, fun l => (hP l).1, ?_, h_step_24035, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [h_step_50809, h_step_24134, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, h_step_18552]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [h_step_37460, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, h_step_18552, sub_eq_zero,
      h_step_16748 l, Finset.mul_sum]
    simp only [h_step_33357, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, h_step_37460]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end aux_sym_5167.AuxNs2876
