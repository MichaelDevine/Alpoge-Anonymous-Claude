import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs2938

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma aux_le_lem_8671 (hg : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma aux_le_lem_5421 (hg : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (aux_le_lem_8671 hg _)) hij)

private lemma aux_le_lem_5789 (hg : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma aux_le_lem_9051 (hg : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private lemma aux_lem_16499 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 h

private lemma aux_lem_33424 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (h' : aux_sym_388 g P') :
    aux_sym_388 (g + 1) (P + P') :=
  (aux_lem_31905 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

private lemma aux_lem_9332 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma mvpoly_lem_307 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma aeval_of_mvpoly_lem_47 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) :=
  (aux_lem_31905 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma aux_sym_10705 {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : aux_sym_9536 g y u) : aux_sym_9536 g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_lem_13324 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : aux_sym_9536 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, aux_lem_33424 (mvpoly_lem_226 none) (aux_lem_16499 (mvpoly_lem_226 (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma aux_lem_6294 {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.AuxNs4317 z e') : X.AuxNs4317 z e :=
  fun f hf => hz f (aux_sym_10705 h hf)

private lemma aux_eq_zero_lem_1261 {K E : Type} [Field K] [Field E] (z : aux_sym_3292 K E) : z.val 0 = 0 := by
  unfold aux_sym_3292.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma aux_sym_7553 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.AuxNs32 s) : Q.AuxNs32 s' :=
  ⟨hQ.1.trans h, fun i => ⟨aux_sym_6714 h (hQ.2 i).1,
    fun S => ⟨aux_sym_6714 h ((hQ.2 i).2 S).1, aux_sym_6714 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma aeval_of_mvpoly_lem_11 {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma option_eq_lem {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def aux_sym_6047.auxDef_4941 (X : aux_sym_6047 n) : AuxNs1828 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aux_lem_30006 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.aux_decl_954 x) : Q.aux_decl_954 (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← aeval_of_mvpoly_lem_11, h0 i, map_zero], l, by rw [← aeval_of_mvpoly_lem_11]; exact (map_ne_zero ρ).2 hl⟩

private lemma mvpoly_option_ne_zero_of_ring_hom_lem {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [option_eq_lem, ← aeval_of_mvpoly_lem_11, ← aeval_of_mvpoly_lem_11, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma aux_sym_10227 (hV : AuxNs1781 G) {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.AuxNs4317 z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, aux_sym_9536 g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (aux_sym_388 g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma mvpoly_option_ne_zero_lem (hV : AuxNs1781 G) {X : aux_sym_6047 n} {E : Type} [Field E] {z : aux_sym_3292 X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.AuxNs4317 z (G (2 * g))) {u : X.K} (hu : aux_sym_9536 (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : aux_sym_388 g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), aux_sym_9536 (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact aux_sym_10705 h2 (aux_lem_13324 X.τ l)
  rw [option_eq_lem]
  refine ⟨by rw [← (aux_sym_10227 hV hn hz hw P).1, h0, aux_eq_zero_lem_1261], fun h => h1 ?_⟩
  exact (aux_sym_10227 hV hn hz hw _).2 (mvpoly_lem_307 hP none) h

private lemma eq_of_mvpoly_option_lem_10 (hS : mvpolyOptionAevalDef_3 G) {Q : System} {X : aux_sym_6047 n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.AuxNs32 g) (hL : Q.AuxNs263) (hn : n ≤ g)
    (aux_sym_2202 : Q.aux_decl_954 (θ ∘ x))
    (h_step_46083 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, aux_sym_388 g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, aux_sym_9536 s₁ (θ ∘ X.τ) y → ∃ a, aux_sym_9536 s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.AuxNs6072 (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, aux_sym_9536 s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn aux_sym_2202 h_step_46083 S b hb
  choose c hc hθ using fun l => hlift (b l) (aux_sym_10705 hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma of_ring_hom_lem_207 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.AuxNs6072 (ρ ∘ x) S b) : Q.AuxNs6072 x S c := by
  intro i
  apply ρ.injective
  rw [aeval_of_mvpoly_lem_11, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma aux_lem_11449 {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma aux_lem_159 {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : aux_sym_9536 g t u) : ∃ y : M, y ^ k = ρ u ∧ aux_sym_9536 (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, aeval_of_mvpoly_lem_47 hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have aux_sym_6589 : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [aux_sym_6589, ← aeval_of_mvpoly_lem_11] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using aux_lem_9332 (mvpoly_lem_226 (none : Option (Fin n))) k
    · exact aux_sym_6714 hk (mvpoly_lem_226 _)
  · rw [hf, hy, option_eq_lem, ← aeval_of_mvpoly_lem_11, hz, map_zero]

private lemma aux_le_lem_3813 {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem aux_lem_22305 : auxDef_7206 := by
  intro G G' hG h_step_40194 hC hV hS s
  have hg := hG.1
  have aux_sym_6565 : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => aux_le_lem_5421 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => aux_sym_6565 (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := aux_le_lem_8671 hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (aux_sym_6565 hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have h_step_24143 : G^[1] s ≤ G^[4] s := aux_sym_6565 (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen h_step_36786 h_step_26775 aux_sym_2202
  have h_step_41060 : ∀ {e : ℕ}, e ≤ G^[5] s → X.AuxNs4317 z e := fun h => aux_lem_6294 (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, aux_sym_9536 s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have h_step_6614 : 2 * G s ≤ G^[2] s := by
    have := (aux_le_lem_9051 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have h_step_35702 : G (G s) ≤ G^[4] s := aux_sym_6565 (i := 2) (by norm_num)
  have hVs := aux_sym_10227 hV hn (h_step_41060 (aux_sym_6565 (i := 1) (by norm_num))) hxs
  have h_step_24526 : Q.aux_decl_954 x := by
    obtain ⟨h0, l, hl⟩ := aux_sym_2202
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, aux_eq_zero_lem_1261]
  have h_step_46083 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, aux_sym_388 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => h_step_40194.2.2.2.2.2.2.1 X.auxDef_4941 s (x p) (hxs p)
  have h_step_10949 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, aux_sym_388 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := h_step_46083 p
    exact ⟨P, hb, mvpoly_option_ne_zero_lem hV (by omega) (by omega)
      (h_step_41060 ((aux_le_lem_5789 hg h_step_6614).trans (aux_sym_6565 (by norm_num)))) (aux_sym_10705 (by omega) (hxs p)) hb h0 h1⟩
  have h_step_10104 : Q.AuxNs32 (G s) := aux_sym_7553 (by omega) hQ
  have h_step_22317 : n ≤ G s := by omega
  have aux_sym_4336 : ∀ S c, Q.AuxNs6072 x S c → ∀ l, aux_sym_9536 (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x h_step_10104 hL h_step_22317 h_step_24526 h_step_46083 S c h
  refine ⟨h_step_24526, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := eq_of_mvpoly_option_lem_10 hS ρ x h_step_10104 hL h_step_22317 (aux_lem_30006 ρ h_step_24526)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_step_46083 p; ⟨P, hP, mvpoly_option_ne_zero_of_ring_hom_lem ρ h0 h1⟩) h_step_35702
      (fun y hy => h_step_36786 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, aux_lem_11449 ρ w hc⟩
    exact of_ring_hom_lem_207 ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := eq_of_mvpoly_option_lem_10 hS (ρ ∘ z.val) x h_step_10104 hL h_step_22317 (aux_lem_30006 ρ aux_sym_2202)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_step_10949 p; ⟨P, hP, mvpoly_option_ne_zero_of_ring_hom_lem ρ h0 h1⟩) h_step_35702
      (fun y hy => h_step_26775 L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, aux_lem_11449 (ρ ∘ z.val) w hc⟩
    refine of_ring_hom_lem_207 ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.auxDef_4941.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.auxDef_4941 (G^[2] s) hn2
    refine (aux_le_lem_3813 hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact aux_sym_4336 w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := aux_le_lem_5789 hg le_rfl
    have aux_sym_5406 : {f | aux_sym_9536 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (aux_le_lem_9051 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | aux_sym_9536 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (aux_le_lem_9051 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) aux_sym_5406).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := eq_of_mvpoly_option_lem_10 hS z.val x h_step_10104 hL h_step_22317 aux_sym_2202 h_step_10949 h_step_35702
        (fun y hy => h_step_26775 E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (aux_lem_11449 z.val (S, w) hc).symm⟩
      have hw : ∀ l, aux_sym_9536 (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact aux_sym_10705 (hs 4) (hxs p)
        · exact hcs l
      have hV4 := aux_sym_10227 hV (hn.trans (hs 4)) (h_step_41060 (aux_le_lem_5789 hg le_rfl)) hw (Q.aux_sym_3958 S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (aux_sym_6714 (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, aux_sym_9536 (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact aux_sym_10705 (hs 2) (hxs p)
        · exact aux_sym_4336 S' _ hb l
      have hV2 := aux_sym_10227 hV (hn.trans (hs 2)) (h_step_41060 ((aux_le_lem_5789 hg (i := 2) le_rfl).trans (aux_sym_6565 (by norm_num)))) hw
        (Q.aux_sym_3958 S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, aux_eq_zero_lem_1261]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, aux_sym_9536 (G^[2] s) X.τ (w.2 p) := fun p => aux_sym_4336 w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => aux_sym_10705 (aux_sym_6565 (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have aux_sym_6142 : 0 < k := by omega
    have aux_sym_1427 : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, aux_sym_3988⟩ := aux_lem_159 ρ aux_sym_6142 (hw p)
    have aux_sym_1068 : G^[2] s * k ≤ G^[3] s := (aux_le_lem_9051 hg (i := 2) le_rfl aux_sym_1427).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (aux_le_lem_9051 hg (i := 3) (aux_sym_6565 (by norm_num)) aux_sym_1068).1
    obtain ⟨a, ha, h_step_30364⟩ := h_step_36786 (AlgebraicClosure X.K) ρ y (aux_sym_10705 hbound aux_sym_3988)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) h_step_30364).trans hy

end aux_sym_5167.aux_sym_7962.Cone
