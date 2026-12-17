module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq38

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs5765
variable {G : ℕ → ℕ}

theorem aux_lem_5830 {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : aux_sym_9536 2 y (y t) := by
  have aux_sym_8036 : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : aux_sym_388 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (mvpoly_lem_226 none).aux_sym_60 (mvpoly_lem_226 (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, aux_sym_8036, hb, ha⟩

theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem aux_lem_27106 {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : aux_sym_9536 g w x) : aux_sym_9536 g y (f x) := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    h_step_8519 (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← aeval_eq_of_mvpoly_ring_hom_lem_11, h_step_21811, map_zero]
  exact ⟨_, h1, h_step_53716.rename _, h2⟩

theorem alg_hom_lem_79 {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (h_step_34433 : aux_sym_388 g μ) (h_step_37279 : aeval (fun _ => θ) μ = 0) :
    aux_sym_9536 g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (aeval_eq_of_mvpoly_ring_hom_lem_11 (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [h_step_37279, map_zero])
  exact ⟨_, h1, h_step_34433.rename _, h2⟩

theorem aeval_of_mvpoly_lem_96 {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem aux_lem_192 (hG : aux_sym_8606 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  AuxNs2302.aux_le_lem_5421 hG g h

theorem aux_le_lem_3399 (hG : aux_sym_8606 G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem aux_le_lem_100 (hG : aux_sym_8606 G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := AuxNs2302.aux_sym_3933 hG g
  have h_step_35702 : G g < G (G g) := AuxNs2302.aux_sym_3933 hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := aux_le_lem_3399 hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def mvpolyFinsetDef_11 (S : AuxNs1802) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem aux_mem_lem_1546 (S : AuxNs1802) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ mvpolyFinsetDef_11 S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem card_le_lem_91 (hG : aux_sym_8606 G) (S : AuxNs1802) {g : ℕ} {θ : S.k} (hL : S.G.mvpolyOptionAevalDef_20 g θ)
    (hr : S.r + 1 ≤ g) : (mvpolyFinsetDef_11 S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := mvpoly_finset_le_lem_5 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : mvpolyFinsetDef_11 S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (aux_le_lem_100 hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem aux_eq_lem_92 (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem aeval_of_mvpoly_alg_hom_lem_5 (h_step_53332 : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (S : AuxNs1802) {g : ℕ} {θ : S.k} (hL : S.G.mvpolyOptionAevalDef_20 g θ)
    (hr : S.r + 1 ≤ g) (E : AuxNs1828) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : aux_sym_9536 g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, aux_sym_9536 (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, aux_sym_9536 (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvpolyFinsetDef_11 S) :
    E.AuxStruct302 (G^[8] g) (aux_sym_1281 S θ (mvpolyFinsetDef_11 S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      aux_sym_9536 (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := h_step_53332.aux_sym_5779
  have h_step_47354 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_lem_192 hG g h
  have h_step_28395 : g ≤ G^[4] g := le_trans (by omega) (AuxNs2302.aux_le_lem_9459 hG g 4)
  have h_step_25479 : ∀ d ∈ mvpolyFinsetDef_11 S, aux_sym_9536 (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, aeval_of_mvpoly_lem_96]
    have hw : ∀ o, aux_sym_9536 (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono h_step_28395
      · exact hX l
      · exact hY l
    have := (h_step_53332.aux_sym_1762 E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono h_step_28395, aux_sym_413 _, by simp, by simp⟩
    rwa [aux_eq_lem_92 (G := G)] at this
  have hinv : aux_sym_9536 (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := AuxNs32.AuxNs2804.aux_decl_130 hA (h_step_25479 d₀ hd₀)
    rwa [aux_eq_lem_92 (G := G)] at this
  have hcard : (mvpolyFinsetDef_11 S).card ≤ G^[3] g := card_le_lem_91 hG S hL hr
  have aux_sym_4030 : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := aux_le_lem_3399 hG (G^[3] g)
    rwa [aux_eq_lem_92 (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (AuxNs2302.aux_le_lem_9459 hG g 3)
  refine ⟨⟨hτ.trans (h_step_47354 (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (h_step_47354 (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := h_step_47354 (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (h_step_25479 d₀ hd₀).mono (h_step_47354 (by omega))
    · exact hθ.mono (h_step_28395.trans (h_step_47354 (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (h_step_47354 (by omega))
      · exact (hY l).mono (h_step_47354 (by omega))
    · have := AuxNs32.AuxNs2804.aux_decl_130 hA (hY b')
      rw [aux_eq_lem_92 (G := G)] at this
      exact this.mono (h_step_47354 (by omega))
    · have := AuxNs32.AuxNs2804.aux_decl_130 hA (hX b)
      rw [aux_eq_lem_92 (G := G)] at this
      exact this.mono (h_step_47354 (by omega))
    · have := (hA E (G^[6] g) _ _ ((h_step_25479 d.1 d.2).mono (h_step_47354 (by omega))) hinv).2.1
      rw [aux_eq_lem_92 (G := G)] at this
      simp only [aux_sym_1281, div_eq_mul_inv]
      exact this.mono (h_step_47354 (by omega))

end AuxNs5765
end AuxNs3019.AuxNs3294
