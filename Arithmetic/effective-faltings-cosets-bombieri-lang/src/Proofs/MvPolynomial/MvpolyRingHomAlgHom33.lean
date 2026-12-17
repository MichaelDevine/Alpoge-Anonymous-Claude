module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly102
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomLe7
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom20
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1488
open MvPolynomial aux_sym_5167.V.aux_sym_7037

def aux_sym_389 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem aux_le_lem_1997 {G G' : ℕ → ℕ} (h : AuxNs156 1 G G') (g : ℕ) :
    (aux_sym_389 G g + 1) ^ g ≤ G' g ∧ G (aux_sym_389 G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_step_14142, h_step_256, -⟩ := aux_lem_6251 G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (h_step_14142 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (h_step_14142 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (h_step_14142 3 g _ _ (up h0 (by omega)) a2).1
  have aux_sym_6438 : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (h_step_14142 4 g _ _ a3 (up h1 (by omega))).1
  have aux_sym_6135 : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl aux_sym_6438
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have aux_sym_8407 : g + g ≤ G^[1] g := (h_step_14142 0 g g g h0 h0).1
  have aux_sym_6691 : G (g + g) ≤ G^[2] g := (h_step_14142 1 g (g + g) (g + g) aux_sym_8407 aux_sym_8407).2.2.2.2.2
  have c1 : aux_sym_389 G g ≤ G^[28] g := by
    have s1 := (h_step_14142 25 g _ _ aux_sym_6135 (up aux_sym_6691 (by omega))).1
    have s2 := (h_step_14142 26 g _ _ s1 (up h0 (by omega))).1
    exact (h_step_14142 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : aux_sym_389 G g + 1 ≤ G^[29] g := (h_step_14142 28 g _ _ c1 (up h1 (by omega))).1
  have aux_sym_10146 : (aux_sym_389 G g + 1) ^ g ≤ G^[30] g := (h_step_14142 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have aux_sym_10046 : G (aux_sym_389 G g) ≤ G^[29] g := (h_step_14142 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have h_step_38790 : 30 ≤ G^[99] g := le_trans (by norm_num) ((h_step_256 g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have h_step_34109 := h.2 g
    simp only [Function.iterate_one, aux_sym_1727] at h_step_34109
    exact (hmono 30 (G^[99] g) g g h_step_38790 le_rfl).trans h_step_34109
  exact ⟨aux_sym_10146.trans hj, aux_sym_10046.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem eval_ne_zero_of_mvpoly_lem_7 {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! aux_sym_3246
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact aux_sym_3246 c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem mvpoly_le_lem_341 {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem eval_eq_of_mvpoly_lem_35 {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eq_of_alg_hom_finset_lem (S : AuxNs1802) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {h_step_41578 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.auxDef_5983 h_step_41578 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : AuxNs2546 S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.AuxStruct13 S.E, s.AuxNs346 w ∧ w h_step_41578 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w h_step_41578 = 1 := by
    have := h (X (Sum.inr h_step_41578) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hρ ⟨h_step_41578, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end AuxNs1488

open AuxNs1488 MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_lem_25520 : AuxNs1488 := by
  intro G G' aux_sym_5952 hT h_step_15831 S g θ hS K₀ _ _ _ _ Z h_step_41578 ζ T₀ aux_sym_5944 hloc q hq h_step_1351
  classical
  obtain ⟨h_step_42071, h_step_8169, hind, hsize⟩ := aux_sym_5944
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨h_step_5858, h_step_38448, hsz'⟩ := alg_hom_iff_of_finset_lem S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, h_step_13811, h_step_30830⟩ := h_step_15831 (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) h_step_5858 h_step_38448
    (fun l => aux_lem_7501 (hsz' l) (by omega))
  set D := aux_sym_389 G g with h_step_7547
  have h_step_234 : g + g ≤ D := by simp only [h_step_7547, aux_sym_389]; omega
  have h_step_21301 : G (g + g) ≤ D := by simp only [h_step_7547, aux_sym_389]; omega
  set aux_sym_8030 : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with h_step_52434
  have h_step_14793 : aux_sym_8030 ≠ 0 := by
    rw [h_step_52434, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have h_step_9032 : aux_sym_8030.totalDegree ≤ D := ((mvpoly_le_lem_341 _ _).trans h_step_13811).trans h_step_21301
  have h_step_18598 : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) aux_sym_8030 = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [h_step_52434]
    exact eval_eq_of_mvpoly_lem_35 c a
  obtain ⟨c₀, h_step_17324, hc₀⟩ := eval_ne_zero_of_mvpoly_lem_7 h_step_14793 h_step_9032
  have h_step_37913 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [h_step_18598, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨h_step_17324, h_step_37913⟩
  choose w h_step_40115 h_step_42548 using fun c => h_step_30830 D (cc c) h_step_234 (hcc c).1 (hcc c).2
  choose s hs hw1 h_step_41654 using fun c => eq_of_alg_hom_finset_lem S (Ω := Ω) h_step_42071 (h_step_42548 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    aux_lem_7501 (aux_lem_29299 (h_step_40115 (e j) l)) (aux_le_lem_1997 aux_sym_5952 g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (aux_le_lem_1997 aux_sym_5952 g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, h_step_45686, h_step_32143⟩ := mvpoly_aeval_ne_zero_lem_40 S hS h_step_42071 h_step_8169 hloc hq h_step_1351 X
  obtain ⟨H, h_step_8519, h_step_22732, h_step_12691⟩ := mvpoly_aeval_ne_zero_of_finset_lem aux_sym_5952.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg h_step_45686
  have h_step_21151 : (H * aux_sym_8030).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : aux_sym_8030.totalDegree ≤ G (g + g) := (mvpoly_le_lem_341 (Int.castRingHom S.E) a).trans h_step_13811
    have h_step_41706 : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, h_step_36264, hc⟩ := eval_ne_zero_of_mvpoly_lem_7 (mul_ne_zero h_step_8519 h_step_14793) h_step_21151
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [h_step_18598, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (h_step_36264 i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (h_step_36264 i)⟩ with hc'
  have h_step_35289 : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have h_step_3908 : (S.aux_sym_47 τ (s c')).AuxNs346 fun l => τ (w c' l) := S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' h_step_41578) = 1 := by rw [hw1, map_one]
  have aux_sym_2720 : Z.AuxNs3351 S.E (S.aux_sym_47 τ (s c')) := by
    have : S.aux_sym_47 τ (s c') ∈ S.aux_sym_2671 Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : AuxNs2546 S.E ζ fun l => τ (w c' l) := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_8169 h_step_3908 h_step_42071.2.1 hτ1).1 aux_sym_2720
  have h_step_49354 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [h_step_41654, h_step_35289, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact h_step_32143 _ _ h_step_3908 hτ1 (h_step_12691 S.E _ hspec h_step_49354)

end AuxNs3019.AuxNs3294
