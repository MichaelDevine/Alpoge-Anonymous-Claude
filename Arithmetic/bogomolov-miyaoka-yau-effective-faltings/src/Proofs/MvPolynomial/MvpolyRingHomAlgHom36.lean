module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom31
public import Proofs.MvPolynomial.MvpolyLocalizationAlgHomNeZero
public import Proofs.Valuation.ValuationMvpolyLocalRingLt
public import Proofs.Valuation.ValuationMvpolySubmodule2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs5765
variable {G : ℕ → ℕ}

abbrev auxDef_7534 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : AuxNs1828 := ⟨K, τ, y, h⟩

theorem mvpoly_aeval_exists_lem (hT : AuxNs210 G) (hG : aux_sym_8606 G) {S : AuxNs1802} {g : ℕ} {θ : S.k} (hA : S.AuxNs87 g θ)
    {p q : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.AuxNs346 x) (hq : q.AuxNs346 y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvpolyFinsetDef_11 S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (optionDef_46 S (mvpolyFinsetDef_11 S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (aux_sym_1281 S θ (mvpolyFinsetDef_11 S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, h_step_41578, ζ, T₀, aux_sym_5944, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, h_step_34433, h_step_37279⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := alg_hom_aeval_ne_zero_of_finset_lem S hloc aux_sym_5944.2.1 aux_sym_5944.2.2.1
  have h_step_30632 := (AuxNs4688.aux_lem_4060 S hloc S.E p).aux_sym_356 aux_sym_5944.2.1 hp hxb
  have h_step_3773 := (AuxNs4688.aux_lem_4060 S hloc S.E q).aux_sym_356 aux_sym_5944.2.1 hq hyb
  obtain ⟨h_step_55826, h_step_2562, hspec⟩ := hgen b b' h_step_30632 h_step_3773
  have aux_sym_2720 := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := aux_sym_2720 (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have h_step_10258 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 h_step_30632), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have h_step_54605 : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 h_step_3773), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := aux_mem_lem_3 S hθ (aux_mem_lem_1546 S) h_step_55826 h_step_2562 (hΛ b) (hΛ b') h_step_10258 h_step_54605 ha₀
  set aux_sym_5721 : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let aux_sym_8165 := auxDef_7534 aux_sym_5721 (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.aux_sym_5779
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := aux_le_lem_3399 hG c; omega
  have h_step_47354 : g ≤ G g := (AuxNs2302.aux_sym_3933 hG g).le
  have hθs : aux_sym_9536 g aux_sym_8165.y (algebraMap S.k K₂ θ) := alg_hom_lem_79 _ hμ0 h_step_34433 h_step_37279
  have h_step_40667 : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, aux_sym_5721 (j t) = f (ζ t)) → ∀ (c : K₂), aux_sym_9536 2 aux_sym_8165.y c →
      ∀ o, ∀ l, aux_sym_9536 (G^[4] g) aux_sym_8165.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj h_step_22707 c hc o l
    have hz : ∀ m, aux_sym_9536 g aux_sym_8165.y (f (ζ m)) := fun m =>
      aux_lem_27106 (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj h_step_22707 (aux_sym_5944.2.2.2 m)
    have hinv := AuxNs32.AuxNs2804.aux_decl_130 hA (hz o)
    have h1 := (hA aux_sym_8165 (G g) _ _ ((hz l).mono h_step_47354) hinv).2.1
    have h2 := (hA aux_sym_8165 (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact aux_lem_192 hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, aux_sym_9536 (G^[4] g) aux_sym_8165.y (X₀ l) :=
    h_step_40667 i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (aux_lem_5830 aux_sym_5721 (Sum.inl (Sum.inr ()))) b
  have h_step_28320 : ∀ l, aux_sym_9536 (G^[4] g) aux_sym_8165.y (Y₀ l) :=
    h_step_40667 i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (aux_lem_5830 aux_sym_5721 (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card aux_sym_8165.τ ≤ G g := by
    have := aux_le_lem_3399 hG g
    simp only [aux_sym_8165, auxDef_7534, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨aux_sym_10797, h_step_36904⟩ := aeval_of_mvpoly_alg_hom_lem_5 hT.1 hG S hL hr aux_sym_8165 hτ hθs hXs h_step_28320 b b' hd₀
  have h_step_41992 : G g ≤ G (G^[8] g) := hG.1 ((AuxNs2302.aux_le_lem_9459 hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := aux_lem_4896 hT.1 aux_sym_10797 (fun l => (aux_lem_5830 aux_sym_5721 l).mono ((h4 _).trans' (by omega)))
    (hτ.trans h_step_41992) h_step_36904 ha₀ hmem
  exact ⟨P, aeval_eq_of_mvpoly_lem_177 S θ (mvpolyFinsetDef_11 S) b b' d₀ aux_sym_2720 (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem alg_hom_coeff_mem_of_mvpoly_lem {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem aux_sym_2666 {S : AuxNs1802} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.AuxStruct13 S.E) :
    ∃ x, p.AuxNs346 x ∧ S.AuxNs294 O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have aux_sym_8036 : p.1.rep m ≠ 0 := by
    intro h0
    apply (AuxNs3590.AuxStruct13.aux_lem_21389 p).aux_sym_356
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (AuxNs3590.AuxStruct13.aux_lem_21389 p).smul (inv_ne_zero aux_sym_8036), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 aux_sym_8036
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ aux_sym_8036, map_one]

end AuxNs5765

open AuxNs5765 in
theorem aux_lem_3529 : AuxNs5765 := by
  intro G G' aux_sym_5952 hT S g θ hA
  classical
  have hG := aux_sym_5952.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_step_37854 := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := h_step_37854
  obtain ⟨-, ⟨μ, hμ0, h_step_34433, h_step_37279⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have h_step_12408 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_31068 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := AuxNs2302.aux_le_lem_55 hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (AuxNs2302.aux_sym_1341 hG _)
      _ = G^[12] g := by simp only [aux_eq_lem_92 (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact AuxNs2302.aux_le_lem_10398 aux_sym_5952 g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := AuxNs2302.aux_sym_3933 hG (G^[12] g)
    have a2 := AuxNs2302.aux_sym_3933 hG (G (G^[12] g))
    omega
  have h_step_45063 : g ≤ G' g := (AuxNs2302.aux_le_lem_9459 hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, h_step_34433.mono h_step_45063, (aeval_eq_of_mvpoly_ring_hom_lem_11 (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [h_step_37279, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : aux_sym_388 (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := mvpoly_lem_66 _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (mvpoly_lem_226 ())).aux_sym_60 (aux_sym_413 _))).mono (by omega)
      · simp [h_step_12408]
  have h_step_41524 : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have h_step_16706 : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h_step_37551 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_step_16706
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ h_step_12408)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact alg_hom_coeff_mem_of_mvpoly_lem O h_step_41524 q α
  have h_step_7688 : ∀ (p q : S.G.AuxStruct13 S.E) x y, p.AuxNs346 x → q.AuxNs346 y → S.AuxNs294 O x → S.AuxNs294 O y →
      ∃ j, S.AuxNs294 O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨h_step_30374, b, -, hxb⟩ := hx
    obtain ⟨h_step_33697, b', -, hyb⟩ := hy
    have h_step_48878 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [h_step_30374, h_step_33697]
    have aux_sym_989 : x b ≠ 0 := fun h => by simp [h] at hxb
    have h_step_1158 : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have h_step_51736 : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [h_step_51736] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have h_step_15612 : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      AuxNs5615.aux_sym_8037 O _ (hcoeff j' l') h_step_48878
    obtain ⟨P, hP⟩ := mvpoly_aeval_exists_lem hT hG hA hp hq aux_sym_989 h_step_1158 (aux_mem_lem_1546 S j l) ha
    have h_step_30905 : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have h_step_54261 : ∀ i, aux_sym_1281 S θ (mvpolyFinsetDef_11 S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact h_step_15612 j l
      · exact h_step_41524
      · exact h_step_48878 s
      · exact h_step_30905 _ hyb
      · exact h_step_30905 _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have h_step_25143 : ∀ Q : MvPolynomial (optionDef_46 S (mvpolyFinsetDef_11 S)) ℤ, aeval (aux_sym_1281 S θ (mvpolyFinsetDef_11 S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h_step_54261 i)
    have h1 : O.valuation (aeval (aux_sym_1281 S θ (mvpolyFinsetDef_11 S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (h_step_25143 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, h_step_37551] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (h_step_15612 j l)
    have aux_sym_6589 : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => h_step_15612 j l', l, hΛ l, aux_sym_6589⟩
  refine ⟨fun j l α => ?_, ?_, h_step_7688⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact alg_hom_coeff_mem_of_mvpoly_lem O h_step_41524 q α
  · obtain ⟨x, hx, hxp⟩ := aux_sym_2666 hΛ O 0
    obtain ⟨j, hj⟩ := h_step_7688 0 0 x x hx hx hxp hxp
    have h0 := AuxNs2802.aeval_lem_76 hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end AuxNs3019.AuxNs3294
