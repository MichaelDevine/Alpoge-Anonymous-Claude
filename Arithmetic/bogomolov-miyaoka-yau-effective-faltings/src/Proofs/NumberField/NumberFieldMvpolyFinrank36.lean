import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.General.AuxEqLemmas12
import Proofs.Derivation.DerivationMvpolyMatrixEq27

namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Height aux_sym_5167.V.aux_sym_7037 AuxNs2438
open Fintype (card)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)

namespace AuxNs2438

theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 b P) : aux_sym_388 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem aux_sym_6714 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : aux_sym_388 b P) :
    aux_sym_388 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : aux_sym_6190 b t) : aux_sym_6190 b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

end AuxNs2438

theorem AuxNs2192 : AuxNs2438 := by
  intro hreg aux_sym_9549 h_step_25307 h_step_32633 hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ aux_sym_8921 x v htan
  by_cases hex : aux_sym_6190 (auxDef_9291 g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨h_step_48657, hs₀, -⟩ := aux_sym_9549.2
  have : IsEmpty (Fin h_step_48657.s) := by rw [hs₀]; infer_instance
  have h_step_41736 : ∀ i, aux_sym_270 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18]⟩
    · exact aux_lem_30828 (by norm_num) le_rfl ((Nat.le_succ g).trans (aux_le_lem_131 _))
        (aux_sym_10023 Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, h_step_30987⟩ := h_step_25307 ℚ F h_step_48657 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) h_step_41736 (finset_of_mvpoly_lem_2 htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have h_step_41522 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have h_step_54585 : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (aux_sym_10227 𝒢.z c h_step_54585 q).2]
  have h_step_14730 : 𝒢.AuxNs1374 (g + 1) 2 (g + 1 + aux_sym_4185 (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH h_step_47210 aux_sym_6647 => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact aux_sym_6714 (aux_le_lem_5066 g) (aux_sym_10023 hφ (b := size (aux_sym_408 g)) h_step_47210)
    · have h_step_55675 : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [h_step_41522, hx]
      rw [aeval_rename, h_step_55675]
      exact aux_sym_6647
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + aux_sym_4185 (g + 1) 1)
  have h_step_31574 := hR.2.1 le_rfl
  have h_step_3241 : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) h_step_14730 (hc l).1 fun i => h_step_31574.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, aux_sym_270 2 (size (aux_sym_408 g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (h_step_32633 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + aux_sym_4185 (g + 1) 1) (c (.inr l)) h_step_14730 𝒢.basis.1
      h_step_31574.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P h_step_38779 h_step_26150 h_step_13943 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have aux_sym_5060 : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (aux_sym_100 R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [h_step_41522]
    simp only [aux_sym_100, R, rename_rename, aeval_rename, hf]
    exact h_step_26150 l
  have hz : ∀ l, aeval x (aux_sym_100 R l) = 0 := fun l => by rw [hxq, hcR, aux_sym_290]
  have h_step_32982 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename aux_sym_5060 none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [h_step_41522, hx]
    rw [e1, aeval_rename, hf]
    exact h_step_13943 l
  have h_step_51284 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (aux_sym_100 R l)) = 0 := by
    intro s l
    have h_step_27226 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := mvpoly_aeval_eq_of_derivation_lem_22 𝒢.z (𝒢.D (ψ s)) c h_step_54585 (fun k => h_step_3241 _ k) q
      rw [hq, map_zero, aux_sym_290, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine eq_of_mvpoly_aeval_lem_4 htan s _ (fun t => ?_) (fun j => h_step_27226 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [aux_lem_319, aux_sym_290]
      · have h := h_step_30987 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := h_step_27226 _ (hcR l)
    simpa only [congrFun hw] using h
  have h_step_50146 : AuxNs332 (aux_sym_100 R) x v := of_mvpoly_option_lem_11 R x v hz h_step_32982 htan.2.2.1 h_step_51284
  have hRb : ∀ l, aux_sym_388 (2 ^ 2 ^ aux_sym_408 g) (R l) := fun l => aux_sym_10023 aux_sym_5060 (h_step_38779 l)
  have hν' : card ν ≤ 2 ^ 2 ^ aux_sym_408 g := hν.trans (aux_lt_lem_971 g).le
  rcases hdiag g (2 ^ aux_sym_408 g) σ ν R hσ hν' hRb F x v h_step_50146 with h_step_36500 | hbound
  · exact absurd (aux_lem_7501 (aux_le_lem_3578 aux_sym_8921) h_step_36500) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ aux_sym_408 g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ aux_sym_408 g := aux_lt_lem_971 g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ aux_sym_408 g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have h_step_39072 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h_step_44530 : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ aux_sym_408 g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ aux_sym_408 g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv h_step_39072
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (auxDef_2572 (g + finrank ℚ F) (2 ^ aux_sym_408 g) : ℝ) ≤ auxDef_9291 g := by
    exact_mod_cast aux_le_lem_3578 aux_sym_8921
  linarith

end aux_sym_5167.V.AuxNs1303
