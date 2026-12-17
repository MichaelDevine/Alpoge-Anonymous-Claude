import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldValuationMatrixEq3

set_option autoImplicit false
namespace aux_sym_7646.E
open MvPolynomial NumberField IsDedekindDomain aux_sym_4033

theorem aux_lem_23394 : AuxStruct3 → AuxStruct338 → finrankIdealFinsetDef := by
  classical
  intro aux_sym_6542 aux_sym_8995
  have aux_sym_1352 := aux_sym_6542.toAuxStruct206
  have aux_sym_3428 := aux_sym_6542.aux_sym_10284
  have sh := aux_sym_6542.fld_2969
  have ge := aux_sym_6542.fld_484
  have aux_sym_4002 := aux_sym_6542.fld_135
  have aux_sym_3644 := aux_sym_6542.fld_1115
  have sz := aux_sym_6542.aux_sym_10516
  obtain ⟨c, cc, aux_sym_8265⟩ := aux_sym_8995.fld_2451
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((aux_sym_8995.fld_1204 c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ h_step_36334 a0 hF₀ S hM aux_sym_8744 => ?_⟩
  have g1 := aux_sym_8265 σ₀ N (by omega) K
  have g2 := aux_sym_8265 σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := aux_sym_6542.aux_sym_939 s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := AuxNs6148.aux_sym_2804 S
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_sym_3428.2 K
  have comb : ∀ (F : aux_sym_6570 s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * aux_sym_6299 γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * aux_sym_6299 (g⁻¹ * γ).val (C (u : K) * aux_sym_6299 g.val F) := fun F u α g γ => by
    rw [(aux_sym_1352.aux_sym_6299 s N K _).2.2.1, (aux_sym_1352.aux_sym_6299 s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, aux_sym_1531, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      auxDef_11589 n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.aux_sym_3079 (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, aux_sym_7858⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (aux_sym_7858 ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, aux_sym_1531, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, aux_sym_1531, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM aux_sym_8744
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * aux_sym_6299 γ.val F₀ = C (α : K) * aux_sym_6299 γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(aux_sym_1352.aux_sym_6299 s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM aux_sym_8744 e1
  have aux_sym_4145 : C ((1 : Kˣ) : K) * aux_sym_6299 (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (aux_sym_1352.aux_sym_6299 s N K F).1]
  have aux_sym_7426 := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have aux_sym_3431 := fun u g => (((ge s N n d a b K _).1 (aux_sym_7426 g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := AuxNs6148.aux_sym_90 ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → comapDef_7 n d a b (v.valuation K).valuationSubring (C (u : K) * aux_sym_6299 g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := aux_sym_8744 v m'
    obtain ⟨u, hu⟩ := ((aux_sym_4002 s N n d a b K (v.valuation K).valuationSubring _ (aux_sym_7426 g).aux_sym_3079).1 (aux_sym_7426 g).ne).1
    rw [← (aux_sym_4002 s N n d a b K ⊤ F hF.aux_sym_3079).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (AuxNs6148.aux_sym_303 _ (Nat.cast_ne_zero.2 aux_sym_1531.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← aux_sym_4145] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (aux_sym_3644 s N n d a b K _ _ _ _ a0 hF.pos (aux_sym_3431 u g).aux_sym_3079 ⟨hu, h⟩ w).1
  choose u g aux_sym_9003 aux_sym_6212 using ch
  obtain ⟨σ, hσ⟩ := AuxNs6148.aux_sym_5205 K
  obtain ⟨γ, t, t0, aux_sym_4070, ht⟩ := g1 S₀ g fun v m => (aux_sym_9003 v m).2
  obtain ⟨γ', t', h_step_32677, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (aux_sym_9003 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 h_step_32677, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul aux_sym_4070 tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans aux_sym_4070)).trans
      (aux_sym_8995.aux_sym_9467 _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := aux_sym_7635 O
  · exact ((aux_sym_4002 s N n d a b K ⊤ F hF.aux_sym_3079).2.2 (((aux_sym_4002 s N n d a b K ⊤ F hF.aux_sym_3079).1 hF.ne).2 hM)).2.1 _ γ
      (AuxNs6148.aux_sym_303 _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, aux_sym_838⟩ := AuxNs6148.aux_sym_111 _ o
  obtain ⟨p1, p2⟩ := AuxNs6148.aux_sym_111 _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((aux_sym_4002 s N n d a b K _ _ (aux_sym_3431 (u v) (g v)).aux_sym_3079).2.2 (aux_sym_6212 v fun m => aux_sym_4725 S v m aux_sym_838)).2.1 _ _
    (AuxNs6148.aux_sym_303 _ (Units.ne_zero _) (mm _ w.1) (AuxNs6148.aux_lem_7641 _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact AuxNs6148.aux_lem_7641 _ p1 (mm _ (ht v i j).2)

end aux_sym_7646.E
